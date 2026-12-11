# RPQ pseudocode — shared predecessor type (eWiseUnion baseline)

This baseline implements RPQ evaluation that returns distinct graph paths under four
semantics: bounded walks, simple paths without repeated vertices, trails,
and all shortest paths. The implementation separates matrix traversal from
path reconstruction. The first phase is shared by all four semantics; the
second applies the selected restrictions while constructing paths.

## Algorithm

### Phase 1 — collect predecessor information

The graph and the query automaton are supplied as Boolean adjacency matrices,
one matrix per label. A configuration `(q,u)` pairs an automaton state `q`
with a graph vertex `u`. The initial configurations are stored in the Boolean
root matrix `B`; its entries also form the first frontier `M`.

Each iteration extends the active configurations through matching automaton
transitions and graph edges. For a label `a`, the first matrix multiplication
collects the states `q` that can reach an automaton state `p` from the current
frontier at vertex `u`. The second multiplication follows graph edges with
that label and produces predecessor triples `(q,u,a)` for destination
configurations `(p,v)`. Contributions from different labels are merged into
the candidate matrix `C`.

The persistent matrix `P` accumulates these predecessor records. Its cell
`P[p,v]` describes how `(p,v)` can be reached in one step; it does not contain
an explicit list of complete paths. Candidates are compared against the old
`P` before it is updated. A destination enters the next frontier if at least
one of its candidate predecessor triples is new, even if that destination
was reached in an earlier iteration. This preserves alternative routes and
cycles. Traversal stops when an iteration adds no new predecessor records.

The matrix phase therefore reaches a fixed point over a finite set of
product-graph transitions, rather than enumerating every possible walk.
The roots remain in `B` separately, so a valid zero-edge path does not require
a predecessor record in `P`.

### Implicit path representation

Together with the roots and accepting configurations, `P` acts as a
[Path Multiset Representation (PMR)](https://www.vldb.org/pvldb/vol16/p1790-martens.pdf).
Its nodes are graph–automaton configurations, and its edges are the labelled
predecessor transitions. Following those edges from a root to an accepting
configuration represents a matching path in the graph.

This representation shares intermediate configurations and transitions
between many paths. It can also contain cycles, representing walks without
listing each walk separately. Several accepting NFA runs may project to the
same graph path, so the represented runs are not necessarily in one-to-one
correspondence with the returned answers. Reconstruction deduplicates graph
paths by their vertex and label sequences.

### Phase 2 — reconstruct accepted paths

Reconstruction starts from configurations whose automaton states are
accepting. Candidate endpoints are collected from accepting rows of `P` and
`B`, including roots that already satisfy the query. The algorithm examines
these sparse rows instead of testing every graph vertex.

For each target configuration, the preparation step follows predecessor
records backwards and registers forward dependencies between memo cells.
A memo cell is keyed by `(state, vertex)` and holds the valid path prefixes
already constructed for that configuration. Root cells receive zero-edge
prefixes. The `loaded` flag means that the cell's incoming predecessor
records have been read and its dependencies registered; more prefixes can
still arrive later.

Prefix propagation then runs forwards through the registered dependencies.
An extension is checked against the length bound and the selected semantics
before being added to its destination's cache. A new prefix is immediately
propagated recursively to that destination's dependents. Each dependency
keeps a cursor into its source's prefix list, allowing later calls to process
only prefixes that have not yet been consumed by that dependency.

For example, two accepting targets may share a predecessor configuration
`D`. Preparing the second target reuses `D`'s already loaded dependencies and
cached prefixes. A newly registered dependency from `D` replays those prefixes;
an existing dependency continues from its cursor. This reuse does not require
rereading `D`'s predecessor blocks or reconstructing its known prefixes.
Prefixes already present in the current target are also considered for output.

The constructed paths are immutable linked lists pointing back towards
their starts. Extending a prefix adds one node and retains a pointer to the
existing prefix, so branches share their common part. Each answer stores a
tail pointer and length. The result remains valid after the predecessor
matrix and reconstruction tables have been released.

### Path semantics and limits

Simple-path reconstruction rejects an extension if the destination vertex
already occurs in its prefix, including the starting vertex. Trail
reconstruction instead checks whether the labelled edge `(u,a,v)` already
occurs. Walk reconstruction allows both repeated vertices and repeated edges.

Shortest reconstruction first settles minimum distances from root
configurations. It then propagates prefixes only through transitions that
increase this distance by one. Since different accepting automaton states
can reach the same graph endpoint at different distances, a final pass keeps
the minimum-length answers for that endpoint, retaining ties.

The caller supplies a maximum path length and a total answer-count limit.
The count limit is shared across the query, rather than applied separately
to each endpoint. Shortest filtering runs after enumeration reaches that
limit, so the final number of returned paths can be smaller than the cap.

## Technical choices

- A Boolean frontier and two custom semirings separate automaton-state
  collection from labelled predecessor construction.
- Both matrix products use GraphBLAS AUTO method selection. The first product
  applies the transpose descriptor to the automaton matrix; the caller
  prepares graph directions before invoking the algorithm.
- `GrB_Matrix_nvals(H)` skips the graph multiplication for labels whose
  intermediate state matrix is empty in the current iteration.
- `GxB_Matrix_eWiseUnion` compares candidate sets with stored predecessor sets
  and merges changed cells into `P`, using structural masks to restrict work.
- `GrB_Matrix_select_BOOL` removes stored false frontier entries;
  `GrB_Matrix_nvals` then supplies the loop's termination condition.
- C and P use one registered predecessor-set type. Each C cell has one
  sorted variable-size block; a P cell has an immutable chain of sorted delta
  blocks. Candidate unions reserve the sum of input sizes and retain the actual
  distinct count; capacity records allocated storage.
- Persistent predecessor sets use immutable chains of sorted delta blocks;
  updates prepend only new records and share the existing chain.
- Each shared C/P value has a fixed 128-bit Bloom filter. C builds a valid
  filter before accumulation; P uses it for predecessor membership.
  A negative result skips exact lookup; a positive result requires binary
  searches in the sorted blocks.
- A query-wide hash table with linear probing indexes memo cells by
  `(state, vertex)`. Separate chained hash indexes deduplicate each cell's
  prefixes and the emitted graph paths.
- An active hash set tracks prefix vertices for simple paths or labelled
  edges for trails. Moving between prefixes changes only their nonshared
  portions, without copying an entire visited set for each extension.
- Hashing uses SplitMix64 mixing. Full keys or path sequences are compared
  on collisions; neither Bloom positives nor matching hashes establish equality.
- Dependency cursors track consumed prefixes. An active-recursion flag
  prevents reentering the same dependency; its outer loop consumes prefixes
  appended through a cycle.
- Temporary predecessor blocks use an iteration-local allocation pool.
  `GrB_Matrix_wait` materializes updates to `P` before that pool is released.
- Path nodes are allocated in blocks and shared through prefix pointers.
  Persistent predecessor blocks and memo indexes are query-owned; result
  nodes are released together by `LAGraph_2RpqPath_FreePaths`.
- User-defined GraphBLAS types carry C definitions for internal JIT kernels
  that copy or select their values; the custom indexed multipliers use
  generic callbacks.

## Pseudocode

`Nᵃ`/`Gᵃ` are label-wise automaton/graph adjacency matrices;
`QS`/`QF` are initial/accepting states; `S` contains sources; `σ` selects
semantics. `B` stores roots, `H` state sets, and `C` candidate predecessor
sets. `Lmax`/`Kmax` bound path length/total result count.

### Phase 1 — build the predecessor matrix

```
Input:  {Nᵃ}, {Gᵃ}, QS, QF, S, σ, Lmax, Kmax
Output: Pathsσ — distinct accepted graph paths

1. Obtain the Boolean decomposition {Nᵃ} of the automaton by label.
2. Obtain the Boolean decomposition {Gᵃ} of the graph using the same labels.
3. B ← 0; P ← 0.
4. For each q ∈ QS, s ∈ S: B[q,s] ← true; then M ← B.
5. While nvals(M) ≠ 0:
   5.1. H ← 0; C ← 0; M′ ← 0.
   5.2. For each label a present in both decompositions:
        H ← (Nᵃ)ᵀ ⊗state M
        If nvals(H) = 0: continue with the next label.
        C ← C ∪ (H ⊗pred,a Gᵃ)
   5.3. At positions in C, compute M′[p,v] ← (C[p,v] \ P[p,v] ≠ ∅).
   5.4. Remove stored false values from M′; k ← nvals(M′).
   5.5. If k ≠ 0:
        at positions in M′: P[p,v] ← P[p,v] ∪ C[p,v];
        finish materializing P; C-only values are also copied into query-owned blocks.
   5.6. M ← M′; free H, C, the previous M, and temporary blocks.
6. T ← distinct columns of accepting rows in P and B.
7. Pathsσ ← Reconstruct(P, B, QF, T, σ, Lmax, Kmax).
8. Free P, B, and working memory; return Pathsσ.
```

### Phase 2 — reconstruct paths

```
Input: P, B, QF, T, σ, Lmax, Kmax
Output: an array of distinct accepted paths

1. Create a query-wide memo keyed by (state, vertex).
2. For each vertex v ∈ T and each q ∈ QF:
   2.1. Obtain memo cell t = (q,v); remember the start of the dependency list.
   2.2. Expand previously unloaded predecessor cells, starting from t:
        register dependencies source → destination;
        create length-0 prefixes in root cells.
   2.3. For shortest, finish propagating minimum distances.
   2.4. Make t the current target; publish its already known prefixes.
   2.5. Start processing the newly registered dependencies.
3. When processing a dependency e = (s → d, a):
   3.1. If e is already active in recursion: return.
   3.2. While e.cursor < the number of prefixes in s and Kmax is not reached:
        take the next prefix π; advance e.cursor immediately;
        check length, shortest distance, and then the semantics of π + (a,d);
        if rejected, continue with the next prefix;
        save the new extension in memo[d] if it is not already present;
        if d is the current target, add the new answer without duplicates;
        for a new prefix, recursively process the dependencies from d.
4. For shortest, after enumeration, retain the minimum length per endpoint vertex
   across accepting states.
5. Destroy auxiliary tables and dependencies; return the path array with ownership
   of its shared node storage.
```

## GraphBLAS dependency

Use upstream SuiteSparse:GraphBLAS commit
[`be04a0e42b4f074fac159ead9d5840880b2704cd`](https://github.com/DrTimothyAldenDavis/GraphBLAS/commit/be04a0e42b4f074fac159ead9d5840880b2704cd).
The repository is [DrTimothyAldenDavis/GraphBLAS](https://github.com/DrTimothyAldenDavis/GraphBLAS); no fork is required.

## Ownership and scope

This common commit keeps both eWiseUnion calls and the original predecessor
fixed point. It changes representation, not the frontier criterion. All
allocations are registered before publication; GraphBLAS copies handles only.
Temporary C blocks, including discarded intermediate union results, are freed
after materialization. P deltas are separately query-owned until reconstruction
finishes. Reconstruction never dereferences a C allocator context retained in a
handle. The eWiseAdd/adoption and matrix-list/Seen variants branch from this
baseline and document their own lifetime rules.

## Internal profiling variant

This branch keeps the same traversal/reconstruction pseudocode and limits API.
The C implementation records per-operation call/wait time, matrix and block
capacity snapshots, allocation and membership counters, and cumulative
reconstruction progress into the explicitly configured profile stream.
No GraphBLAS callback performs file I/O. See
[profile format and invocation](../benchmark/rpq_profile.md).
