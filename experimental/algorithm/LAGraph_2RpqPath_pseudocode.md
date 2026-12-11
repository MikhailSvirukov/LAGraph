# RPQ path enumeration — immutable candidate matrices and Seen

This variant replaces the cumulative predecessor matrix P with a collection
of iteration results C₁, C₂, …. It shares the public API, input preparation,
path semantics and per-query length/count limits with the baseline.

## Phase 1 — discover configurations and retain transitions

A configuration `(q,u)` pairs an automaton state with a graph vertex. The
Boolean root matrix B contains QS × S. Seen stores all discovered configurations;
M contains exactly the configurations to expand in the current iteration.

For each matching label, the first product collects predecessor automaton
states through the transposed automaton matrix. The second follows graph
edges and constructs labelled predecessor triples. The destination is given
by the candidate cell coordinates; its value contains triples `(q,u,a)`.
Candidate reduction within an iteration still merges sorted sets. There is
no predecessor-list merge, membership search or Bloom filter across iterations.

After computing C, a complemented structural Seen mask selects previously
undiscovered destinations into a Boolean next frontier. Each configuration
is expanded once: its outgoing transitions depend on graph/automaton inputs,
not on which path prefix reached it. New prefixes propagate in phase 2.

Retain all transitions of every nonempty C, including the last iteration
whose next frontier is empty. Transitions into already discovered destinations
may close cycles and must not be masked out of the stored matrices.

## Pseudocode

Nᵃ/Gᵃ are label-wise Boolean automaton/graph adjacency matrices;
QS/QF are initial/accepting states, S contains sources, and σ selects semantics.
Lmax/Kmax bound path length and the total answer count.

### Phase 1

```text
Input: {Nᵃ}, {Gᵃ}, QS, QF, S, σ, Lmax, Kmax

1. Prepare graph and automaton decompositions and shared label bindings.
2. B ← QS × S; Seen ← copy(B); M ← copy(B); matrices ← empty collection.
3. While nvals(M) ≠ 0:
   3.1. H ← 0; C ← 0; M′ ← 0.
   3.2. For each matching label a:
        H ← (Nᵃ)ᵀ ⊗state M
        If nvals(H) = 0: continue.
        C ← predecessor_union(C, H ⊗pred,a Gᵃ)
   3.3. Materialize C and check callback allocation errors.
   3.4. M′ ← apply(true, C) under complemented structural Seen, with REPLACE.
        k ← nvals(M′); this resolves M′ before changing Seen.
   3.5. Seen ← Seen OR M′.
   3.6. If C is nonempty:
        mark all blocks referenced by its cells;
        retain these blocks and append C to matrices;
        free other temporary allocations, including intermediate union results.
        Do this even if k = 0.
   3.7. M ← M′; free H, old M, unstored C and remaining temporaries.
4. Materialize Seen.
5. T ← distinct columns in accepting rows of Seen (including accepting roots).
6. Pathsσ ← Reconstruct(matrices, B, QF, T, σ, Lmax, Kmax).
7. Free matrices, Seen, B and their owned blocks; return Pathsσ.
```

Seen contains stored true values only. Updating it combines Boolean values,
never predecessor lists. Its storage is independent of B and the initial M.

### Phase 2 — reconstruct with early dependency deduplication

```text
1. Create a query-wide memo keyed by (state, vertex).
   Allocate one reusable scratch hash table for predecessor triples.
2. For each target vertex v and accepting state q:
   2.1. Obtain memo target t = (q,v); remember the dependency-list head.
   2.2. Iteratively load previously unloaded configurations starting from t:
        For each configuration d taken from the load queue:
          mark it loaded to prevent self-loop rescheduling;
          clear the scratch table ONCE for d;
          for EVERY saved matrix Cᵢ:
            for each triple r = (state,vertex,label) in Cᵢ[d]:
              if r is already in scratch: skip before MemoGet/MemoEdge;
              insert r, comparing complete keys on hash collisions;
              obtain source memo cell s = (r.state,r.vertex);
              register dependency s —r.label→ d;
              schedule s if neither loaded nor scheduled.
          seed a zero-length prefix if d is a root.
        Finish reading all matrices for d before loading another configuration.
   2.3. For shortest, finish minimum-distance propagation.
   2.4. Make t the current target and publish its known prefixes.
   2.5. Process newly registered dependencies.
3. For dependency e = (s → d, a):
   3.1. If e is active in recursion: return.
   3.2. While e.cursor < s.prefix_count and Kmax is not reached:
        take the next prefix and advance the cursor immediately;
        check length, shortest distance and selected semantics;
        save a distinct accepted extension in memo[d];
        publish it if d is the current target;
        for a newly saved prefix, process d's dependent edges recursively.
4. For shortest, keep minimum-length answers per graph endpoint, including ties.
5. Free memo/dependencies/scratch; return paths owning their shared node storage.
```

The scratch table is logically local to a destination, not a saved matrix.
It is not cleared between Cᵢ for the same destination. A generation counter
resets it without repeatedly clearing a large allocated buffer; wrap performs
a real clear. Capacity is reused between destinations and released after the
query. State, vertex and label all participate in equality. A repeated source
configuration with a different label/destination is a distinct dependency.

With one-time expansion and candidate-set reduction, exact transition duplicates
are not expected across iterations; the early hash check is nevertheless kept
as the agreed experiment and is tested with deliberately repeated records.
Distinct automaton runs can still yield equal graph paths: memo-prefix and
output deduplication remain necessary.

## Representation and ownership

A candidate value is a two-pointer handle: allocator context and one sorted
variable-size record block. The block stores its actual count, allocated
capacity, an ownership-list link and a retention marker. There is no previous
chain, cumulative count or Bloom filter. Products allocate an exact-size block;
within-C unions allocate the sum-size bound and keep the actual distinct count.

GraphBLAS copies handles only. Every allocation is registered before publication.
After materializing C, an iterator marks reachable final blocks, and an ownership
sweep retains each allocation once while freeing discarded intermediate results.
The allocator context is borrowed during traversal only; reconstruction never
dereferences it. All matrices/consumers are finished before their blocks are freed.
On errors, finish pending readers and release each allocation exactly once.

Accepted targets are selected from sparse accepting rows of Seen, avoiding a
scan over all graph vertices. Result nodes own no references into C or Seen and
remain valid after matrix storage and reconstruction tables are destroyed.

## GraphBLAS dependency

Use upstream [DrTimothyAldenDavis/GraphBLAS](https://github.com/DrTimothyAldenDavis/GraphBLAS)
commit [`be04a0e42b4f074fac159ead9d5840880b2704cd`](https://github.com/DrTimothyAldenDavis/GraphBLAS/commit/be04a0e42b4f074fac159ead9d5840880b2704cd).
Both products retain AUTO selection. Definitions of the two-pointer UDT are
provided for internal JIT copy/select kernels; custom indexed multipliers use
generic callbacks. No GraphBLAS fork is required.

## Internal profiling variant

This branch keeps the matrix-list algorithm and adds instrumentation inside C.
The benchmark supplies a caller-owned FILE through SetProfile; the algorithm
writes schema-2 TSV records and never closes that FILE. In addition to existing
product, allocation, semantic and memo counters, events include front_apply,
seen_update and save_C, with structure snapshots and cumulative collection
bytes/blocks/records. Reconstruction records all-matrix lookups, full-triple
hash attempts, unique/duplicate keys, occupied-slot probes, growth/reset costs,
capacity and memory. Repeated dependencies are counted before being skipped.
Profile operation wrappers explicitly materialize outputs; snapshots, I/O and
clock reads add costs, so compare performance on the ordinary branch as well.
