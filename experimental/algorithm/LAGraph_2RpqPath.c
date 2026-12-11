//------------------------------------------------------------------------------
// LAGraph_2RpqPath.c: regular path enumeration through predecessor matrices
//------------------------------------------------------------------------------
// SPDX-License-Identifier: BSD-2-Clause
//
// Query lifecycle: initialize metadata, collect C matrices, reconstruct, clean up.
// Each frontier configuration is expanded once. For each matching label a:
//
//   H[p,j] = { q : N_a[q,p] && M[q,j] },
//   C[p,i] = { (q,j,a) : q belongs to H[p,j] && G_a[j,i] }.
//
// The next frontier is pattern(C) minus Boolean Seen; no predecessor lists are
// compared across iterations. All final C blocks are retained, including the
// last iteration's cycle-closing transitions. Reconstruction loads a destination
// from every saved matrix and deduplicates full triples before creating edges.
// Returned path nodes do not reference candidate matrices or scratch storage.
// Optimizations, including minor ones, require the user's prior approval.

// The input helpers own no memory; workspace cleanup is enabled before Init.
#define LG_FREE_WORK ;
#define LG_FREE_ALL LG_FREE_WORK

#include "LG_internal.h"
#include "LAGraphX.h"
#include "LG_RpqPath_profile.h"
#include <stdatomic.h>

// Input correctness is the caller's responsibility.

// Defaults apply when the caller supplies no per-query limits.
static const LAGraph_RpqPathLimits LG_RpqPath_DefaultLimits = { 60000, 100000 } ;

//------------------------------------------------------------------------------
// Predecessor records and first-product state sets (H)
//------------------------------------------------------------------------------

// One incoming product-graph edge. Its destination is given by the C cell
// indices; these fields identify the predecessor configuration and edge label.
typedef struct
{
    GrB_Index state ;               // predecessor NFA state q
    GrB_Index vertex ;              // predecessor graph vertex j
    size_t label ;                  // traversed label a
}
LG_RpqPath_Predecessor ;

// H value: header + nr state slots, with a fixed GraphBLAS type size per query.
// The first count slots hold sorted distinct states; unused slots are zero.
// capacity == nr lets callbacks fill the entire value without global state.
typedef struct
{
    size_t count ;
    size_t capacity ;
    GrB_Index states [] ;
}
LG_RpqPath_StateSet ;

/**
 * @brief Union two sorted state sets without allocation.
 * @param[out] z Full StateSet buffer (header + capacity slots); may alias x or y.
 * @param[in] x Sorted distinct states in the query-specific StateSet type.
 * @param[in] y Sorted distinct states with the same type and capacity as x.
 * The result is sorted and distinct, with unused slots zeroed.  States lie in
 * [0, capacity), so the union fits.  Merge/move costs O(x->count + y->count);
 * clearing unused slots costs O(capacity - result->count).
 */
static void LG_RpqPath_UnionStates (void *z, const void *x, const void *y)
{
    LG_RpqPath_StateSet *result = z ;
    const LG_RpqPath_StateSet *left = x ;
    const LG_RpqPath_StateSet *right = y ;

    size_t i = left->count ;
    size_t j = right->count ;
    size_t capacity = left->capacity ;
    size_t output = capacity ;

    // Merge the largest remaining indices into the end of the output buffer.
    // Since the union fits capacity slots, each write is past all unread
    // indices in either input, including when result aliases left or right.
    while (i > 0 || j > 0)
    {
        GrB_Index q ;
        if (j == 0 || (i > 0 && left->states[i-1] > right->states[j-1]))
        {
            q = left->states[--i] ;
        }
        else if (i == 0 || right->states[j-1] > left->states[i-1])
        {
            q = right->states[--j] ;
        }
        else
        {
            // Equal indices occur once in the union; consume both inputs.
            q = left->states[--i] ;
            j-- ;
        }
        result->states[--output] = q ;
    }

    // The merged suffix is already ascending.  Move it to the beginning and
    // restore the same canonical representation used by the singleton product.
    size_t count = capacity - output ;
    memmove (result->states, result->states + output,
        count * sizeof (GrB_Index)) ;
    result->count = count ;
    result->capacity = capacity ;
    memset (result->states + result->count, 0,
        (capacity - result->count) * sizeof (GrB_Index)) ;
}

/**
 * @brief Multiply Boolean entries into a singleton predecessor-state set.
 *
 * @param[out] z GraphBLAS buffer for one StateSet value with nr reserved slots.
 * @param[in] x Boolean entry of the NFA matrix in its selected direction.
 * @param[in] ix Row index of x in the multiplication; unused.
 * @param[in] jx Column index of x in the multiplication; unused.
 * @param[in] y Boolean entry of the unchanged frontier.
 * @param[in] iy Row index of y, the predecessor NFA state q to record.
 * @param[in] jy Column index of y, the graph vertex; unused in this product.
 * @param[in] theta Bound GrB_UINT64 scalar containing nr, the set capacity.
 *
 * Returns {iy} when both Boolean entries are true, otherwise the empty set.
 * Using the frontier's row identifies q for either N^T x M or N x M.
 * This callback uses the exact GxB_index_binary_function signature.
 */
static void LG_RpqPath_CollectState
(
    void *z,
    const void *x,
    GrB_Index ix,
    GrB_Index jx,
    const void *y,
    GrB_Index iy,
    GrB_Index jy,
    const void *theta
)
{
    (void) ix ;
    (void) jx ;
    (void) jy ;
    bool active = (*(const bool *) x && *(const bool *) y) ;
    size_t capacity = (size_t) *(const uint64_t *) theta ;
    LG_RpqPath_StateSet *result = z ;
    memset (result, 0,
        sizeof (LG_RpqPath_StateSet) + capacity * sizeof (GrB_Index)) ;
    result->capacity = capacity ;
    if (active)
    {
        result->count = 1 ;
        result->states[0] = iy ;
    }
}

//------------------------------------------------------------------------------
// Shared predecessor values: one sorted C block or an immutable P delta chain
//------------------------------------------------------------------------------

// Records are immutable after publication. allocation_next is a
// separate ownership list, including intermediate results discarded by GraphBLAS.
// capacity records the actual allocation, which may exceed count after a union.
typedef struct LG_RpqPath_Block
{
    size_t count, capacity ;
    struct LG_RpqPath_Block *allocation_next ;
    bool retained ;                 // changed only after all callbacks finish
    LG_RpqPath_Predecessor records [] ;
}
LG_RpqPath_Block ;

typedef struct LG_RpqPath_BlockPool
{
    _Atomic (LG_RpqPath_Block *) allocations ;
    atomic_int error ;
    LG_RpqPath_Profile *profile ;
}
LG_RpqPath_BlockPool ;

// Every candidate cell owns one immutable sorted variable-size block. There
// is no cumulative P chain, total-chain count, or predecessor Bloom filter.
// pool is borrowed only by traversal callbacks. Reconstruction reads head and
// never dereferences a pool pointer retained in a materialized matrix value.
typedef struct
{
    LG_RpqPath_BlockPool *pool ;
    LG_RpqPath_Block *head ;
}
LG_RpqPath_PredecessorSet ;

static uint64_t LG_RpqPath_Hash (uint64_t x)
{
    x = (x ^ (x >> 30)) * UINT64_C (0xbf58476d1ce4e5b9) ;
    x = (x ^ (x >> 27)) * UINT64_C (0x94d049bb133111eb) ;
    return (x ^ (x >> 31)) ;
}

// Register before publishing the pointer. Concurrent callbacks only prepend;
// no block can disappear until the owning matrix operations have finished.
static int LG_RpqPath_BlockAllocate
(
    LG_RpqPath_BlockPool *pool, size_t capacity,
    LG_RpqPath_Block **result, char *msg
)
{
    *result = NULL ;
    if (capacity > (SIZE_MAX - sizeof (LG_RpqPath_Block)) /
        sizeof (LG_RpqPath_Predecessor)) return (GrB_OUT_OF_MEMORY) ;
    size_t bytes = sizeof (LG_RpqPath_Block) +
        capacity * sizeof (LG_RpqPath_Predecessor) ;
    LG_RpqPath_Block *block = NULL ;
    int info = LAGraph_Malloc ((void **) &block, 1, bytes, msg) ;
    if (info != GrB_SUCCESS) return (info) ;
    block->count = 0 ; block->capacity = capacity ;
    block->retained = false ;
    LG_RpqPath_Block *head = atomic_load (&pool->allocations) ;
    do { block->allocation_next = head ; }
    while (!atomic_compare_exchange_weak (&pool->allocations, &head, block)) ;
    LG_RpqPath_ProfileAdd (pool->profile, LG_RPQ_temp_allocations, 1) ;
    LG_RpqPath_ProfileAdd (pool->profile, LG_RPQ_temp_allocated_bytes, bytes) ;
    *result = block ;
    return (GrB_SUCCESS) ;
}

static LG_RpqPath_Block *LG_RpqPath_PoolAcquire
(
    LG_RpqPath_BlockPool *pool, size_t capacity
)
{
    if (atomic_load (&pool->error) != GrB_SUCCESS) return (NULL) ;
    LG_RpqPath_Block *block = NULL ;
    int info = LG_RpqPath_BlockAllocate (pool, capacity, &block, NULL) ;
    if (info != GrB_SUCCESS) atomic_store (&pool->error, info) ;
    return (block) ;
}

// Reset only after all matrices/callbacks have stopped reading these blocks.
static void LG_RpqPath_PoolReset (LG_RpqPath_BlockPool *pool)
{
    LG_RpqPath_Block *block = atomic_exchange (&pool->allocations, NULL) ;
    while (block != NULL)
    {
        LG_RpqPath_Block *next = block->allocation_next ;
        LAGraph_Free ((void **) &block, NULL) ;
        block = next ;
    }
    atomic_store (&pool->error, GrB_SUCCESS) ;
}

static void LG_RpqPath_PoolDestroy (LG_RpqPath_BlockPool *pool)
{
    LG_RpqPath_PoolReset (pool) ;
}

static int LG_RpqPath_ComparePredecessors
(
    const LG_RpqPath_Predecessor *left,
    const LG_RpqPath_Predecessor *right
)
{
    if (left->state < right->state) return (-1) ;
    if (left->state > right->state) return (1) ;
    if (left->vertex < right->vertex) return (-1) ;
    if (left->vertex > right->vertex) return (1) ;
    if (left->label < right->label) return (-1) ;
    if (left->label > right->label) return (1) ;
    return (0) ;
}

// C reduction still merges sorted sets. Reserve the upper bound in one
// allocation, write once, and retain the actual distinct count. Input handles
// are captured first because GraphBLAS may alias z with an operand.
static void LG_RpqPath_UnionPredecessors (void *z, const void *x, const void *y)
{
    LG_RpqPath_PredecessorSet left = *(const LG_RpqPath_PredecessorSet *) x ;
    LG_RpqPath_PredecessorSet right = *(const LG_RpqPath_PredecessorSet *) y ;
    LG_RpqPath_PredecessorSet result = { .pool = left.pool } ;
    size_t left_count = left.head == NULL ? 0 : left.head->count ;
    size_t right_count = right.head == NULL ? 0 : right.head->count ;
    if (left_count > SIZE_MAX - right_count)
        atomic_store (&result.pool->error, GrB_OUT_OF_MEMORY) ;
    else if (left_count + right_count != 0)
    {
        LG_RpqPath_Block *block = LG_RpqPath_PoolAcquire (
            result.pool, left_count + right_count) ;
        if (block != NULL)
        {
            size_t i = 0, j = 0 ;
            while (i < left_count || j < right_count)
            {
                const LG_RpqPath_Predecessor *record ;
                if (i == left_count) record = &right.head->records[j++] ;
                else if (j == right_count) record = &left.head->records[i++] ;
                else
                {
                    int order = LG_RpqPath_ComparePredecessors (
                        &left.head->records[i], &right.head->records[j]) ;
                    record = order <= 0 ? &left.head->records[i] :
                        &right.head->records[j] ;
                    if (order <= 0) i++ ;
                    if (order >= 0) j++ ;
                }
                block->records[block->count++] = *record ;
            }
            result.head = block ;
        }
    }
    LG_RpqPath_ProfileAdd (result.pool->profile, LG_RPQ_union_calls, 1) ;
    LG_RpqPath_ProfileAdd (result.pool->profile, LG_RPQ_union_input_records, left_count + right_count) ;
    size_t written = result.head == NULL ? 0 : result.head->count ;
    LG_RpqPath_ProfileAdd (result.pool->profile, LG_RPQ_union_duplicates,
        left_count + right_count >= written ? left_count + right_count - written : 0) ;
    LG_RpqPath_ProfileAdd (result.pool->profile, LG_RPQ_temp_records_written, written) ;
    *(LG_RpqPath_PredecessorSet *) z = result ;
}

typedef struct
{
    LG_RpqPath_BlockPool *pool ;
    size_t label ;
}
LG_RpqPath_PredecessorContext ;

// H already contains increasing states. The output count is known before
// allocation, and all records share jx/label, so one exact-sized sorted block
// suffices; the completed matrix keeps its final blocks until reconstruction.
static void LG_RpqPath_CollectPredecessors
(
    void *z, const void *x, GrB_Index ix, GrB_Index jx,
    const void *y, GrB_Index iy, GrB_Index jy, const void *theta
)
{
    (void) ix ; (void) iy ; (void) jy ;
    const LG_RpqPath_StateSet *states = x ;
    const LG_RpqPath_PredecessorContext *context = theta ;
    LG_RpqPath_PredecessorSet result = { .pool = context->pool } ;
    if (*(const bool *) y && states->count != 0)
    {
        LG_RpqPath_Block *block = LG_RpqPath_PoolAcquire (
            context->pool, states->count) ;
        if (block != NULL)
        {
            for (size_t k = 0 ; k < states->count ; k++)
            {
                LG_RpqPath_Predecessor record =
                    { .state = states->states[k], .vertex = jx,
                      .label = context->label } ;
                block->records[k] = record ;
            }
            block->count = states->count ;
            result.head = block ;
        }
    }
    LG_RpqPath_ProfileAdd (context->pool->profile, LG_RPQ_product_calls, 1) ;
    size_t produced = result.head == NULL ? 0 : result.head->count ;
    LG_RpqPath_ProfileAdd (context->pool->profile, LG_RPQ_product_records, produced) ;
    LG_RpqPath_ProfileAdd (context->pool->profile, LG_RPQ_temp_records_written, produced) ;
    *(LG_RpqPath_PredecessorSet *) z = result ;
}

// JIT kernels copy this exact two-pointer handle; block ownership is external.
#define LG_RPQ_PREDECESSOR_TYPE_DEFN \
    "#include <stddef.h>\n#include <stdint.h>\n" \
    "#ifndef LG_RPQ_PREDECESSOR_TYPE_DEFINED\n" \
    "#define LG_RPQ_PREDECESSOR_TYPE_DEFINED\n" \
    "typedef struct { struct LG_RpqPath_BlockPool *pool; " \
    "struct LG_RpqPath_Block *head; " \
    "} LG_RpqPath_PredecessorSet;\n#endif\n"
#define LG_RPQ_PREDECESSOR_CONTEXT_DEFN \
    "#include <stddef.h>\n" \
    "#ifndef LG_RPQ_PREDECESSOR_CONTEXT_DEFINED\n" \
    "#define LG_RPQ_PREDECESSOR_CONTEXT_DEFINED\n" \
    "typedef struct { struct LG_RpqPath_BlockPool *pool; size_t label; " \
    "} LG_RpqPath_PredecessorContext;\n#endif\n"
// Matrix snapshots run only after materialization, outside operation timers.
// kind: 0 BOOL, 1 H state sets, 2 C temporary sets, 3 P stored sets.
static int LG_RpqPath_ProfilePointerOrder (const void *a, const void *b)
{
    uintptr_t x = (uintptr_t) *(const void *const *) a ;
    uintptr_t y = (uintptr_t) *(const void *const *) b ;
    return (x > y) - (x < y) ;
}
static void LG_RpqPath_ProfileMatrix (LG_RpqPath_Profile *p,
    const char *name, GrB_Matrix matrix, int kind)
{
    if (p == NULL || matrix == NULL) return ;
    double start = LAGraph_WallClockTime () ;
    GrB_Index nvals = 0, rows = 0, cols = 0 ;
    size_t bytes = 0 ;
    int32_t format = 0, sparsity = 0 ;
    GxB_Iterator it = NULL ;
    void *value = NULL ;
    const void **blocks = NULL ;
    size_t block_count = 0, block_capacity = 0 ;
    uint64_t records = 0, nonempty = 0, max_records = 0, chain_sum = 0, chain_max = 0 ;
    int info = GrB_Matrix_nvals (&nvals, matrix) ;
    if (info != GrB_SUCCESS) goto snapshot_end ;
    info = GrB_Matrix_nrows (&rows, matrix) ;
    if (info != GrB_SUCCESS) goto snapshot_end ;
    info = GrB_Matrix_ncols (&cols, matrix) ;
    if (info != GrB_SUCCESS) goto snapshot_end ;
    info = GxB_Matrix_memoryUsage (&bytes, matrix) ;
    if (info != GrB_SUCCESS) goto snapshot_end ;
    info = GxB_Matrix_Option_get_INT32 (matrix, GxB_FORMAT, &format) ;
    if (info != GrB_SUCCESS) goto snapshot_end ;
    info = GxB_Matrix_Option_get_INT32 (matrix, GxB_SPARSITY_STATUS, &sparsity) ;
    if (info != GrB_SUCCESS) goto snapshot_end ;
    size_t value_size = kind == 1 ? sizeof (LG_RpqPath_StateSet) + rows * sizeof (GrB_Index) :
        kind == 2 ? sizeof (LG_RpqPath_PredecessorSet) : sizeof (LG_RpqPath_PredecessorSet) ;
    value = malloc (value_size) ;
    if (value == NULL) { info = GrB_OUT_OF_MEMORY ; goto snapshot_end ; }
    info = GxB_Iterator_new (&it) ;
    if (info != GrB_SUCCESS) goto snapshot_end ;
    info = GxB_Matrix_Iterator_attach (it, matrix, NULL) ;
    if (info != GrB_SUCCESS) goto snapshot_end ;
    for (info = GxB_Matrix_Iterator_seek (it, 0) ; info == GrB_SUCCESS ;
         info = GxB_Matrix_Iterator_next (it))
    {
        uint64_t count = 0, chain = 0 ;
        if (kind == 0) count = GxB_Iterator_get_BOOL (it) ? 1 : 0 ;
        else
        {
            GxB_Iterator_get_UDT (it, value) ;
            if (kind == 1) count = ((LG_RpqPath_StateSet *) value)->count ;
            else
            {
                const LG_RpqPath_PredecessorSet *set = value ;
                count = set->head == NULL ? 0 : set->head->count ;
                for (const LG_RpqPath_Block *b = set->head ; b != NULL ; b = NULL)
                {
                    chain++ ;
                    if (block_count == block_capacity)
                    {
                        if (block_capacity > SIZE_MAX / 2 / sizeof (*blocks))
                        { info = GrB_OUT_OF_MEMORY ; goto snapshot_end ; }
                        size_t cap = block_capacity == 0 ? 64 : 2 * block_capacity ;
                        const void **grown = realloc (blocks, cap * sizeof (*blocks)) ;
                        if (grown == NULL) { info = GrB_OUT_OF_MEMORY ; goto snapshot_end ; }
                        blocks = grown ; block_capacity = cap ;
                    }
                    blocks[block_count++] = b ;
                }
            }
        }
        records += count ; nonempty += count != 0 ;
        if (count > max_records) max_records = count ;
        chain_sum += chain ; if (chain > chain_max) chain_max = chain ;
    }
    if (info == GxB_EXHAUSTED) info = GrB_SUCCESS ;
snapshot_end: ;
    char key[96] ;
#define SNAP_U(suffix, n) do { snprintf (key, sizeof (key), "%s_%s", name, suffix) ; LG_RpqPath_ProfileU (p, key, n) ; } while (0)
    snprintf (key, sizeof (key), "%s_snapshot_status", name) ;
    LG_RpqPath_ProfileD (p, key, info) ;
    if (info == GrB_SUCCESS)
    {
        SNAP_U ("nvals", nvals) ; SNAP_U ("rows", rows) ; SNAP_U ("cols", cols) ;
        SNAP_U ("matrix_bytes", bytes) ; SNAP_U ("format", format) ; SNAP_U ("sparsity", sparsity) ;
        SNAP_U ("records", records) ; SNAP_U ("nonempty", nonempty) ; SNAP_U ("records_max", max_records) ;
        SNAP_U ("chain_sum", chain_sum) ; SNAP_U ("chain_max", chain_max) ;
        if (kind >= 2)
        {
            if (block_count > 1) qsort (blocks, block_count, sizeof (*blocks), LG_RpqPath_ProfilePointerOrder) ;
            uint64_t unique = 0, reachable_bytes = 0, slots = 0 ;
            for (size_t k = 0 ; k < block_count ; k++)
                if (k == 0 || blocks[k] != blocks[k-1])
                {
                    const LG_RpqPath_Block *block = blocks[k] ;
                    unique++ ; slots += block->capacity ;
                    reachable_bytes += sizeof (*block) + block->capacity * sizeof (LG_RpqPath_Predecessor) ;
                }
            SNAP_U ("reachable_blocks", unique) ;
            SNAP_U ("reachable_bytes", reachable_bytes) ;
            SNAP_U ("reachable_slots", slots) ;
            SNAP_U ("unused_slots", slots >= records ? slots - records : 0) ;
            SNAP_U ("snapshot_scratch_bytes", block_capacity * sizeof (*blocks) + value_size) ;
        }
    }
    else p->failed = true ;
#undef SNAP_U
    GrB_free (&it) ; free (value) ; free (blocks) ;
    double elapsed = 1000 * (LAGraph_WallClockTime () - start) ;
    p->stats_ms += elapsed ;
    snprintf (key, sizeof (key), "%s_snapshot_ms", name) ;
    LG_RpqPath_ProfileD (p, key, elapsed) ;
}
// Account allocation capacity, including intermediates and unused union tails.
static void LG_RpqPath_ProfilePool (LG_RpqPath_Profile *p, LG_RpqPath_BlockPool *pool)
{
    if (p == NULL) return ;
    double start = LAGraph_WallClockTime () ;
    uint64_t count = 0, records = 0, slots = 0, bytes = 0 ;
    for (const LG_RpqPath_Block *b = atomic_load (&pool->allocations) ;
         b != NULL ; b = b->allocation_next)
    {
        count++ ; records += b->count ; slots += b->capacity ;
        bytes += sizeof (*b) + b->capacity * sizeof (LG_RpqPath_Predecessor) ;
    }
    LG_RpqPath_ProfileU (p, "pool_blocks", count) ;
    LG_RpqPath_ProfileU (p, "pool_bytes", bytes) ;
    LG_RpqPath_ProfileU (p, "pool_records", records) ;
    LG_RpqPath_ProfileU (p, "pool_slots", slots) ;
    LG_RpqPath_ProfileU (p, "pool_unused_slots", slots - records) ;
    p->stats_ms += 1000 * (LAGraph_WallClockTime () - start) ;
}
static void LG_RpqPath_ProfileCounters (LG_RpqPath_Profile *p, bool reset)
{
    if (p == NULL) return ;
    for (int k = 0 ; k < LG_RPQ_COUNTER_COUNT ; k++)
    {
        uint64_t value = reset ? atomic_exchange (&p->counters[k], 0) : atomic_load (&p->counters[k]) ;
        LG_RpqPath_ProfileU (p, LG_RpqPath_CounterNames[k], value) ;
    }
}

// One traversal produces a collection of immutable candidate matrices. The
// Seen matrix contains all reachable configurations, including roots; it is
// retained for sparse accepting-target selection during reconstruction.
typedef struct
{
    GrB_Matrix *matrices ;
    size_t count, capacity ;
    GrB_Matrix seen ;
    LG_RpqPath_Block *allocations ;
    LG_RpqPath_Profile *profile ;
    size_t matrix_bytes, block_bytes, block_count, record_count, slots ;
}
LG_RpqPath_MatrixList ;

static void LG_RpqPath_MatrixListFree (LG_RpqPath_MatrixList *list)
{
    for (size_t k = 0 ; k < list->count ; k++) GrB_free (&list->matrices[k]) ;
    LAGraph_Free ((void **) &list->matrices, NULL) ;
    GrB_free (&list->seen) ;
    // All stored matrices were materialized before publication. Destroy their
    // handles before freeing blocks; no returned path points into these blocks.
    LG_RpqPath_Block *block = list->allocations ;
    while (block != NULL)
    {
        LG_RpqPath_Block *next = block->allocation_next ;
        LAGraph_Free ((void **) &block, NULL) ;
        block = next ;
    }
    *list = (LG_RpqPath_MatrixList) { 0 } ;
}

// Called after C and all callbacks using its pool have materialized. Keep only
// final blocks reachable from C, not intermediate reduction/product results.
// Each allocation is owned by exactly one list, even if an iso matrix copies
// the same handle into several cells. No record arrays are copied or merged.
static int LG_RpqPath_MatrixListAppend
(
    LG_RpqPath_MatrixList *list, GrB_Matrix *C,
    LG_RpqPath_BlockPool *pool, char *msg
)
{
    GrB_Index nvals = 0 ;
    int info = GrB_Matrix_nvals (&nvals, *C) ;
    if (info != GrB_SUCCESS || nvals == 0) return (info) ;
    if (list->count == list->capacity)
    {
        if (list->capacity > SIZE_MAX / 2 / sizeof (*list->matrices))
            return (GrB_OUT_OF_MEMORY) ;
        size_t capacity = list->capacity == 0 ? 8 : 2 * list->capacity ;
        info = LAGraph_Realloc ((void **) &list->matrices, capacity,
            list->capacity, sizeof (*list->matrices), msg) ;
        if (info != GrB_SUCCESS) return (info) ;
        list->capacity = capacity ;
    }
    GxB_Iterator iterator = NULL ;
    info = GxB_Iterator_new (&iterator) ;
    if (info != GrB_SUCCESS) return (info) ;
    info = GxB_Matrix_Iterator_attach (iterator, *C, NULL) ;
    if (info == GrB_SUCCESS)
    {
        info = GxB_Matrix_Iterator_seek (iterator, 0) ;
        while (info == GrB_SUCCESS)
        {
            LG_RpqPath_PredecessorSet value ;
            GxB_Iterator_get_UDT (iterator, &value) ;
            if (value.head != NULL) value.head->retained = true ;
            info = GxB_Matrix_Iterator_next (iterator) ;
        }
        if (info == GxB_EXHAUSTED) info = GrB_SUCCESS ;
    }
    GrB_free (&iterator) ;
    if (info != GrB_SUCCESS) return (info) ;

    LG_RpqPath_Block *block = atomic_exchange (&pool->allocations, NULL) ;
    while (block != NULL)
    {
        LG_RpqPath_Block *next = block->allocation_next ;
        size_t bytes = sizeof (*block) + block->capacity * sizeof (LG_RpqPath_Predecessor) ;
        if (block->retained)
        {
            list->block_bytes += bytes ; list->block_count++ ;
            list->record_count += block->count ; list->slots += block->capacity ;
            LG_RpqPath_ProfileAdd (pool->profile, LG_RPQ_retained_blocks, 1) ;
            LG_RpqPath_ProfileAdd (pool->profile, LG_RPQ_retained_records, block->count) ;
            LG_RpqPath_ProfileAdd (pool->profile, LG_RPQ_retained_bytes, bytes) ;
            block->allocation_next = list->allocations ;
            list->allocations = block ;
        }
        else
        {
            LG_RpqPath_ProfileAdd (pool->profile, LG_RPQ_freed_temp_blocks, 1) ;
            LG_RpqPath_ProfileAdd (pool->profile, LG_RPQ_freed_temp_bytes, bytes) ;
            LAGraph_Free ((void **) &block, NULL) ;
        }
        block = next ;
    }
    size_t bytes = 0 ;
    if (GxB_Matrix_memoryUsage (&bytes, *C) == GrB_SUCCESS) list->matrix_bytes += bytes ;
    list->matrices[list->count++] = *C ;
    *C = NULL ;
    return (GrB_SUCCESS) ;
}

// Cumulative ownership totals; no repeated scan of all retained C matrices.
static void LG_RpqPath_ProfileCollection (const LG_RpqPath_MatrixList *list)
{
    LG_RpqPath_Profile *p = list->profile ;
    LG_RpqPath_ProfileU (p, "saved_matrices", list->count) ;
    LG_RpqPath_ProfileU (p, "saved_matrix_bytes", list->matrix_bytes) ;
    LG_RpqPath_ProfileU (p, "saved_block_bytes", list->block_bytes) ;
    LG_RpqPath_ProfileU (p, "saved_blocks", list->block_count) ;
    LG_RpqPath_ProfileU (p, "saved_records", list->record_count) ;
    LG_RpqPath_ProfileU (p, "saved_slots", list->slots) ;
    LG_RpqPath_ProfileU (p, "saved_unused_slots", list->slots - list->record_count) ;
    LG_RpqPath_ProfileU (p, "matrix_list_bytes", list->capacity * sizeof (*list->matrices)) ;
}

// A structural candidate position denotes a reachable configuration. No
// predecessor membership tests or list scans are required to build the frontier.
static void LG_RpqPath_SetTrue (void *z, const void *x)
{
    (void) x ;
    *(bool *) z = true ;
}

//------------------------------------------------------------------------------
// Query workspace and input decomposition
//------------------------------------------------------------------------------

typedef struct
{
    GrB_Index ng ;                   // number of graph vertices
    GrB_Index nr ;                   // number of automaton states
    size_t nl ;                      // number of label slots

    // Arrays are owned by this workspace; the matrices they reference belong
    // to the caller, who supplies the graph and NFA traversal directions.
    GrB_Matrix *A ;                  // prepared graph decomposition
    GrB_Matrix *N ;                  // prepared NFA decomposition

    GrB_Type state_set_type ;        // H value: header and room for nr states
    GrB_Type predecessor_set_type ;  // C handle: one immutable block per cell

    // Traversal matrices are local to Traverse, never stored in this context.
    LG_RpqPath_Profile *profile ;
}
LG_RpqPath_Workspace ;

/**
 * @brief Release a complete or partially initialized workspace.
 * @param[in,out] workspace Owned pointer address; cleared on return.
 *     NULL/already NULL is accepted.  A/N arrays are owned, their matrices borrowed.
 * @pre Traverse has released its matrices before their value types are freed.
 */
static void LG_RpqPath_Free (LG_RpqPath_Workspace **workspace)
{
    if (workspace == NULL || *workspace == NULL) return ;
    LG_RpqPath_Workspace *work = *workspace ;
    GrB_free (&work->state_set_type) ;
    GrB_free (&work->predecessor_set_type) ;
    LAGraph_Free ((void **) &work->A, NULL) ;
    LAGraph_Free ((void **) &work->N, NULL) ;
    LAGraph_Free ((void **) workspace, NULL) ;
}


/**
 * @brief Borrow one decomposition and determine its dimension.
 * @param[in] graphs Graph or NFA handles; NULL entries denote absent labels.
 * @param[in] nl Number of slots in graphs and matrices.
 * @param[out] matrices Preallocated nl slots receiving graphs[a]->A or NULL.
 * @param[out] dimension Row count of the first available matrix.
 * @param[out] msg Optional LAGRAPH_MSG_LEN error buffer.
 * @return GrB_SUCCESS or GraphBLAS error; outputs may be partially filled.
 * @pre At least one matrix exists; all input dimensions are correct.
 */
static int LG_RpqPath_PrepareDecomposition
(
    LAGraph_Graph *graphs,
    size_t nl,
    GrB_Matrix *matrices,
    GrB_Index *dimension,
    char *msg
)
{
    bool have_dimension = false ;

    for (size_t a = 0 ; a < nl ; a++)
    {
        matrices[a] = NULL ;
        if (graphs[a] == NULL) continue ;
        matrices[a] = graphs[a]->A ;
        if (!have_dimension)
        {
            GRB_TRY (GrB_Matrix_nrows (dimension, matrices[a])) ;
            have_dimension = true ;
        }
    }
    return (GrB_SUCCESS) ;
}

// Only Init owns a workspace.  Its error macros release any partial setup.
#undef LG_FREE_WORK
#define LG_FREE_WORK LG_RpqPath_Free (&work)

/**
 * @brief Create metadata and value types for one query.
 * @param[out] workspace Receives owned workspace, or NULL on error; free with
 *     LG_RpqPath_Free.  Must not contain an unreleased workspace.
 * @param[in] R Borrowed NFA decomposition, nl slots; absent labels may be NULL.
 * @param[in] nl Positive number of slots in R and G.
 * @param[in] G Borrowed graph decomposition, nl slots; absent labels may be NULL.
 * @param[out] msg Optional LAGRAPH_MSG_LEN buffer, cleared on entry.
 * @return GrB_SUCCESS or LAGraph/GraphBLAS error; partial setup is freed.
 * Each decomposition must contain a matrix.  Inputs remain alive for the query;
 * only handles are copied.  Query owns roots; Traverse owns
 * its working matrices.  Indices are zero-based.
 */
int LG_RpqPath_Init
(
    LG_RpqPath_Workspace **workspace,
    LAGraph_Graph *R,
    size_t nl,
    LAGraph_Graph *G,
    char *msg
)
{
    LG_CLEAR_MSG ;
    LG_RpqPath_Workspace *work = NULL ;

    *workspace = NULL ;

    LG_TRY (LAGraph_Calloc ((void **) &work, 1,
        sizeof (LG_RpqPath_Workspace), msg)) ;
    work->nl = nl ;
    LG_TRY (LAGraph_Calloc ((void **) &work->A, nl,
        sizeof (GrB_Matrix), msg)) ;
    LG_TRY (LAGraph_Calloc ((void **) &work->N, nl,
        sizeof (GrB_Matrix), msg)) ;

    // Prepare the graph decomposition and determine its vertex count.
    LG_TRY (LG_RpqPath_PrepareDecomposition (G, nl,
        work->A, &work->ng, msg)) ;

    // Prepare the NFA decomposition and determine its state count separately.
    LG_TRY (LG_RpqPath_PrepareDecomposition (R, nl,
        work->N, &work->nr, msg)) ;

    // H has variable-size values across queries, but one fixed value size
    // within a query.  Reserve all nr state slots in every value.  Guard the
    // allocation-size arithmetic before allocating the value type.
    LG_ASSERT_MSG (work->nr <=
        (SIZE_MAX - sizeof (LG_RpqPath_StateSet)) / sizeof (GrB_Index),
        GrB_OUT_OF_MEMORY, "state set size exceeds addressable memory") ;
    size_t state_set_size = sizeof (LG_RpqPath_StateSet) +
        (size_t) work->nr * sizeof (GrB_Index) ;
    // A flexible array alone would give sizeof(header) in a JIT kernel.
    // Give each query size a concrete array and a distinct C type name instead.
    char state_name [128], state_defn [512] ;
    snprintf (state_name, sizeof (state_name), "LG_RpqPath_StateSet_%zu",
        (size_t) work->nr) ;
    if (work->nr != 0)
        snprintf (state_defn, sizeof (state_defn),
            "#include <stddef.h>\n#include <stdint.h>\n"
            "typedef struct { size_t count; size_t capacity; uint64_t states[%zu]; } %s;\n",
            (size_t) work->nr, state_name) ;
    else
        snprintf (state_defn, sizeof (state_defn),
            "#include <stddef.h>\n"
            "typedef struct { size_t count; size_t capacity; } %s;\n", state_name) ;
    GRB_TRY (GxB_Type_new (&work->state_set_type, state_set_size,
        state_name, state_defn)) ;
    GRB_TRY (GxB_Type_new (&work->predecessor_set_type,
        sizeof (LG_RpqPath_PredecessorSet), "LG_RpqPath_PredecessorSet",
        LG_RPQ_PREDECESSOR_TYPE_DEFN)) ;

    *workspace = work ;
    return (GrB_SUCCESS) ;
}

//------------------------------------------------------------------------------
// GraphBLAS operator construction and cleanup
//------------------------------------------------------------------------------

// Traversal-local GraphBLAS handles only; this bundle owns no matrices.
typedef struct
{
    GrB_BinaryOp state_union ;
    GrB_Monoid state_union_monoid ;
    GxB_IndexBinaryOp collect_state ;
    GrB_BinaryOp state_multiply ;
    GrB_Semiring state_semiring ;
    GrB_Descriptor state_product ;
    GrB_Scalar state_capacity ;
    GrB_BinaryOp predecessor_union ;
    GrB_Monoid predecessor_union_monoid ;
    GxB_IndexBinaryOp collect_predecessors ;
    GrB_Type predecessor_context_type ;
    GrB_Descriptor predecessor_product ;
    GrB_UnaryOp frontier_true ;
}
LG_RpqPath_Operators ;

// One immutable binding per label, reused by every traversal iteration.
typedef struct
{
    GrB_Semiring semiring ;
    GrB_BinaryOp multiply ;
    GrB_Scalar context ;
}
LG_RpqPath_LabelOperators ;

/**
 * @brief Free a complete or partially initialized traversal operator bundle.
 * @param[in,out] ops Non-NULL bundle initially zero-initialized before creation.
 *     Owned handles are freed and cleared; repeat calls are safe.
 * @pre All operations using these handles have completed, and their per-label
 *     and stored-merge bindings have been freed.  Materialized P may survive.
 */
static void LG_RpqPath_FreeOperators (LG_RpqPath_Operators *ops)
{
    // Queued operations and temporary bindings no longer use these handles.
    GrB_free (&ops->frontier_true) ;
    GrB_free (&ops->predecessor_product) ;
    GrB_free (&ops->collect_predecessors) ;
    GrB_free (&ops->predecessor_union_monoid) ;
    GrB_free (&ops->predecessor_union) ;
    GrB_free (&ops->predecessor_context_type) ;
    GrB_free (&ops->state_semiring) ;
    GrB_free (&ops->state_product) ;
    GrB_free (&ops->state_multiply) ;
    GrB_free (&ops->collect_state) ;
    GrB_free (&ops->state_union_monoid) ;
    GrB_free (&ops->state_union) ;
    GrB_free (&ops->state_capacity) ;
}

/**
 * @brief Create the operators and semiring for the first matrix product.
 * @param[in,out] ops Non-NULL zero-initialized bundle; its state handles receive
 *     newly owned objects.  On failure FreeOperators releases partial setup.
 * @param[in] work Borrowed value types and NFA state count from Init.
 * @param[out] msg Optional buffer of at least LAGRAPH_MSG_LEN bytes.
 * @return GrB_SUCCESS or an allocation/GraphBLAS error.  The temporary monoid
 *     identity buffer is always released before returning.
 */
static int LG_RpqPath_CreateStateOperators
(
    LG_RpqPath_Operators *ops,
    const LG_RpqPath_Workspace *work,
    char *msg
)
{
    int info = GrB_SUCCESS ;
    LG_RpqPath_StateSet *empty_state_set = NULL ;
    info = GrB_BinaryOp_new (&ops->state_union, LG_RpqPath_UnionStates,
        work->state_set_type, work->state_set_type, work->state_set_type) ;
    if (info != GrB_SUCCESS) goto state_cleanup ;

    // The identity occupies the full UDT size, not just its C struct header.
    // GrB_Monoid_new_UDT copies those bytes; the source buffer is then released.
    size_t state_set_size = sizeof (LG_RpqPath_StateSet) +
        (size_t) work->nr * sizeof (GrB_Index) ;
    info = LAGraph_Calloc ((void **) &empty_state_set, 1, state_set_size, msg) ;
    if (info != GrB_SUCCESS) goto state_cleanup ;
    empty_state_set->capacity = (size_t) work->nr ;
    info = GrB_Monoid_new_UDT (&ops->state_union_monoid, ops->state_union,
        empty_state_set) ;
    if (info != GrB_SUCCESS) goto state_cleanup ;
    LAGraph_Free ((void **) &empty_state_set, NULL) ;

    info = GxB_IndexBinaryOp_new (&ops->collect_state, LG_RpqPath_CollectState,
        work->state_set_type, GrB_BOOL, GrB_BOOL, GrB_UINT64,
        "LG_RpqPath_CollectState", NULL) ;
    if (info != GrB_SUCCESS) goto state_cleanup ;
    info = GrB_Scalar_new (&ops->state_capacity, GrB_UINT64) ;
    if (info != GrB_SUCCESS) goto state_cleanup ;
    info = GrB_Scalar_setElement_UINT64 (ops->state_capacity, (uint64_t) work->nr) ;
    if (info != GrB_SUCCESS) goto state_cleanup ;
    info = GxB_BinaryOp_new_IndexOp (&ops->state_multiply, ops->collect_state,
        ops->state_capacity) ;
    if (info != GrB_SUCCESS) goto state_cleanup ;
    info = GrB_Semiring_new (&ops->state_semiring, ops->state_union_monoid,
        ops->state_multiply) ;
    if (info != GrB_SUCCESS) goto state_cleanup ;
    info = GrB_Descriptor_new (&ops->state_product) ;
    if (info != GrB_SUCCESS) goto state_cleanup ;
    info = GrB_Descriptor_set (ops->state_product, GrB_OUTP, GrB_REPLACE) ;
    if (info != GrB_SUCCESS) goto state_cleanup ;
    info = GrB_Descriptor_set (ops->state_product, GrB_INP0, GrB_TRAN) ;
    if (info != GrB_SUCCESS) goto state_cleanup ;
    info = GrB_Descriptor_set (ops->state_product,
        GxB_AxB_METHOD, GxB_DEFAULT) ;
    if (info != GrB_SUCCESS) goto state_cleanup ;

state_cleanup:
    LAGraph_Free ((void **) &empty_state_set, NULL) ;
    return (info) ;
}

/**
 * @brief Create predecessor-set addition and the indexed second-product operator.
 * @param[in,out] ops Non-NULL bundle with zero predecessor handles.  Partial
 *     setup remains registered here for FreeOperators if creation fails.
 * @param[in] work Borrowed value types from Init.
 * @param[in] pool Non-NULL initialized arena, borrowed through all uses of its
 *     empty-set identity and label-bound multipliers.
 * @return GrB_SUCCESS or a GraphBLAS error.  The multiplier is bound per label
 *     separately; this function creates its indexed operator and AUTO descriptor.
 */
static int LG_RpqPath_CreatePredecessorOperators
(
    LG_RpqPath_Operators *ops,
    const LG_RpqPath_Workspace *work,
    LG_RpqPath_BlockPool *pool
)
{
    int info = GrB_SUCCESS ;
    info = GrB_BinaryOp_new (&ops->predecessor_union, LG_RpqPath_UnionPredecessors,
        work->predecessor_set_type, work->predecessor_set_type,
        work->predecessor_set_type) ;
    if (info != GrB_SUCCESS) return (info) ;
    LG_RpqPath_PredecessorSet empty_predecessor_set =
        { .pool = pool, .head = NULL } ;
    info = GrB_Monoid_new_UDT (&ops->predecessor_union_monoid,
        ops->predecessor_union, &empty_predecessor_set) ;
    if (info != GrB_SUCCESS) return (info) ;
    info = GxB_Type_new (&ops->predecessor_context_type,
        sizeof (LG_RpqPath_PredecessorContext), "LG_RpqPath_PredecessorContext",
        LG_RPQ_PREDECESSOR_CONTEXT_DEFN) ;
    if (info != GrB_SUCCESS) return (info) ;
    info = GxB_IndexBinaryOp_new (&ops->collect_predecessors,
        LG_RpqPath_CollectPredecessors, work->predecessor_set_type,
        work->state_set_type, GrB_BOOL, ops->predecessor_context_type,
        "LG_RpqPath_CollectPredecessors", NULL) ;
    if (info != GrB_SUCCESS) return (info) ;
    info = GrB_Descriptor_new (&ops->predecessor_product) ;
    if (info != GrB_SUCCESS) return (info) ;
    info = GrB_Descriptor_set (ops->predecessor_product,
        GxB_AxB_METHOD, GxB_DEFAULT) ;
    if (info != GrB_SUCCESS) return (info) ;

    return (GrB_SUCCESS) ;
}

/**
 * @brief Bind the current pool/label and create the second-product semiring.
 * @param[out] semiring Non-NULL address of a NULL handle receiving the semiring.
 * @param[out] multiply Non-NULL address of a NULL handle receiving its operator.
 * @param[out] scalar Non-NULL address of a NULL handle receiving the bound scalar.
 * @param[in] ops Borrowed initialized predecessor operators and monoid.
 * @param[in] pool Non-NULL traversal arena, alive through all products.
 * @param[in] label Current decomposition label index to store in predecessors.
 * @return GrB_SUCCESS or a GraphBLAS error.  All created handles, including
 *     partial setup on failure, belong to the caller.  Reuse them across
 *     iterations and free them after all traversal products have completed.
 */
static int LG_RpqPath_CreatePredecessorSemiring
(
    GrB_Semiring *semiring,
    GrB_BinaryOp *multiply,
    GrB_Scalar *scalar,
    const LG_RpqPath_Operators *ops,
    LG_RpqPath_BlockPool *pool,
    size_t label
)
{
    LG_RpqPath_PredecessorContext context = { .pool = pool, .label = label } ;
    int info = GrB_Scalar_new (scalar, ops->predecessor_context_type) ;
    if (info != GrB_SUCCESS) return (info) ;
    info = GrB_Scalar_setElement_UDT (*scalar, &context) ;
    if (info != GrB_SUCCESS) return (info) ;
    info = GxB_BinaryOp_new_IndexOp (multiply, ops->collect_predecessors,
        *scalar) ;
    if (info != GrB_SUCCESS) return (info) ;
    return (GrB_Semiring_new (semiring, ops->predecessor_union_monoid,
        *multiply)) ;
}

//------------------------------------------------------------------------------
// Stage 1: matrix traversal
//------------------------------------------------------------------------------

/**
 * @brief Expand each reachable configuration once and retain every C matrix.
 * @param[out] list Initially empty owner receiving materialized candidate
 *     matrices, Seen and their final record blocks; empty again on failure.
 * @param[in] work Borrowed metadata/types, alive through reconstruction.
 * @param[in] roots Borrowed immutable Boolean QS x S relation.
 * @param[out] msg Optional error message buffer.
 * Seen is updated only after the next frontier has consumed its old structure.
 * C is retained even when the next frontier is empty: its transitions may close
 * cycles or reach previously discovered states and are essential to phase 2.
 */
int LG_RpqPath_Traverse
(
    LG_RpqPath_MatrixList *list, LG_RpqPath_Workspace *work,
    GrB_Matrix roots, char *msg
)
{
    LG_CLEAR_MSG ;
    int info = GrB_SUCCESS ;
    LG_RpqPath_Profile *profile = work->profile ;
    list->profile = profile ;
    GrB_Matrix frontier = NULL ;
    GrB_Index frontier_nvals = 0 ;
    LG_RpqPath_LabelOperators *label_ops = NULL ;
    LG_RpqPath_Operators ops = { 0 } ;
    // Bindings borrow this stable traversal-local pool. Stored values keep
    // their head pointers only; reconstruction never follows the pool pointer.
    LG_RpqPath_BlockPool pool =
    {
        .allocations = ATOMIC_VAR_INIT (NULL),
        .error = ATOMIC_VAR_INIT (GrB_SUCCESS), .profile = profile
    } ;
    info = LG_RpqPath_CreateStateOperators (&ops, work, msg) ;
    if (info != GrB_SUCCESS) goto traversal_cleanup ;
    info = LG_RpqPath_CreatePredecessorOperators (&ops, work, &pool) ;
    if (info != GrB_SUCCESS) goto traversal_cleanup ;
    info = GrB_UnaryOp_new (&ops.frontier_true, LG_RpqPath_SetTrue,
        GrB_BOOL, work->predecessor_set_type) ;
    if (info != GrB_SUCCESS) goto traversal_cleanup ;
    info = LAGraph_Calloc ((void **) &label_ops, work->nl,
        sizeof (*label_ops), msg) ;
    if (info != GrB_SUCCESS) goto traversal_cleanup ;
    for (size_t a = 0 ; a < work->nl ; a++)
    {
        if (work->A[a] == NULL || work->N[a] == NULL) continue ;
        info = LG_RpqPath_CreatePredecessorSemiring (
            &label_ops[a].semiring, &label_ops[a].multiply,
            &label_ops[a].context, &ops, &pool, a) ;
        if (info != GrB_SUCCESS) goto traversal_cleanup ;
    }
    LG_RPQ_CALL ("copy_roots", list->seen, GrB_Matrix_dup (&list->seen, roots), traversal_cleanup) ;
    LG_RPQ_CALL ("copy_roots", frontier, GrB_Matrix_dup (&frontier, roots), traversal_cleanup) ;
    LG_RPQ_CALL ("nvals", NULL, GrB_Matrix_nvals (&frontier_nvals, frontier), traversal_cleanup) ;

    while (frontier_nvals != 0)
    {
        double iteration_start = LG_RpqPath_ProfileClock (profile) ;
        double stats_before = profile == NULL ? 0 : profile->stats_ms ;
        if (profile != NULL) { profile->iteration++ ; profile->label = -1 ; }
        LG_RpqPath_ProfileEvent (profile, "begin") ;
        LG_RpqPath_ProfileMatrix (profile, "frontier", frontier, 0) ;
        LG_RpqPath_ProfileMatrix (profile, "Seen", list->seen, 0) ;
        GrB_Matrix H = NULL, C = NULL, next_frontier = NULL ;
        LG_RPQ_CALL ("new_H", H, GrB_Matrix_new (&H, work->state_set_type, work->nr, work->ng), iteration_cleanup) ;
        LG_RPQ_CALL ("new_C", C, GrB_Matrix_new (&C, work->predecessor_set_type, work->nr, work->ng), iteration_cleanup) ;
        LG_RPQ_CALL ("new_next_frontier", next_frontier, GrB_Matrix_new (&next_frontier, GrB_BOOL, work->nr, work->ng), iteration_cleanup) ;
        for (size_t a = 0 ; a < work->nl ; a++)
        {
            if (profile != NULL) profile->label = (int64_t) a ;
            if (work->A[a] == NULL || work->N[a] == NULL) continue ;
            LG_RPQ_CALL ("mxm1", H, GrB_mxm (H, NULL, NULL, ops.state_semiring,
                work->N[a], frontier, ops.state_product), iteration_cleanup) ;
            GrB_Index h_nvals = 0 ;
            LG_RPQ_CALL ("nvals", NULL, GrB_Matrix_nvals (&h_nvals, H), iteration_cleanup) ;
            LG_RpqPath_ProfileMatrix (profile, "H", H, 1) ;
            if (h_nvals == 0) continue ;
            LG_RPQ_CALL ("mxm2", C, GrB_mxm (C, NULL, ops.predecessor_union, label_ops[a].semiring,
                H, work->A[a], ops.predecessor_product), iteration_cleanup) ;
            LG_RpqPath_ProfileMatrix (profile, "C", C, 2) ;
            LG_RpqPath_ProfilePool (profile, &pool) ;
        }
        LG_RPQ_CALL ("materialize_C", C, GrB_Matrix_wait (C, GrB_MATERIALIZE), iteration_cleanup) ;
        info = atomic_load (&pool.error) ;
        if (info != GrB_SUCCESS) goto iteration_cleanup ;

        if (profile != NULL) profile->label = -1 ;
        LG_RpqPath_ProfileEvent (profile, "products_done") ;
        LG_RpqPath_ProfileMatrix (profile, "C", C, 2) ;
        LG_RpqPath_ProfilePool (profile, &pool) ;
        // pattern(C) minus Seen; only true values are produced. nvals resolves
        // the apply before Seen is changed, so the mask uses OLD discovery state.
        LG_RPQ_CALL ("front_apply", next_frontier, GrB_Matrix_apply (next_frontier, list->seen, NULL,
            ops.frontier_true, C, GrB_DESC_RSC), iteration_cleanup) ;
        LG_RPQ_CALL ("nvals", NULL, GrB_Matrix_nvals (&frontier_nvals, next_frontier), iteration_cleanup) ;
        LG_RPQ_CALL ("seen_update", list->seen, GrB_Matrix_eWiseAdd_BinaryOp (list->seen, NULL, NULL,
            GrB_LOR, list->seen, next_frontier, NULL), iteration_cleanup) ;
        // Never skip C when frontier_nvals is zero. Keep all transitions, not
        // only entries surviving the mask: visited destinations still need them.
        LG_RpqPath_ProfileMatrix (profile, "next_frontier", next_frontier, 0) ;
        LG_RpqPath_ProfileMatrix (profile, "Seen", list->seen, 0) ;
        double append_start = LG_RpqPath_ProfileClock (profile) ;
        info = LG_RpqPath_MatrixListAppend (list, &C, &pool, msg) ;
        info = LG_RpqPath_ProfileOperation (profile, "save_C", NULL, append_start, info) ;
        LG_RpqPath_ProfileCollection (list) ;
        if (info != GrB_SUCCESS) goto iteration_cleanup ;
        GrB_free (&frontier) ;
        frontier = next_frontier ; next_frontier = NULL ;

iteration_cleanup: ;
        double cleanup_start = LG_RpqPath_ProfileClock (profile) ;
        // Resolve failed operations before destroying blocks they may read.
        // Retained matrices own disjoint final blocks; the pool holds only the
        // current iteration's remaining allocations, including failed results.
        if (info != GrB_SUCCESS)
        {
            if (next_frontier != NULL) GrB_Matrix_wait (next_frontier, GrB_MATERIALIZE) ;
            if (C != NULL) GrB_Matrix_wait (C, GrB_MATERIALIZE) ;
        }
        GrB_free (&H) ; GrB_free (&C) ; GrB_free (&next_frontier) ;
        if (info == GrB_SUCCESS) info = atomic_load (&pool.error) ;
        LG_RpqPath_PoolReset (&pool) ;
        LG_RpqPath_ProfileEvent (profile, "iteration_end") ;
        LG_RpqPath_ProfileCounters (profile, true) ;
        if (profile != NULL)
        {
            LG_RpqPath_ProfileD (profile, "cleanup_ms", 1000 * (LAGraph_WallClockTime () - cleanup_start)) ;
            LG_RpqPath_ProfileD (profile, "iteration_ms", 1000 * (LAGraph_WallClockTime () - iteration_start)) ;
            LG_RpqPath_ProfileD (profile, "snapshots_ms", profile->stats_ms - stats_before) ;
            LG_RpqPath_ProfileU (profile, "frontier_out", frontier_nvals) ;
            LG_RpqPath_ProfileD (profile, "status", info) ;
            LG_RpqPath_ProfileFlush (profile) ;
        }
        if (info != GrB_SUCCESS) goto traversal_cleanup ;
    }
    info = GrB_Matrix_wait (list->seen, GrB_MATERIALIZE) ;

traversal_cleanup:
    GrB_free (&frontier) ;
    if (label_ops != NULL)
    {
        for (size_t a = 0 ; a < work->nl ; a++)
        {
            GrB_free (&label_ops[a].semiring) ;
            GrB_free (&label_ops[a].multiply) ;
            GrB_free (&label_ops[a].context) ;
        }
        LAGraph_Free ((void **) &label_ops, NULL) ;
    }
    LG_RpqPath_FreeOperators (&ops) ;
    LG_RpqPath_PoolDestroy (&pool) ;
    if (info != GrB_SUCCESS)
    {
        LG_RpqPath_MatrixListFree (list) ;
        if (msg != NULL && msg[0] == '\0')
            LG_ERROR_MSG ("RPQ matrix-list traversal failed: info: %d", info) ;
    }
    return (info) ;
}

//------------------------------------------------------------------------------
// Stage 2: path reconstruction and semantics
//------------------------------------------------------------------------------

// Result paths share immutable prefix nodes.  One hidden result header owns
// the node blocks and descriptor array; neither nodes nor prefixes are freed
// separately.  No node interning is performed between different memo cells.
typedef LAGraph_RpqPath LG_RpqPath_Path ;
typedef LAGraph_RpqPathNode LG_RpqPath_Node ;

// Private metadata supports exact per-cell memo lookup and result deduplication.
// Public prefix nodes are immutable; there is no interning across NFA cells.
typedef struct LG_RpqPath_CachedNode
{
    LG_RpqPath_Node node ;
    uint64_t hash ;
    struct LG_RpqPath_CachedNode *hash_next, *output_next ;
}
LG_RpqPath_CachedNode ;

typedef struct LG_RpqPath_PathBlock
{
    struct LG_RpqPath_PathBlock *next ;
    size_t count ;
    LG_RpqPath_CachedNode nodes [64] ;
}
LG_RpqPath_PathBlock ;

typedef struct
{
    LG_RpqPath_PathBlock *blocks ;
    size_t capacity ;
    LG_RpqPath_Path paths [] ;
}
LG_RpqPath_Result ;

typedef struct LG_RpqPath_MemoCell LG_RpqPath_MemoCell ;
typedef struct LG_RpqPath_MemoEdge
{
    LG_RpqPath_MemoCell *source, *destination ;
    size_t label, cursor ;
    // Reentrant cycles leave new source entries for this invocation's loop.
    bool active ;
    struct LG_RpqPath_MemoEdge *dependent_next, *allocation_next ;
}
LG_RpqPath_MemoEdge ;

struct LG_RpqPath_MemoCell
{
    GrB_Index state, vertex ;
    const LG_RpqPath_Node **paths ;
    LG_RpqPath_CachedNode **index ;
    size_t count, capacity, distance ;
    bool loaded, scheduled, distance_queued ;
    LG_RpqPath_MemoEdge *dependents ;
    LG_RpqPath_MemoCell *load_next, *distance_next ;
} ;

// A single scratch table is reused for each destination's synchronous load.
// A generation change clears it in O(1), so one large cell does not force a
// full-capacity memset for every later tiny cell. Equality checks the full
// (state, vertex, label) triple; the destination is implicit during one load.
typedef struct
{
    LG_RpqPath_Predecessor record ;
    size_t generation ;
}
LG_RpqPath_RecordEntry ;

typedef struct
{
    LG_RpqPath_RecordEntry *entries ;
    size_t count, capacity, generation ;
    LG_RpqPath_Profile *profile ;
}
LG_RpqPath_RecordSet ;

static uint64_t LG_RpqPath_RecordHash (const LG_RpqPath_Predecessor *record)
{
    uint64_t hash = LG_RpqPath_Hash (record->state +
        UINT64_C (0x9e3779b97f4a7c15)) ;
    hash = LG_RpqPath_Hash (hash ^ record->vertex) ;
    return (LG_RpqPath_Hash (hash ^ (uint64_t) record->label)) ;
}

static void LG_RpqPath_RecordClear (LG_RpqPath_RecordSet *set)
{
    if (set->profile != NULL) set->profile->record_clears++ ;
    set->count = 0 ;
    if (++set->generation == 0)
    {
        if (set->profile != NULL) set->profile->record_wrap_clears++ ;
        // Unsigned generation wrap is exceedingly rare, but old slots must
        // not become live again when generations repeat.
        if (set->capacity != 0)
            memset (set->entries, 0, set->capacity * sizeof (*set->entries)) ;
        set->generation = 1 ;
    }
}

static int LG_RpqPath_RecordInsert
(
    LG_RpqPath_RecordSet *set, const LG_RpqPath_Predecessor *record,
    bool *inserted, char *msg
)
{
    LG_RpqPath_Profile *p = set->profile ;
    if (p != NULL) p->record_attempts++ ;
    *inserted = false ;
    if (set->generation == 0) LG_RpqPath_RecordClear (set) ;
    uint64_t hash = LG_RpqPath_RecordHash (record) ;
    if (set->capacity != 0)
    {
        size_t slot = hash & (set->capacity - 1) ;
        while (set->entries[slot].generation == set->generation)
        {
            if (p != NULL) p->record_probes++ ;
            if (LG_RpqPath_ComparePredecessors (
                &set->entries[slot].record, record) == 0)
            { if (p != NULL) p->record_duplicates++ ; return (GrB_SUCCESS) ; }
            slot = (slot + 1) & (set->capacity - 1) ;
        }
    }
    if (set->count >= set->capacity / 2)
    {
        if (set->capacity > SIZE_MAX / 2 / sizeof (*set->entries))
            return (GrB_OUT_OF_MEMORY) ;
        size_t capacity = set->capacity == 0 ? 16 : 2 * set->capacity ;
        LG_RpqPath_RecordEntry *entries = NULL ;
        int info = LAGraph_Calloc ((void **) &entries, capacity,
            sizeof (*entries), msg) ;
        if (info != GrB_SUCCESS) return (info) ;
        for (size_t k = 0 ; k < set->capacity ; k++)
        {
            LG_RpqPath_RecordEntry entry = set->entries[k] ;
            if (entry.generation != set->generation) continue ;
            size_t slot = LG_RpqPath_RecordHash (&entry.record) & (capacity - 1) ;
            while (entries[slot].generation == set->generation)
                slot = (slot + 1) & (capacity - 1) ;
            entries[slot] = entry ;
        }
        LAGraph_Free ((void **) &set->entries, NULL) ;
        set->entries = entries ; set->capacity = capacity ;
        if (p != NULL)
        {
            p->record_rehashes++ ;
            if (capacity > p->record_capacity_peak) p->record_capacity_peak = capacity ;
        }
    }
    size_t slot = hash & (set->capacity - 1) ;
    while (set->entries[slot].generation == set->generation)
        slot = (slot + 1) & (set->capacity - 1) ;
    set->entries[slot] = (LG_RpqPath_RecordEntry)
        { .record = *record, .generation = set->generation } ;
    set->count++ ;
    if (p != NULL) p->record_unique++ ;
    *inserted = true ;
    return (GrB_SUCCESS) ;
}


typedef struct
{
    const LG_RpqPath_MatrixList *candidates ;
    GrB_Matrix roots ;
    LG_RpqPath_RecordSet record_set ;
    LG_RpqPath_Result *result ;
    LG_RpqPath_Path *paths ;
    size_t count ;
    LG_RpqPath_MemoCell **memo ;
    size_t memo_count, memo_capacity ;
    LG_RpqPath_MemoCell *load_head, *distance_head, *distance_tail ;
    LG_RpqPath_MemoEdge *edges ;
    LG_RpqPath_MemoCell *target ;    // accepting cell currently emitting results
    LG_RpqPath_CachedNode **output_index ;
    size_t output_capacity ;
    bool shortest ;
    LAGraph_RpqPathLimits limits ;
    LG_RpqPath_Profile *profile ;
}
LG_RpqPath_Reconstruction ;

// Cumulative progress, sampled at safe points in the single-threaded driver.
static void LG_RpqPath_ProfileReconstruction (LG_RpqPath_Reconstruction *work, bool force)
{
    LG_RpqPath_Profile *p = work->profile ;
    if (p == NULL || (!force && LAGraph_WallClockTime () < p->next_sample)) return ;
    double start = LAGraph_WallClockTime () ;
    p->next_sample = start + 0.1 ;
    LG_RpqPath_ProfileEvent (p, force ? "final" : "sample") ;
    p->iteration = ++p->samples ;
#define RU(n) LG_RpqPath_ProfileU (p, #n, p->n)
    RU(pairs) ; RU(propagate_calls) ; RU(active_returns) ; RU(max_depth) ;
    RU(reject_length) ; RU(reject_shortest) ; RU(reject_semantics) ; RU(accepted) ;
    RU(memo_attempts) ; RU(memo_duplicates) ; RU(prefixes) ; RU(prefix_max) ; RU(path_blocks) ;
    RU(publish_attempts) ; RU(publish_duplicates) ; RU(published) ;
    RU(published_length_sum) ; RU(published_length_max) ;
    RU(matrix_lookups) ; RU(record_attempts) ; RU(record_duplicates) ; RU(record_unique) ;
    RU(record_probes) ; RU(record_rehashes) ; RU(record_clears) ; RU(record_wrap_clears) ; RU(record_capacity_peak) ;
    RU(loaded_cells) ; RU(dependencies) ; RU(read_blocks) ; RU(read_records) ;
    RU(activate_steps) ; RU(visit_inserts) ; RU(visit_erases) ; RU(visited_count) ; RU(visited_capacity) ;
    RU(load_pending) ; RU(load_peak) ; RU(distance_pending) ; RU(distance_peak) ; RU(distance_relaxations) ; RU(targets) ;
#undef RU
    LG_RpqPath_ProfileU (p, "record_table_bytes", work->record_set.capacity * sizeof (*work->record_set.entries)) ;
    LG_RpqPath_ProfileD (p, "record_hash_ms", p->record_hash_ms) ;
    LG_RpqPath_ProfileD (p, "record_clear_ms", p->record_clear_ms) ;
    LG_RpqPath_ProfileD (p, "matrix_lookup_ms", p->matrix_lookup_ms) ;
    LG_RpqPath_ProfileU (p, "memo_cells", work->memo_count) ;
    LG_RpqPath_ProfileU (p, "answers_before_filter", p->published) ;
    LG_RpqPath_ProfileU (p, "answers", work->count) ;
    LG_RpqPath_ProfileU (p, "count_limit", p->count_limit) ;
    LG_RpqPath_ProfileD (p, "join_ms", p->join_ms) ;
    LG_RpqPath_ProfileD (p, "memo_ms", p->memo_ms) ;
    LG_RpqPath_ProfileD (p, "publish_ms", p->publish_ms) ;
    LG_RpqPath_ProfileD (p, "prepare_ms", p->prepare_ms) ;
    LG_RpqPath_ProfileD (p, "first_answer_ms", p->first_answer_ms) ;
    size_t memo_bytes = work->memo_capacity * sizeof (*work->memo) + work->memo_count * sizeof (LG_RpqPath_MemoCell) ;
    for (size_t k = 0 ; k < work->memo_capacity ; k++)
        if (work->memo[k] != NULL)
            memo_bytes += work->memo[k]->capacity * (sizeof (*work->memo[k]->paths) + sizeof (*work->memo[k]->index)) ;
    size_t result_bytes = work->result == NULL ? 0 : offsetof (LG_RpqPath_Result, paths) +
        work->result->capacity * sizeof (LG_RpqPath_Path) ;
    LG_RpqPath_ProfileU (p, "memo_bytes", memo_bytes) ;
    LG_RpqPath_ProfileU (p, "dependency_bytes", p->dependencies * sizeof (LG_RpqPath_MemoEdge)) ;
    LG_RpqPath_ProfileU (p, "node_bytes", p->path_blocks * sizeof (LG_RpqPath_PathBlock)) ;
    LG_RpqPath_ProfileU (p, "result_bytes", result_bytes) ;
    LG_RpqPath_ProfileU (p, "output_index_bytes", work->output_capacity * sizeof (*work->output_index)) ;
    LG_RpqPath_ProfileU (p, "visited_bytes", p->visited_bytes) ;
    LG_RpqPath_ProfileU (p, "profile_buffer_bytes", p->capacity) ;
    p->stats_ms += 1000 * (LAGraph_WallClockTime () - start) ;
    LG_RpqPath_ProfileFlush (p) ;
}

static LG_RpqPath_CachedNode *LG_RpqPath_NodeStorage (const LG_RpqPath_Node *node)
{
    // node is the first member of its pool-owned private allocation.
    return ((LG_RpqPath_CachedNode *) node) ;
}

static void LG_RpqPath_FreePaths (LG_RpqPath_Path **paths, size_t path_count)
{
    (void) path_count ;
    if (paths == NULL || *paths == NULL) return ;
    LG_RpqPath_Result *result = (LG_RpqPath_Result *)
        ((char *) *paths - offsetof (LG_RpqPath_Result, paths)) ;
    LG_RpqPath_PathBlock *block = result->blocks ;
    while (block != NULL)
    {
        LG_RpqPath_PathBlock *next = block->next ;
        LAGraph_Free ((void **) &block, NULL) ;
        block = next ;
    }
    LAGraph_Free ((void **) &result, NULL) ;
    *paths = NULL ;
}

static int LG_RpqPath_ReserveResults
(
    LG_RpqPath_Reconstruction *work,
    size_t needed,
    char *msg
)
{
    size_t old = work->result == NULL ? 0 : work->result->capacity ;
    if (needed <= old) return (GrB_SUCCESS) ;
    size_t capacity = old == 0 ? 16 : old ;
    const size_t max = (SIZE_MAX - offsetof (LG_RpqPath_Result, paths)) /
        sizeof (LG_RpqPath_Path) ;
    if (needed > max) return (GrB_OUT_OF_MEMORY) ;
    while (capacity < needed)
        capacity = capacity > max / 2 ? needed : 2 * capacity ;
    size_t bytes = offsetof (LG_RpqPath_Result, paths) +
        capacity * sizeof (LG_RpqPath_Path) ;
    size_t old_bytes = old == 0 ? 0 : offsetof (LG_RpqPath_Result, paths) +
        old * sizeof (LG_RpqPath_Path) ;
    int info = LAGraph_Realloc ((void **) &work->result, bytes, old_bytes, 1, msg) ;
    if (info != GrB_SUCCESS) return (info) ;
    if (old == 0) work->result->blocks = NULL ;
    work->result->capacity = capacity ;
    work->paths = work->result->paths ;
    return (GrB_SUCCESS) ;
}

static bool LG_RpqPath_EqualNodes
(
    const LG_RpqPath_Node *a,
    const LG_RpqPath_Node *b
)
{
    if (a == b) return (true) ;
    if (a == NULL || b == NULL || a->length != b->length) return (false) ;
    while (a != b)
    {
        if (a == NULL || b == NULL || a->vertex != b->vertex ||
            (a->prefix != NULL && a->label != b->label)) return (false) ;
        a = a->prefix ;
        b = b->prefix ;
    }
    return (true) ;
}

static size_t LG_RpqPath_MemoHash (GrB_Index state, GrB_Index vertex)
{
    return ((size_t) LG_RpqPath_Hash (LG_RpqPath_Hash (state +
        UINT64_C (0x9e3779b97f4a7c15)) ^ vertex)) ;
}

static LG_RpqPath_MemoCell *LG_RpqPath_MemoFind
(
    const LG_RpqPath_Reconstruction *work,
    GrB_Index state, GrB_Index vertex
)
{
    if (work->memo_capacity == 0) return (NULL) ;
    size_t slot = LG_RpqPath_MemoHash (state, vertex) & (work->memo_capacity - 1) ;
    while (work->memo[slot] != NULL)
    {
        LG_RpqPath_MemoCell *cell = work->memo[slot] ;
        if (cell->state == state && cell->vertex == vertex) return (cell) ;
        slot = (slot + 1) & (work->memo_capacity - 1) ;
    }
    return (NULL) ;
}

static int LG_RpqPath_MemoGet
(
    LG_RpqPath_Reconstruction *work,
    GrB_Index state, GrB_Index vertex,
    LG_RpqPath_MemoCell **cell,
    char *msg
)
{
    *cell = LG_RpqPath_MemoFind (work, state, vertex) ;
    if (*cell != NULL) return (GrB_SUCCESS) ;
    if (work->memo_count >= work->memo_capacity / 2)
    {
        if (work->memo_capacity > SIZE_MAX / 2 / sizeof (*work->memo))
            return (GrB_OUT_OF_MEMORY) ;
        size_t capacity = work->memo_capacity == 0 ? 16 : 2 * work->memo_capacity ;
        LG_RpqPath_MemoCell **table = NULL ;
        int info = LAGraph_Calloc ((void **) &table, capacity, sizeof (*table), msg) ;
        if (info != GrB_SUCCESS) return (info) ;
        for (size_t k = 0 ; k < work->memo_capacity ; k++)
        {
            LG_RpqPath_MemoCell *old = work->memo[k] ;
            if (old == NULL) continue ;
            size_t slot = LG_RpqPath_MemoHash (old->state, old->vertex) & (capacity - 1) ;
            while (table[slot] != NULL) slot = (slot + 1) & (capacity - 1) ;
            table[slot] = old ;
        }
        LAGraph_Free ((void **) &work->memo, NULL) ;
        work->memo = table ;
        work->memo_capacity = capacity ;
    }
    size_t slot = LG_RpqPath_MemoHash (state, vertex) & (work->memo_capacity - 1) ;
    while (work->memo[slot] != NULL)
    {
        if (work->memo[slot]->state == state && work->memo[slot]->vertex == vertex)
        {
            *cell = work->memo[slot] ;
            return (GrB_SUCCESS) ;
        }
        slot = (slot + 1) & (work->memo_capacity - 1) ;
    }
    int info = LAGraph_Calloc ((void **) cell, 1, sizeof (**cell), msg) ;
    if (info != GrB_SUCCESS) return (info) ;
    (*cell)->state = state ;
    (*cell)->vertex = vertex ;
    (*cell)->distance = SIZE_MAX ;
    work->memo[slot] = *cell ;
    work->memo_count++ ;
    return (GrB_SUCCESS) ;
}

static int LG_RpqPath_MemoExtend
(
    LG_RpqPath_Reconstruction *work,
    LG_RpqPath_MemoCell *cell,
    const LG_RpqPath_Node *prefix,
    size_t label,
    char *msg
)
{
    LG_RpqPath_Profile *profile = work->profile ;
    if (profile != NULL) profile->memo_attempts++ ;
    uint64_t hash = LG_RpqPath_Hash (cell->vertex + UINT64_C (0x9e3779b97f4a7c15)) ;
    if (prefix != NULL) hash = LG_RpqPath_Hash (hash ^
        LG_RpqPath_NodeStorage (prefix)->hash ^ LG_RpqPath_Hash (label)) ;
    if (cell->capacity != 0)
    {
        for (LG_RpqPath_CachedNode *saved = cell->index[hash & (cell->capacity - 1)] ;
             saved != NULL ; saved = saved->hash_next)
        {
            if (saved->hash == hash && (prefix == NULL || saved->node.label == label) &&
                LG_RpqPath_EqualNodes (saved->node.prefix, prefix))
            { if (profile != NULL) profile->memo_duplicates++ ; return (GrB_SUCCESS) ; }
        }
    }
    if (cell->count == cell->capacity)
    {
        if (cell->capacity > SIZE_MAX / 2 / sizeof (*cell->paths))
            return (GrB_OUT_OF_MEMORY) ;
        size_t capacity = cell->capacity == 0 ? 4 : 2 * cell->capacity ;
        int info = LAGraph_Realloc ((void **) &cell->paths, capacity,
            cell->capacity, sizeof (*cell->paths), msg) ;
        if (info != GrB_SUCCESS) return (info) ;
        LG_RpqPath_CachedNode **index = NULL ;
        info = LAGraph_Calloc ((void **) &index, capacity, sizeof (*index), msg) ;
        if (info != GrB_SUCCESS) return (info) ;
        for (size_t k = 0 ; k < cell->count ; k++)
        {
            LG_RpqPath_CachedNode *node = LG_RpqPath_NodeStorage (cell->paths[k]) ;
            size_t slot = node->hash & (capacity - 1) ;
            node->hash_next = index[slot] ;
            index[slot] = node ;
        }
        LAGraph_Free ((void **) &cell->index, NULL) ;
        cell->index = index ;
        cell->capacity = capacity ;
    }
    int info = LG_RpqPath_ReserveResults (work, work->count + 1, msg) ;
    if (info != GrB_SUCCESS) return (info) ;
    LG_RpqPath_PathBlock *block = work->result->blocks ;
    if (block == NULL || block->count == 64)
    {
        LG_RpqPath_PathBlock *next = NULL ;
        info = LAGraph_Malloc ((void **) &next, 1, sizeof (*next), msg) ;
        if (info != GrB_SUCCESS) return (info) ;
        next->next = block ;
        next->count = 0 ;
        work->result->blocks = block = next ;
        if (profile != NULL) profile->path_blocks++ ;
    }
    size_t slot = hash & (cell->capacity - 1) ;
    LG_RpqPath_CachedNode *stored = &block->nodes[block->count++] ;
    *stored = (LG_RpqPath_CachedNode) { .node =
        { .prefix = prefix, .vertex = cell->vertex,
          .label = prefix == NULL ? 0 : label,
          .length = prefix == NULL ? 0 : prefix->length + 1 },
        .hash = hash, .hash_next = cell->index[slot] } ;
    cell->index[slot] = stored ;
    cell->paths[cell->count++] = &stored->node ;
    if (profile != NULL)
    { profile->prefixes++ ; if (cell->count > profile->prefix_max) profile->prefix_max = cell->count ; }
    return (GrB_SUCCESS) ;
}

static int LG_RpqPath_Publish
(
    LG_RpqPath_Reconstruction *work,
    const LG_RpqPath_Node *path,
    char *msg
)
{
    LG_RpqPath_Profile *profile = work->profile ;
    if (profile != NULL) profile->publish_attempts++ ;
    LG_RpqPath_CachedNode *node = LG_RpqPath_NodeStorage (path) ;
    if (work->output_capacity != 0)
    {
        for (LG_RpqPath_CachedNode *saved =
            work->output_index[node->hash & (work->output_capacity - 1)] ;
            saved != NULL ; saved = saved->output_next)
            if (saved->hash == node->hash && LG_RpqPath_EqualNodes (&saved->node, path))
                { if (profile != NULL) profile->publish_duplicates++ ; return (GrB_SUCCESS) ; }
    }
    if (work->count >= work->output_capacity)
    {
        if (work->output_capacity > SIZE_MAX / 2 / sizeof (*work->output_index))
            return (GrB_OUT_OF_MEMORY) ;
        size_t capacity = work->output_capacity == 0 ? 16 : 2 * work->output_capacity ;
        LG_RpqPath_CachedNode **index = NULL ;
        int info = LAGraph_Calloc ((void **) &index, capacity, sizeof (*index), msg) ;
        if (info != GrB_SUCCESS) return (info) ;
        for (size_t k = 0 ; k < work->count ; k++)
        {
            LG_RpqPath_CachedNode *saved = LG_RpqPath_NodeStorage (work->paths[k].tail) ;
            size_t slot = saved->hash & (capacity - 1) ;
            saved->output_next = index[slot] ;
            index[slot] = saved ;
        }
        LAGraph_Free ((void **) &work->output_index, NULL) ;
        work->output_index = index ;
        work->output_capacity = capacity ;
    }
    int info = LG_RpqPath_ReserveResults (work, work->count + 1, msg) ;
    if (info != GrB_SUCCESS) return (info) ;
    size_t slot = node->hash & (work->output_capacity - 1) ;
    node->output_next = work->output_index[slot] ;
    work->output_index[slot] = node ;
    work->paths[work->count++] = (LG_RpqPath_Path) { .length = path->length, .tail = path } ;
    if (profile != NULL)
    {
        if (profile->published++ == 0) profile->first_answer_ms = 1000 * (LAGraph_WallClockTime () - profile->start) ;
        profile->published_length_sum += path->length ;
        if (path->length > profile->published_length_max) profile->published_length_max = path->length ;
        if (work->count >= work->limits.max_count) profile->count_limit = true ;
    }
    return (GrB_SUCCESS) ;
}

// Path-local membership table, shared by simple vertices and trail edges.
// Keys are (vertex,0,0) or (from,label,to), never NFA configurations.  Linear
// probing with backward-shift deletion retains no tombstones between branches.
typedef struct
{
    uint64_t key [3] ;
    bool used ;
}
LG_RpqPath_VisitedEntry ;

typedef struct
{
    LG_RpqPath_VisitedEntry *entries ;
    size_t count, capacity ;
}
LG_RpqPath_Visited ;

static size_t LG_RpqPath_VisitHash (const uint64_t key [3])
{
    uint64_t h = LG_RpqPath_Hash (key[0] + UINT64_C (0x9e3779b97f4a7c15)) ;
    h = LG_RpqPath_Hash (h ^ key[1]) ;
    return ((size_t) LG_RpqPath_Hash (h ^ key[2])) ;
}

static size_t LG_RpqPath_VisitSlot
(
    const LG_RpqPath_Visited *set,
    const uint64_t key [3]
)
{
    size_t slot = LG_RpqPath_VisitHash (key) & (set->capacity - 1) ;
    while (set->entries[slot].used &&
        memcmp (set->entries[slot].key, key, 3 * sizeof (uint64_t)) != 0)
        slot = (slot + 1) & (set->capacity - 1) ;
    return (slot) ;
}

/** Insert a path-local key, reporting an existing key without changing it.
 * Growth keeps the load at most one half; allocation failure preserves set.
 */
static int LG_RpqPath_VisitInsert
(
    LG_RpqPath_Visited *set,
    const uint64_t key [3],
    bool *inserted,
    char *msg
)
{
    *inserted = false ;
    if (set->capacity != 0 &&
        set->entries[LG_RpqPath_VisitSlot (set, key)].used)
        return (GrB_SUCCESS) ;
    if (set->count >= set->capacity / 2)
    {
        if (set->capacity > SIZE_MAX / 2 / sizeof (LG_RpqPath_VisitedEntry))
        {
            LG_ERROR_MSG ("path membership table exceeds addressable memory") ;
            return (GrB_OUT_OF_MEMORY) ;
        }
        LG_RpqPath_Visited grown = { .capacity =
            set->capacity == 0 ? 16 : 2 * set->capacity } ;
        int info = LAGraph_Calloc ((void **) &grown.entries, grown.capacity,
            sizeof (LG_RpqPath_VisitedEntry), msg) ;
        if (info != GrB_SUCCESS) return (info) ;
        for (size_t k = 0 ; k < set->capacity ; k++)
        {
            if (!set->entries[k].used) continue ;
            size_t slot = LG_RpqPath_VisitSlot (&grown, set->entries[k].key) ;
            grown.entries[slot] = set->entries[k] ;
        }
        grown.count = set->count ;
        LAGraph_Free ((void **) &set->entries, NULL) ;
        *set = grown ;
    }
    size_t slot = LG_RpqPath_VisitSlot (set, key) ;
    memcpy (set->entries[slot].key, key, 3 * sizeof (uint64_t)) ;
    set->entries[slot].used = true ;
    set->count++ ;
    *inserted = true ;
    return (GrB_SUCCESS) ;
}

// Remove a key when moving away from the active prefix.  Look up its slot
// again because previous prefix activations may have resized the table.
static void LG_RpqPath_VisitErase
(
    LG_RpqPath_Visited *set,
    const uint64_t key [3]
)
{
    size_t mask = set->capacity - 1 ;
    size_t hole = LG_RpqPath_VisitSlot (set, key) ;
    for (size_t slot = (hole + 1) & mask ; set->entries[slot].used ;
         slot = (slot + 1) & mask)
    {
        size_t home = LG_RpqPath_VisitHash (set->entries[slot].key) & mask ;
        if (((hole - home) & mask) < ((slot - home) & mask))
        {
            set->entries[hole] = set->entries[slot] ;
            hole = slot ;
        }
    }
    set->entries[hole].used = false ;
    set->count-- ;
}

// The active membership table follows immutable prefixes.  Moving between
// related prefixes removes/adds only their nonshared tails; a chain extension
// therefore does not rescan all its ancestors or copy a per-path hash table.
typedef struct
{
    LG_RpqPath_Visited visited ;
    const LG_RpqPath_Node *active ;
    bool edges ;
    LG_RpqPath_Profile *profile ;
}
LG_RpqPath_JoinContext ;

typedef int (*LG_RpqPath_JoinFn)
(
    const LG_RpqPath_Node *, const LG_RpqPath_MemoEdge *, void *, bool *, char *
) ;

static void LG_RpqPath_NodeKey
(
    const LG_RpqPath_Node *node, bool edges, uint64_t key [3]
)
{
    key[0] = edges ? node->prefix->vertex : node->vertex ;
    key[1] = edges ? node->label : 0 ;
    key[2] = edges ? node->vertex : 0 ;
}

static int LG_RpqPath_ActivatePrefix
(
    LG_RpqPath_JoinContext *context,
    const LG_RpqPath_Node *path,
    char *msg
)
{
    const LG_RpqPath_Node *old = context->active, *common = path ;
    uint64_t key [3] ;
    while (old != common)
    {
        if (common == NULL || (old != NULL && old->length >= common->length))
        {
            if (!context->edges || old->prefix != NULL)
            {
                LG_RpqPath_NodeKey (old, context->edges, key) ;
                LG_RpqPath_VisitErase (&context->visited, key) ;
                if (context->profile != NULL) context->profile->visit_erases++ ;
            }
            if (context->profile != NULL) context->profile->activate_steps++ ;
            old = old->prefix ;
        }
        else { if (context->profile != NULL) context->profile->activate_steps++ ; common = common->prefix ; }
    }
    for (const LG_RpqPath_Node *node = path ; node != common ; node = node->prefix)
    {
        if (context->profile != NULL) context->profile->activate_steps++ ;
        if (context->edges && node->prefix == NULL) continue ;
        LG_RpqPath_NodeKey (node, context->edges, key) ;
        bool inserted ;
        int info = LG_RpqPath_VisitInsert (&context->visited, key, &inserted, msg) ;
        if (info != GrB_SUCCESS) return (info) ;
        if (context->profile != NULL) context->profile->visit_inserts += inserted ;
    }
    if (context->profile != NULL)
    {
        context->profile->visited_count = context->visited.count ;
        context->profile->visited_capacity = context->visited.capacity ;
        context->profile->visited_bytes = context->visited.capacity * sizeof (LG_RpqPath_VisitedEntry) ;
    }
    context->active = path ;
    return (GrB_SUCCESS) ;
}

static int LG_RpqPath_JoinAll
(
    const LG_RpqPath_Node *prefix, const LG_RpqPath_MemoEdge *edge,
    void *context, bool *accept, char *msg
)
{
    (void) prefix ; (void) edge ; (void) context ; (void) msg ;
    *accept = true ;
    return (GrB_SUCCESS) ;
}

static int LG_RpqPath_JoinRestricted
(
    const LG_RpqPath_Node *prefix, const LG_RpqPath_MemoEdge *edge,
    void *state, bool *accept, char *msg
)
{
    LG_RpqPath_JoinContext *context = state ;
    int info = LG_RpqPath_ActivatePrefix (context, prefix, msg) ;
    if (info != GrB_SUCCESS) return (info) ;
    uint64_t key [3] = { edge->destination->vertex, 0, 0 } ;
    if (context->edges)
    {
        key[0] = prefix->vertex ;
        key[1] = edge->label ;
        key[2] = edge->destination->vertex ;
    }
    *accept = context->visited.count == 0 ||
        !context->visited.entries[LG_RpqPath_VisitSlot (&context->visited, key)].used ;
    return (GrB_SUCCESS) ;
}

static void LG_RpqPath_RelaxDistance
(
    LG_RpqPath_Reconstruction *work, LG_RpqPath_MemoCell *cell, size_t distance
)
{
    if (!work->shortest || distance >= cell->distance) return ;
    cell->distance = distance ;
    if (work->profile != NULL) work->profile->distance_relaxations++ ;
    if (cell->distance_queued) return ;
    if (work->profile != NULL)
    {
        work->profile->distance_pending++ ;
        if (work->profile->distance_pending > work->profile->distance_peak)
            work->profile->distance_peak = work->profile->distance_pending ;
    }
    cell->distance_queued = true ;
    cell->distance_next = NULL ;
    if (work->distance_tail != NULL) work->distance_tail->distance_next = cell ;
    else work->distance_head = cell ;
    work->distance_tail = cell ;
}

// Load each cell's incoming predecessor blocks once.  Cyclic dependencies
// are registered as subscriptions, not followed recursively for each path.
static int LG_RpqPath_PrepareCell
(
    LG_RpqPath_Reconstruction *work, LG_RpqPath_MemoCell *target, char *msg
)
{
    if (target->loaded) return (GrB_SUCCESS) ;
    if (work->profile != NULL) { work->profile->load_pending++ ; if (work->profile->load_peak == 0) work->profile->load_peak = 1 ; }
    target->scheduled = true ;
    target->load_next = work->load_head ;
    work->load_head = target ;
    while (work->load_head != NULL)
    {
        LG_RpqPath_MemoCell *cell = work->load_head ;
        work->load_head = cell->load_next ;
        cell->scheduled = false ;
        bool root = false ;
        int info = GrB_Matrix_extractElement_BOOL (&root, work->roots,
            cell->state, cell->vertex) ;
        if (info != GrB_SUCCESS && info != GrB_NO_VALUE) return (info) ;
        // Loading is iterative, not recursive. Mark now to avoid scheduling a
        // self-loop, but finish ALL matrices before another cell is processed.
        // Never clear the scratch table between matrices of this destination.
        cell->loaded = true ;
        if (work->profile != NULL) { work->profile->loaded_cells++ ; work->profile->load_pending-- ; }
        double clear_start = LG_RpqPath_ProfileClock (work->profile) ;
        LG_RpqPath_RecordClear (&work->record_set) ;
        if (work->profile != NULL) work->profile->record_clear_ms += 1000 * (LAGraph_WallClockTime () - clear_start) ;
        for (size_t m = 0 ; m < work->candidates->count ; m++)
        {
            LG_RpqPath_PredecessorSet predecessors = { 0 } ;
            double lookup_start = LG_RpqPath_ProfileClock (work->profile) ;
            info = GrB_Matrix_extractElement_UDT (&predecessors,
                work->candidates->matrices[m], cell->state, cell->vertex) ;
            if (work->profile != NULL)
            {
                work->profile->matrix_lookups++ ;
                work->profile->matrix_lookup_ms += 1000 * (LAGraph_WallClockTime () - lookup_start) ;
            }
            if (info == GrB_NO_VALUE) continue ;
            if (info != GrB_SUCCESS) return (info) ;
            const LG_RpqPath_Block *block = predecessors.head ;
            if (block == NULL) continue ;
            if (work->profile != NULL) { work->profile->read_blocks++ ; work->profile->read_records += block->count ; }
            for (size_t k = 0 ; k < block->count ; k++)
            {
                const LG_RpqPath_Predecessor *record = &block->records[k] ;
                bool inserted = false ;
                double hash_start = LG_RpqPath_ProfileClock (work->profile) ;
                info = LG_RpqPath_RecordInsert (&work->record_set, record,
                    &inserted, msg) ;
                if (work->profile != NULL) work->profile->record_hash_ms += 1000 * (LAGraph_WallClockTime () - hash_start) ;
                if (info != GrB_SUCCESS) return (info) ;
                if (!inserted) continue ;
                LG_RpqPath_MemoCell *source = NULL ;
                info = LG_RpqPath_MemoGet (work, record->state, record->vertex, &source, msg) ;
                if (info != GrB_SUCCESS) return (info) ;
                LG_RpqPath_MemoEdge *edge = NULL ;
                info = LAGraph_Calloc ((void **) &edge, 1, sizeof (*edge), msg) ;
                if (info != GrB_SUCCESS) return (info) ;
                *edge = (LG_RpqPath_MemoEdge) { .source = source, .destination = cell,
                    .label = record->label, .dependent_next = source->dependents,
                    .allocation_next = work->edges } ;
                work->edges = source->dependents = edge ;
                if (work->profile != NULL) work->profile->dependencies++ ;
                if (source->distance != SIZE_MAX)
                    LG_RpqPath_RelaxDistance (work, cell, source->distance + 1) ;
                if (!source->loaded && !source->scheduled)
                {
                    if (work->profile != NULL)
                    {
                        work->profile->load_pending++ ;
                        if (work->profile->load_pending > work->profile->load_peak) work->profile->load_peak = work->profile->load_pending ;
                    }
                    source->scheduled = true ;
                    source->load_next = work->load_head ;
                    work->load_head = source ;
                }
            }
        }
        if (work->profile != NULL && (work->profile->loaded_cells & 4095) == 0) LG_RpqPath_ProfileReconstruction (work, false) ;
        if (root)
        {
            LG_RpqPath_RelaxDistance (work, cell, 0) ;
            info = LG_RpqPath_MemoExtend (work, cell, NULL, 0, msg) ;
            if (info != GrB_SUCCESS) return (info) ;
        }
    }
    // Shortest uses context-independent minimum distances.  Dependencies are
    // settled before enumerating ties; positive edge lengths make them a DAG.
    while (work->distance_head != NULL)
    {
        LG_RpqPath_MemoCell *cell = work->distance_head ;
        work->distance_head = cell->distance_next ;
        if (work->distance_head == NULL) work->distance_tail = NULL ;
        cell->distance_queued = false ;
        if (work->profile != NULL) work->profile->distance_pending-- ;
        for (LG_RpqPath_MemoEdge *edge = cell->dependents ; edge != NULL ;
             edge = edge->dependent_next)
            LG_RpqPath_RelaxDistance (work, edge->destination, cell->distance + 1) ;
    }
    return (GrB_SUCCESS) ;
}

// Recursively consume each (dependency, source-prefix) pair exactly once.
// A new destination prefix is passed to its dependents immediately.  An edge
// already active on this call stack is not entered again: its outer loop will
// consume any source entries appended by the cycle before it returns.
static int LG_RpqPath_Propagate
(
    LG_RpqPath_Reconstruction *work, LG_RpqPath_MemoEdge *edge,
    LG_RpqPath_JoinFn join, void *context, char *msg
)
{
    LG_RpqPath_Profile *profile = work->profile ;
    if (profile != NULL) profile->propagate_calls++ ;
    if (edge->active)
    { if (profile != NULL) profile->active_returns++ ; return (GrB_SUCCESS) ; }
    if (profile != NULL) { profile->depth++ ; if (profile->depth > profile->max_depth) profile->max_depth = profile->depth ; }
    edge->active = true ;
    int info = GrB_SUCCESS ;
    while (edge->cursor < edge->source->count && work->count < work->limits.max_count)
    {
        // Cache vectors may move during recursion; immutable prefix nodes do not.
        const LG_RpqPath_Node *prefix = edge->source->paths[edge->cursor++] ;
        if (profile != NULL)
        {
            profile->pairs++ ;
            if ((profile->pairs & 4095) == 0) LG_RpqPath_ProfileReconstruction (work, false) ;
        }
        if (prefix->length >= work->limits.max_length)
        { if (profile != NULL) profile->reject_length++ ; continue ; }
        if (work->shortest && prefix->length + 1 != edge->destination->distance)
        { if (profile != NULL) profile->reject_shortest++ ; continue ; }
        bool accept = false ;
        double timer = LG_RpqPath_ProfileClock (profile) ;
        info = join (prefix, edge, context, &accept, msg) ;
        if (profile != NULL) profile->join_ms += 1000 * (LAGraph_WallClockTime () - timer) ;
        if (info != GrB_SUCCESS) break ;
        if (!accept) { if (profile != NULL) profile->reject_semantics++ ; continue ; }
        if (profile != NULL) profile->accepted++ ;
        size_t count = edge->destination->count ;
        timer = LG_RpqPath_ProfileClock (profile) ;
        info = LG_RpqPath_MemoExtend (work, edge->destination, prefix, edge->label, msg) ;
        if (profile != NULL) profile->memo_ms += 1000 * (LAGraph_WallClockTime () - timer) ;
        if (info != GrB_SUCCESS) break ;
        if (count == edge->destination->count) continue ;
        if (edge->destination == work->target)
        {
            timer = LG_RpqPath_ProfileClock (profile) ;
            info = LG_RpqPath_Publish (work, edge->destination->paths[count], msg) ;
            if (profile != NULL) profile->publish_ms += 1000 * (LAGraph_WallClockTime () - timer) ;
            if (info != GrB_SUCCESS) break ;
        }
        for (LG_RpqPath_MemoEdge *next = edge->destination->dependents ; next != NULL &&
             work->count < work->limits.max_count ; next = next->dependent_next)
        {
            info = LG_RpqPath_Propagate (work, next, join, context, msg) ;
            if (info != GrB_SUCCESS) break ;
        }
        if (info != GrB_SUCCESS) break ;
    }
    if (profile != NULL) profile->depth-- ;
    edge->active = false ;
    return (info) ;
}

// Collect only columns present in accepting rows, including zero-edge roots.
// Sparse Wikidata dimensions must not cause one empty lookup per graph vertex.
static int LG_RpqPath_TargetColumns
(
    GrB_Matrix matrix, const GrB_Index *QF, size_t nqf, GrB_Index ng,
    GrB_Index **columns, GrB_Index *count, char *msg
)
{
    *columns = NULL ; *count = 0 ;
    if (nqf == 0) return (GrB_SUCCESS) ;
    GrB_Type type = NULL ;
    GrB_Matrix selected = NULL ;
    int info = GxB_Matrix_type (&type, matrix) ;
    if (info != GrB_SUCCESS) goto target_cleanup ;
    info = GrB_Matrix_new (&selected, type, nqf, ng) ;
    if (info != GrB_SUCCESS) goto target_cleanup ;
    info = GrB_Matrix_extract (selected, NULL, NULL, matrix, QF, nqf, GrB_ALL, ng, NULL) ;
    if (info != GrB_SUCCESS) goto target_cleanup ;
    info = GrB_Matrix_nvals (count, selected) ;
    if (info != GrB_SUCCESS || *count == 0) goto target_cleanup ;
    info = LAGraph_Malloc ((void **) columns, *count, sizeof (GrB_Index), msg) ;
    if (info != GrB_SUCCESS) goto target_cleanup ;
    info = type == GrB_BOOL ?
        GrB_Matrix_extractTuples_BOOL (NULL, *columns, NULL, count, selected) :
        GrB_Matrix_extractTuples_UDT (NULL, *columns, NULL, count, selected) ;
target_cleanup:
    GrB_free (&selected) ;
    return (info) ;
}

static int LG_RpqPath_CompareTargets (const void *a, const void *b)
{
    GrB_Index x = *(const GrB_Index *) a, y = *(const GrB_Index *) b ;
    return ((x > y) - (x < y)) ;
}

static int LG_RpqPath_GenerateTargets
(
    LG_RpqPath_Reconstruction *work, const GrB_Index *QF, size_t nqf,
    GrB_Index ng, LG_RpqPath_JoinFn join, void *context, char *msg
)
{
    GrB_Index *vertices = NULL, *roots = NULL, count = 0, root_count = 0 ;
    int info = LG_RpqPath_TargetColumns (work->candidates->seen, QF, nqf, ng, &vertices, &count, msg) ;
    if (info != GrB_SUCCESS) goto generate_cleanup ;
    info = LG_RpqPath_TargetColumns (work->roots, QF, nqf, ng, &roots, &root_count, msg) ;
    if (info != GrB_SUCCESS) goto generate_cleanup ;
    if (root_count > SIZE_MAX / sizeof (GrB_Index) - count)
    { info = GrB_OUT_OF_MEMORY ; goto generate_cleanup ; }
    if (root_count != 0)
    {
        info = LAGraph_Realloc ((void **) &vertices, count + root_count, count,
            sizeof (GrB_Index), msg) ;
        if (info != GrB_SUCCESS) goto generate_cleanup ;
        memcpy (vertices + count, roots, root_count * sizeof (GrB_Index)) ;
        count += root_count ;
    }
    if (count > 1) qsort (vertices, count, sizeof (GrB_Index), LG_RpqPath_CompareTargets) ;
    for (GrB_Index i = 0 ; i < count && work->count < work->limits.max_count ; i++)
    {
        if (i != 0 && vertices[i] == vertices[i-1]) continue ;
        for (size_t k = 0 ; k < nqf && work->count < work->limits.max_count ; k++)
        {
            LG_RpqPath_MemoCell *target = NULL ;
            info = LG_RpqPath_MemoGet (work, QF[k], vertices[i], &target, msg) ;
            if (info != GrB_SUCCESS) goto generate_cleanup ;
            LG_RpqPath_MemoEdge *previous_edges = work->edges ;
            double prepare_start = LG_RpqPath_ProfileClock (work->profile) ;
            if (work->profile != NULL) work->profile->targets++ ;
            info = LG_RpqPath_PrepareCell (work, target, msg) ;
            if (work->profile != NULL) work->profile->prepare_ms += 1000 * (LAGraph_WallClockTime () - prepare_start) ;
            if (info != GrB_SUCCESS) goto generate_cleanup ;
            work->target = target ;
            for (size_t emitted = 0 ; emitted < target->count &&
                 work->count < work->limits.max_count ; emitted++)
            {
                info = LG_RpqPath_Publish (work, target->paths[emitted], msg) ;
                if (info != GrB_SUCCESS) goto generate_cleanup ;
            }
            // Newly registered dependencies replay existing source prefixes;
            // old dependencies were drained by the previous target.  Further
            // source additions reach them recursively, without a global scan.
            for (LG_RpqPath_MemoEdge *edge = work->edges ; edge != previous_edges &&
                 work->count < work->limits.max_count ; edge = edge->allocation_next)
            {
                info = LG_RpqPath_Propagate (work, edge, join, context, msg) ;
                if (info != GrB_SUCCESS) goto generate_cleanup ;
            }
        }
    }
generate_cleanup:
    LAGraph_Free ((void **) &vertices, NULL) ;
    LAGraph_Free ((void **) &roots, NULL) ;
    return (info) ;
}

static int LG_RpqPath_ReconstructAll
(
    LG_RpqPath_Reconstruction *work, const GrB_Index *QF, size_t nqf, GrB_Index ng, char *msg
)
{
    return (LG_RpqPath_GenerateTargets (work, QF, nqf, ng, LG_RpqPath_JoinAll, NULL, msg)) ;
}

static int LG_RpqPath_ReconstructSimple
(
    LG_RpqPath_Reconstruction *work, const GrB_Index *QF, size_t nqf, GrB_Index ng, char *msg
)
{
    LG_RpqPath_JoinContext context = { .profile = work->profile } ;
    int info = LG_RpqPath_GenerateTargets (work, QF, nqf, ng,
        LG_RpqPath_JoinRestricted, &context, msg) ;
    LAGraph_Free ((void **) &context.visited.entries, NULL) ;
    return (info) ;
}

static int LG_RpqPath_ReconstructTrails
(
    LG_RpqPath_Reconstruction *work, const GrB_Index *QF, size_t nqf, GrB_Index ng, char *msg
)
{
    LG_RpqPath_JoinContext context = { .edges = true, .profile = work->profile } ;
    int info = LG_RpqPath_GenerateTargets (work, QF, nqf, ng,
        LG_RpqPath_JoinRestricted, &context, msg) ;
    LAGraph_Free ((void **) &context.visited.entries, NULL) ;
    return (info) ;
}

typedef int (*LG_RpqPath_ReconstructFn)
(
    LG_RpqPath_Reconstruction *, const GrB_Index *, size_t, GrB_Index, char *
) ;

static int LG_RpqPath_ReconstructShortest
(
    LG_RpqPath_Reconstruction *reconstruction,
    const GrB_Index *QF, size_t nqf, GrB_Index ng, char *msg
)
{
    reconstruction->shortest = true ;
    int info = LG_RpqPath_GenerateTargets (reconstruction, QF, nqf, ng,
        LG_RpqPath_JoinAll, NULL, msg) ;
    if (info != GrB_SUCCESS) return (info) ;

    // Keep the original count-cap behavior: filter only after enumeration.
    // Results are grouped by endpoint, so minima and stable compaction take
    // two linear passes per group rather than scans over all saved paths.
    size_t kept = 0 ;
    for (size_t begin = 0 ; begin < reconstruction->count ; )
    {
        const LG_RpqPath_Path *first = &reconstruction->paths[begin] ;
        GrB_Index destination = first->tail->vertex ;
        size_t end = begin, best = SIZE_MAX ;
        while (end < reconstruction->count)
        {
            const LG_RpqPath_Path *path = &reconstruction->paths[end] ;
            if (path->tail->vertex != destination) break ;
            if (path->length < best) best = path->length ;
            end++ ;
        }
        for (size_t k = begin ; k < end ; k++)
        {
            LG_RpqPath_Path path = reconstruction->paths[k] ;
            if (path.length == best) reconstruction->paths[kept++] = path ;
        }
        begin = end ;
    }
    reconstruction->count = kept ;
    return (GrB_SUCCESS) ;
}

/** Own common reconstruction buffers; semantics drivers own their contexts.
 * Memo vectors are temporary; shared nodes belong to the returned array.
 * No result node refers to P, roots or the reconstruction stack.
 */
static int LG_RpqPath_Process
(
    LG_RpqPath_Path **paths,
    size_t *path_count,
    const LG_RpqPath_MatrixList *candidates,
    GrB_Matrix roots,
    const GrB_Index *QF,
    size_t nqf,
    GrB_Index ng,
    LG_RpqPath_ReconstructFn reconstruct,
    const LAGraph_RpqPathLimits *limits,
    char *msg
)
{
    LG_RpqPath_Profile *profile = candidates->profile ;
    *paths = NULL ;
    *path_count = 0 ;
    LG_RpqPath_Reconstruction reconstruction = { .candidates = candidates, .roots = roots, .profile = profile,
        .limits = limits == NULL ? LG_RpqPath_DefaultLimits : *limits } ;
    reconstruction.record_set.profile = profile ;
    int info = reconstruct (&reconstruction, QF, nqf, ng, msg) ;
    LG_RpqPath_ProfileReconstruction (&reconstruction, true) ;
    if (info == GrB_SUCCESS)
    {
        *paths = reconstruction.paths ;
        *path_count = reconstruction.count ;
        reconstruction.paths = NULL ;
    }
    for (size_t k = 0 ; k < reconstruction.memo_capacity ; k++)
    {
        LG_RpqPath_MemoCell *cell = reconstruction.memo[k] ;
        if (cell == NULL) continue ;
        LAGraph_Free ((void **) &cell->paths, NULL) ;
        LAGraph_Free ((void **) &cell->index, NULL) ;
        LAGraph_Free ((void **) &cell, NULL) ;
    }
    LAGraph_Free ((void **) &reconstruction.memo, NULL) ;
    while (reconstruction.edges != NULL)
    {
        LG_RpqPath_MemoEdge *edge = reconstruction.edges ;
        reconstruction.edges = edge->allocation_next ;
        LAGraph_Free ((void **) &edge, NULL) ;
    }
    LAGraph_Free ((void **) &reconstruction.output_index, NULL) ;
    LAGraph_Free ((void **) &reconstruction.record_set.entries, NULL) ;
    if (info == GrB_SUCCESS && reconstruction.count == 0)
    {
        // An empty result owns no public array, even if an intermediate
        // memo entry caused allocation of node storage.
        reconstruction.paths = *paths ;
        *paths = NULL ;
    }
    LG_RpqPath_FreePaths (&reconstruction.paths, reconstruction.count) ;
    return (info) ;
}

//------------------------------------------------------------------------------
// Query lifecycle and public API
//------------------------------------------------------------------------------

/**
 * @brief Own initialization, traversal and cleanup for any public query mode.
 * @param[out] paths Non-NULL address receiving an array owning shared nodes, or
 *     NULL on error/empty result.  Must not hold an unreleased array on entry.
 * @param[out] path_count Non-NULL address receiving the result count, or zero.
 * @param[in] R Borrowed NFA decomposition of nl possibly NULL label slots.
 * @param[in] nl Number of shared label slots; positive.
 * @param[in] QS Initial NFA state array; NULL allowed if nqs=0.
 * @param[in] nqs Number of entries in QS.
 * @param[in] QF Accepting NFA state array; NULL allowed if nqf=0.
 * @param[in] nqf Number of entries in QF.
 * @param[in] G Borrowed graph decomposition of nl possibly NULL label slots.
 * @param[in] S Source vertex array; NULL allowed if ns=0.
 * @param[in] ns Number of entries in S.
 * @param[in] limits Per-query bounds, or NULL for defaults.
 * @param[in] reconstruct Non-NULL semantics-specific reconstruction driver.
 * @param[out] msg Optional buffer of at least LAGRAPH_MSG_LEN bytes, cleared
 *     on entry.  May be NULL.
 * @return GrB_SUCCESS or an input, allocation or GraphBLAS error.  No query
 *     workspace is retained and no partial path result is returned on error.
 */
static int LG_RpqPath_Query
(
    LAGraph_RpqPath **paths,
    size_t *path_count,
    LAGraph_Graph *R,
    size_t nl,
    const GrB_Index *QS,
    size_t nqs,
    const GrB_Index *QF,
    size_t nqf,
    LAGraph_Graph *G,
    const GrB_Index *S,
    size_t ns,
    LG_RpqPath_ReconstructFn reconstruct,
    const LAGraph_RpqPathLimits *limits,
    char *msg
)
{
    LG_CLEAR_MSG ;
    *paths = NULL ;
    *path_count = 0 ;
    if (limits != NULL && limits->max_count == 0)
    {
        if (msg != NULL) snprintf (msg, LAGRAPH_MSG_LEN, "max_count must be positive") ;
        return (GrB_INVALID_VALUE) ;
    }
    LG_RpqPath_Profile profile_storage ;
    LG_RpqPath_Profile *profile = LG_RpqPath_ProfileOpen (&profile_storage) ;
    double stage_start = LG_RpqPath_ProfileClock (profile) ;
    LG_RpqPath_ProfileText (profile, "baseline", "matrix-list-seen") ;
    LG_RpqPath_ProfileText (profile, "semantics", reconstruct == LG_RpqPath_ReconstructSimple ? "simple" :
        reconstruct == LG_RpqPath_ReconstructTrails ? "trails" : reconstruct == LG_RpqPath_ReconstructShortest ? "shortest" : "all") ;
    LG_RpqPath_ProfileU (profile, "labels", nl) ;
    LG_RpqPath_ProfileU (profile, "nqs", nqs) ; LG_RpqPath_ProfileU (profile, "nqf", nqf) ;
    LG_RpqPath_ProfileU (profile, "ns", ns) ;
    LG_RpqPath_ProfileU (profile, "max_length", limits == NULL ? LG_RpqPath_DefaultLimits.max_length : limits->max_length) ;
    LG_RpqPath_ProfileU (profile, "max_count", limits == NULL ? LG_RpqPath_DefaultLimits.max_count : limits->max_count) ;
    int32_t threads = 0, jit = 0 ;
    if (profile != NULL)
    {
        GxB_Global_Option_get_INT32 (GxB_NTHREADS, &threads) ;
        GxB_Global_Option_get_INT32 (GxB_JIT_C_CONTROL, &jit) ;
        LG_RpqPath_ProfileU (profile, "threads", threads) ; LG_RpqPath_ProfileU (profile, "jit", jit) ;
    }
    LG_RpqPath_Workspace *work = NULL ;
    LG_RpqPath_MatrixList candidates = { 0 } ;
    GrB_Matrix roots = NULL ;
    int info = LG_RpqPath_Init (&work, R, nl, G, msg) ;
    if (info != GrB_SUCCESS) goto query_cleanup ;
    LG_RpqPath_ProfileU (profile, "vertices", work->ng) ;
    LG_RpqPath_ProfileU (profile, "states", work->nr) ;
    for (size_t a = 0 ; profile != NULL && a < nl ; a++)
    {
        profile->label = (int64_t) a ;
        LG_RpqPath_ProfileMatrix (profile, "N", work->N[a], 0) ;
        LG_RpqPath_ProfileMatrix (profile, "A", work->A[a], 0) ;
    }
    if (profile != NULL) profile->label = -1 ;
    LG_RPQ_CALL ("new_roots", roots,
        GrB_Matrix_new (&roots, GrB_BOOL, work->nr, work->ng), query_cleanup) ;
    if (nqs > 0 && ns > 0)
    {
        LG_RPQ_CALL ("assign_roots", roots, GrB_Matrix_assign_BOOL (roots, NULL, NULL, true,
            QS, nqs, S, ns, NULL), query_cleanup) ;
        LG_RpqPath_ProfileMatrix (profile, "roots", roots, 0) ;
    }

    if (profile != NULL)
    {
        LG_RpqPath_ProfileEvent (profile, "setup_end") ;
        LG_RpqPath_ProfileD (profile, "total_ms", 1000 * (LAGraph_WallClockTime () - stage_start)) ;
        profile->phase = "traverse" ; stage_start = LAGraph_WallClockTime () ;
    }
    // Stage 1: finish the matrix algorithm, regardless of path semantics.
    work->profile = profile ;
    info = LG_RpqPath_Traverse (&candidates, work, roots, msg) ;
    if (info != GrB_SUCCESS) goto query_cleanup ;

    if (profile != NULL)
    {
        LG_RpqPath_ProfileEvent (profile, "end") ;
        LG_RpqPath_ProfileD (profile, "total_ms", 1000 * (LAGraph_WallClockTime () - stage_start)) ;
        LG_RpqPath_ProfileU (profile, "iterations", profile->iteration) ;
        LG_RpqPath_ProfileFlush (profile) ;
        profile->phase = "reconstruct" ; profile->iteration = 0 ; stage_start = LAGraph_WallClockTime () ;
    }
    // Stage 2: reconstruction reads all saved C matrices and roots. Their
    // storage remains live until reconstruction and result filtering finish.
    info = LG_RpqPath_Process (paths, path_count, &candidates, roots, QF, nqf,
        work->ng, reconstruct, limits, msg) ;

query_cleanup:
    if (profile != NULL)
    {
        LG_RpqPath_ProfileEvent (profile, "end") ;
        LG_RpqPath_ProfileD (profile, "total_ms", 1000 * (LAGraph_WallClockTime () - stage_start)) ;
        profile->phase = "query" ; profile->iteration = 0 ;
    }
    stage_start = LG_RpqPath_ProfileClock (profile) ;
    LG_RpqPath_MatrixListFree (&candidates) ;
    GrB_free (&roots) ;
    LG_RpqPath_Free (&work) ;
    if (profile != NULL)
    {
        LG_RpqPath_ProfileEvent (profile, "end") ;
        LG_RpqPath_ProfileD (profile, "cleanup_ms", 1000 * (LAGraph_WallClockTime () - stage_start)) ;
        LG_RpqPath_ProfileD (profile, "total_ms", 1000 * (LAGraph_WallClockTime () - profile->start)) ;
        LG_RpqPath_ProfileD (profile, "snapshot_ms", profile->stats_ms) ;
        LG_RpqPath_ProfileD (profile, "io_ms", profile->io_ms) ;
        LG_RpqPath_ProfileD (profile, "status", info) ;
        LG_RpqPath_ProfileU (profile, "paths", *path_count) ;
        int profile_info = LG_RpqPath_ProfileClose (profile) ;
        if (info == GrB_SUCCESS && profile_info != GrB_SUCCESS)
        {
            LG_RpqPath_FreePaths (paths, *path_count) ; *path_count = 0 ;
            info = profile_info ;
        }
    }
    if (info != GrB_SUCCESS && (msg == NULL || msg[0] == '\0'))
    {
        LG_ERROR_MSG ("RPQ query failed: info: %d", info) ;
    }
    return (info) ;
}

// See LAGraphX.h for the public contract and argument documentation.
int LAGraph_2RpqPath_AllPaths
(
    LAGraph_RpqPath **paths,
    size_t *path_count,
    LAGraph_Graph *R,
    size_t nl,
    const GrB_Index *QS,
    size_t nqs,
    const GrB_Index *QF,
    size_t nqf,
    LAGraph_Graph *G,
    const GrB_Index *S,
    size_t ns,
    const LAGraph_RpqPathLimits *limits,
    char *msg
)
{
    return (LG_RpqPath_Query (paths, path_count, R, nl,
        QS, nqs, QF, nqf, G, S, ns, LG_RpqPath_ReconstructAll, limits, msg)) ;
}

// See LAGraphX.h for the public contract and argument documentation.
int LAGraph_2RpqPath_AllSimple
(
    LAGraph_RpqPath **paths,
    size_t *path_count,
    LAGraph_Graph *R,
    size_t nl,
    const GrB_Index *QS,
    size_t nqs,
    const GrB_Index *QF,
    size_t nqf,
    LAGraph_Graph *G,
    const GrB_Index *S,
    size_t ns,
    const LAGraph_RpqPathLimits *limits,
    char *msg
)
{
    return (LG_RpqPath_Query (paths, path_count, R, nl,
        QS, nqs, QF, nqf, G, S, ns, LG_RpqPath_ReconstructSimple, limits, msg)) ;
}

// See LAGraphX.h for the public contract and argument documentation.
int LAGraph_2RpqPath_AllTrails
(
    LAGraph_RpqPath **paths,
    size_t *path_count,
    LAGraph_Graph *R,
    size_t nl,
    const GrB_Index *QS,
    size_t nqs,
    const GrB_Index *QF,
    size_t nqf,
    LAGraph_Graph *G,
    const GrB_Index *S,
    size_t ns,
    const LAGraph_RpqPathLimits *limits,
    char *msg
)
{
    return (LG_RpqPath_Query (paths, path_count, R, nl,
        QS, nqs, QF, nqf, G, S, ns, LG_RpqPath_ReconstructTrails, limits, msg)) ;
}

// See LAGraphX.h for the public contract and argument documentation.
int LAGraph_2RpqPath_AllShortestPaths
(
    LAGraph_RpqPath **paths,
    size_t *path_count,
    LAGraph_Graph *R,
    size_t nl,
    const GrB_Index *QS,
    size_t nqs,
    const GrB_Index *QF,
    size_t nqf,
    LAGraph_Graph *G,
    const GrB_Index *S,
    size_t ns,
    const LAGraph_RpqPathLimits *limits,
    char *msg
)
{
    return (LG_RpqPath_Query (paths, path_count, R, nl,
        QS, nqs, QF, nqf, G, S, ns, LG_RpqPath_ReconstructShortest, limits, msg)) ;
}


// See LAGraphX.h for ownership and argument documentation.
int LAGraph_2RpqPath_FreePaths
(
    LAGraph_RpqPath **paths,
    size_t path_count,
    char *msg
)
{
    LG_CLEAR_MSG ;
    LG_RpqPath_FreePaths (paths, path_count) ;
    return (GrB_SUCCESS) ;
}
