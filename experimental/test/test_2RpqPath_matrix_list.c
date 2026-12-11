// SPDX-License-Identifier: BSD-2-Clause
// Exercise the collection/Seen invariants and early dependency deduplication.
#include "../algorithm/LAGraph_2RpqPath.c"
#include <LAGraph_test.h>

static char msg [LAGRAPH_MSG_LEN] ;

static void test_last_cycle_matrix (void)
{
    OK (LAGraph_Init (msg)) ;
    GrB_Matrix N = NULL, A = NULL, roots = NULL ;
    LAGraph_Graph R = NULL, G = NULL ;
    OK (GrB_Matrix_new (&N, GrB_BOOL, 1, 1)) ;
    OK (GrB_Matrix_setElement_BOOL (N, true, 0, 0)) ;
    OK (GrB_Matrix_new (&A, GrB_BOOL, 3, 3)) ;
    // The final expansion closes 1 -> 2 -> 1 without discovering a vertex.
    OK (GrB_Matrix_setElement_BOOL (A, true, 0, 1)) ;
    OK (GrB_Matrix_setElement_BOOL (A, true, 1, 2)) ;
    OK (GrB_Matrix_setElement_BOOL (A, true, 2, 1)) ;
    OK (LAGraph_New (&R, &N, LAGraph_ADJACENCY_DIRECTED, msg)) ;
    OK (LAGraph_New (&G, &A, LAGraph_ADJACENCY_DIRECTED, msg)) ;
    LG_RpqPath_Workspace *work = NULL ;
    OK (LG_RpqPath_Init (&work, &R, 1, &G, msg)) ;
    OK (GrB_Matrix_new (&roots, GrB_BOOL, 1, 3)) ;
    OK (GrB_Matrix_setElement_BOOL (roots, true, 0, 0)) ;
    LG_RpqPath_MatrixList list = { 0 } ;
    OK (LG_RpqPath_Traverse (&list, work, roots, msg)) ;
    TEST_CHECK (list.count == 3) ;
    GrB_Index reachable = 0 ;
    OK (GrB_Matrix_nvals (&reachable, list.seen)) ;
    TEST_CHECK (reachable == 3) ;
    LG_RpqPath_PredecessorSet first = { 0 }, last = { 0 } ;
    OK (GrB_Matrix_extractElement_UDT (&first, list.matrices[0], 0, 1)) ;
    OK (GrB_Matrix_extractElement_UDT (&last, list.matrices[2], 0, 1)) ;
    TEST_CHECK (first.head->count == 1 && first.head->records[0].vertex == 0) ;
    TEST_CHECK (last.head->count == 1 && last.head->records[0].vertex == 2) ;

    const LG_RpqPath_ReconstructFn modes[] = { LG_RpqPath_ReconstructAll,
        LG_RpqPath_ReconstructSimple, LG_RpqPath_ReconstructTrails,
        LG_RpqPath_ReconstructShortest } ;
    const size_t expected[] = { 6, 3, 4, 3 } ;
    GrB_Index accepting = 0 ;
    const LAGraph_RpqPathLimits limits = { .max_length = 5, .max_count = 100 } ;
    for (size_t mode = 0 ; mode < 4 ; mode++)
    {
        LAGraph_RpqPath *paths = NULL ; size_t count = 0 ;
        OK (LG_RpqPath_Process (&paths, &count, &list, roots, &accepting,
            1, 3, modes[mode], &limits, msg)) ;
        TEST_CHECK (count == expected[mode]) ;
        if (mode == 0)
        {
            bool cycle_twice = false ;
            for (size_t k = 0 ; k < count ; k++)
                cycle_twice |= paths[k].length == 5 && paths[k].tail->vertex == 1 ;
            TEST_CHECK (cycle_twice) ;
        }
        LG_RpqPath_FreePaths (&paths, count) ;
    }
    LG_RpqPath_MatrixListFree (&list) ;
    GrB_free (&roots) ; LG_RpqPath_Free (&work) ;
    OK (LAGraph_Delete (&R, msg)) ; OK (LAGraph_Delete (&G, msg)) ;
    OK (LAGraph_Finalize (msg)) ;
}

static void test_record_table (void)
{
    OK (LAGraph_Init (msg)) ;
    LG_RpqPath_RecordSet set = { 0 } ;
    LG_RpqPath_RecordClear (&set) ;
    // These records deliberately collide in the initial table. Full triple
    // equality, not just matching hash buckets, must decide duplicates.
    size_t collisions = 0 ;
    for (GrB_Index state = 0 ; collisions < 7 ; state++)
    {
        LG_RpqPath_Predecessor r = { .state = state, .vertex = 2, .label = 1 } ;
        if ((LG_RpqPath_RecordHash (&r) & 15) != 0) continue ;
        bool inserted = false ;
        OK (LG_RpqPath_RecordInsert (&set, &r, &inserted, msg)) ;
        TEST_CHECK (inserted) ;
        OK (LG_RpqPath_RecordInsert (&set, &r, &inserted, msg)) ;
        TEST_CHECK (!inserted) ;
        collisions++ ;
    }
    TEST_CHECK (set.count == 7) ;
    LG_RpqPath_RecordClear (&set) ;
    for (size_t k = 0 ; k < 200 ; k++)
    {
        LG_RpqPath_Predecessor r = { .state = k, .vertex = k % 5, .label = k % 3 } ;
        bool inserted = false ;
        OK (LG_RpqPath_RecordInsert (&set, &r, &inserted, msg)) ;
        TEST_CHECK (inserted) ;
    }
    TEST_CHECK (set.count == 200) ;
    for (size_t k = 0 ; k < 200 ; k++)
    {
        LG_RpqPath_Predecessor r = { .state = k, .vertex = k % 5, .label = k % 3 } ;
        bool inserted = true ;
        OK (LG_RpqPath_RecordInsert (&set, &r, &inserted, msg)) ;
        TEST_CHECK (!inserted) ;
    }
    LG_RpqPath_RecordEntry *buffer = set.entries ;
    size_t capacity = set.capacity ;
    LG_RpqPath_RecordClear (&set) ;
    LG_RpqPath_Predecessor r = { .state = 0, .vertex = 0, .label = 0 } ;
    bool inserted = false ;
    OK (LG_RpqPath_RecordInsert (&set, &r, &inserted, msg)) ;
    TEST_CHECK (inserted && set.count == 1) ;
    TEST_CHECK (set.entries == buffer && set.capacity == capacity) ;
    set.generation = SIZE_MAX ;
    LG_RpqPath_RecordClear (&set) ;
    OK (LG_RpqPath_RecordInsert (&set, &r, &inserted, msg)) ;
    TEST_CHECK (inserted && set.generation == 1 && set.count == 1) ;
    LAGraph_Free ((void **) &set.entries, NULL) ;
    OK (LAGraph_Finalize (msg)) ;
}

static int inspect_dependencies
(
    LG_RpqPath_Reconstruction *work, const GrB_Index *QF,
    size_t nqf, GrB_Index ng, char *error
)
{
    (void) QF ; (void) nqf ; (void) ng ;
    LG_RpqPath_MemoCell *target = NULL ;
    int info = LG_RpqPath_MemoGet (work, 2, 2, &target, error) ;
    if (info != GrB_SUCCESS) return (info) ;
    info = LG_RpqPath_PrepareCell (work, target, error) ;
    if (info != GrB_SUCCESS) return (info) ;
    size_t count = 0 ;
    for (LG_RpqPath_MemoEdge *e = work->edges ; e != NULL ; e = e->allocation_next)
        count++ ;
    // Identical triples across matrices produce one edge. Distinct states
    // and labels survive even when they share the graph vertex or source.
    TEST_CHECK (count == 3) ;
    LG_RpqPath_MemoEdge *head = work->edges ;
    info = LG_RpqPath_PrepareCell (work, target, error) ;
    if (info != GrB_SUCCESS) return (info) ;
    TEST_CHECK (work->edges == head) ;
    info = LG_RpqPath_MemoGet (work, 2, 1, &target, error) ;
    if (info != GrB_SUCCESS) return (info) ;
    info = LG_RpqPath_PrepareCell (work, target, error) ;
    if (info != GrB_SUCCESS) return (info) ;
    count = 0 ;
    for (LG_RpqPath_MemoEdge *e = work->edges ; e != NULL ; e = e->allocation_next)
        count++ ;
    // Reusing the table must not discard the same triple in another destination.
    TEST_CHECK (count == 4) ;
    return (GrB_SUCCESS) ;
}

static void test_duplicate_dependencies (void)
{
    OK (LAGraph_Init (msg)) ;
    GrB_Type type = NULL ; GrB_Matrix roots = NULL ;
    OK (GxB_Type_new (&type, sizeof (LG_RpqPath_PredecessorSet),
        "LG_RpqPath_PredecessorSet", LG_RPQ_PREDECESSOR_TYPE_DEFN)) ;
    OK (GrB_Matrix_new (&roots, GrB_BOOL, 3, 3)) ;
    FILE *stream = tmpfile () ; TEST_ASSERT (stream != NULL) ;
    OK (LAGraph_2RpqPath_SetProfile (stream, "duplicate-fixture", 1, false, msg)) ;
    LG_RpqPath_Profile storage ;
    LG_RpqPath_Profile *profile = LG_RpqPath_ProfileOpen (&storage) ;
    TEST_ASSERT (profile != NULL) ;
    LG_RpqPath_MatrixList list = { .profile = profile } ;
    LG_RpqPath_BlockPool pool = { 0 } ;
    OK (GrB_Matrix_new (&list.seen, GrB_BOOL, 3, 3)) ;
    for (size_t m = 0 ; m < 4 ; m++)
    {
        GrB_Matrix C = NULL ;
        OK (GrB_Matrix_new (&C, type, 3, 3)) ;
        LG_RpqPath_Block *block = NULL ;
        OK (LG_RpqPath_BlockAllocate (&pool, 1, &block, msg)) ;
        block->count = 1 ;
        block->records[0] = (LG_RpqPath_Predecessor)
            { .state = m == 3 ? 1 : 0, .vertex = 0, .label = m == 2 ? 1 : 0 } ;
        LG_RpqPath_PredecessorSet value = { .pool = &pool, .head = block } ;
        OK (GrB_Matrix_setElement_UDT (C, &value, 2, 2)) ;
        if (m < 2) OK (GrB_Matrix_setElement_UDT (C, &value, 2, 1)) ;
        // Also create unreachable reduction garbage; append must sweep it.
        LG_RpqPath_Block *garbage = NULL ;
        OK (LG_RpqPath_BlockAllocate (&pool, 3, &garbage, msg)) ;
        OK (GrB_Matrix_wait (C, GrB_MATERIALIZE)) ;
        OK (LG_RpqPath_MatrixListAppend (&list, &C, &pool, msg)) ;
        TEST_CHECK (C == NULL && atomic_load (&pool.allocations) == NULL) ;
    }
    size_t retained = 0 ;
    for (LG_RpqPath_Block *b = list.allocations ; b != NULL ; b = b->allocation_next)
        retained++ ;
    TEST_CHECK (retained == 4) ;
    LAGraph_RpqPath *paths = NULL ; size_t count = 0 ;
    OK (LG_RpqPath_Process (&paths, &count, &list, roots, NULL, 0, 3,
        inspect_dependencies, NULL, msg)) ;
    TEST_CHECK (paths == NULL && count == 0) ;
    TEST_CHECK (profile->record_duplicates == 2 && profile->record_unique == 4) ;
    TEST_CHECK (profile->dependencies == 4 && profile->record_rehashes > 0) ;
    OK (LG_RpqPath_ProfileClose (profile)) ;
    OK (LAGraph_2RpqPath_SetProfile (NULL, NULL, 0, false, msg)) ;
    TEST_CHECK (fclose (stream) == 0) ;
    LG_RpqPath_MatrixListFree (&list) ;
    LG_RpqPath_PoolDestroy (&pool) ;
    GrB_free (&roots) ; GrB_free (&type) ;
    OK (LAGraph_Finalize (msg)) ;
}

TEST_LIST = {
    { "Final matrix closes cycles and supplies later predecessors", test_last_cycle_matrix },
    { "Local predecessor table collisions growth reset and wrap", test_record_table },
    { "Duplicate triples are removed before dependency creation", test_duplicate_dependencies },
    { NULL, NULL }
} ;
