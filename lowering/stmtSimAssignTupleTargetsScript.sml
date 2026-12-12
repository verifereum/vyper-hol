Theory stmtSimAssignTupleTargets
Ancestors
  tupleTargetStoreProps stmtSimReturn

Theorem tuple_target_aligned_sizes:
  !cenv cx g ty tv.
    tuple_target_aligned cenv cx g ty tv ==>
    evaluate_type (get_tenv cx) ty = SOME tv /\
    type_memory_bytes cenv ty = type_memory_size tv /\
    0 < type_memory_size tv
Proof
  rpt gen_tac >> simp[tuple_target_aligned_def] >> strip_tac
  >- gvs[]
  >- (drule_all word_type_sizes >>
      disch_then (qspec_then `cenv` strip_assume_tac) >> simp[])
  >> drule_all word_type_sizes >>
  disch_then (qspec_then `cenv` strip_assume_tac) >> simp[]
QED
