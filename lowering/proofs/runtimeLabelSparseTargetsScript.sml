Theory runtimeLabelSparseTargets
Ancestors
  runtimeLabelInvariant moduleLowering venomInst list

Theorem rb_sparse_full_target_list_ok_for:
  rb_operand_ok_for source_checks (Label fallback) ==>
  EVERY (\l. rb_operand_ok_for source_checks (Label l))
    (GENLIST (\i. if MEM i (MAP FST buckets) then sparse_bucket_label i
                  else fallback) n)
Proof
  strip_tac >> pure_rewrite_tac[EVERY_GENLIST] >> BETA_TAC >>
  rpt strip_tac >> IF_CASES_TAC >> gvs[sparse_bucket_label_def]
QED
