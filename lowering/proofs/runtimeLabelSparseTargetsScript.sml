Theory runtimeLabelSparseTargets
Ancestors
  runtimeLabelInvariant moduleLowering venomInst list

Theorem rb_sparse_bucket_label_ok_for[local]:
  rb_operand_ok_for source_checks (Label (sparse_bucket_label i))
Proof
  `13 < LENGTH (sparse_bucket_label i)` by simp[sparse_bucket_label_def] >>
  simp[rb_operand_ok_for_def] >>
  conj_tac >> strip_tac >> fs[]
QED

Theorem rb_sparse_full_target_list_ok_for:
  rb_operand_ok_for source_checks (Label fallback) ==>
  EVERY (\l. rb_operand_ok_for source_checks (Label l))
    (GENLIST (\i. if MEM i (MAP FST buckets) then sparse_bucket_label i
                  else fallback) n)
Proof
  strip_tac >> pure_rewrite_tac[EVERY_GENLIST] >> BETA_TAC >>
  rpt strip_tac >> IF_CASES_TAC >>
  asm_rewrite_tac[rb_sparse_bucket_label_ok_for]
QED
