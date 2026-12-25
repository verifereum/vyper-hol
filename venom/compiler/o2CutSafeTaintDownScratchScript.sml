Theory o2CutSafeTaintDownScratch
Ancestors
  calleeEntryTaintDrop functionInlinerContract ptrDiscipline pred_set

Theorem cut_safe_decode_stop_down:
  !G small large fn s.
    taint_le $SUBSET small large /\ cut_safe_decode_stop G large fn s ==>
    cut_safe_decode_stop G small fn s
Proof
  simp[cut_safe_decode_stop_def] >> rpt gen_tac >> strip_tac >>
  conj_tac >- metis_tac[decode_stop_down] >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!bb c. _` (drule_all_then strip_assume_tac) >> simp[] >>
  qpat_x_assum `decode_prefix_reloc_ok G large _ _`
    (qx_choose_then `entry` strip_assume_tac o REWRITE_RULE [decode_prefix_reloc_ok_def]) >>
  simp[decode_prefix_reloc_ok_def] >> rpt gen_tac >> strip_tac >>
  qpat_assum `!reloc t. _` (qspecl_then [`reloc`, `t`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[op_taint_empty_down]) >> simp[]
QED
