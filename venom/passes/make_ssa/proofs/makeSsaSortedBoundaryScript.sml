Theory makeSsaSortedBoundary
Ancestors
  makeSsaPresortShape makeSsaCurrentProps venomWf venomInst cfgWf unitShapeDefs list

Theorem make_ssa_sorted_first_block_no_preds:
  wf_function fn /\
  make_ssa_current_fn s fn = (fn',s') ==>
  (first_block_no_preds fn' <=> first_block_no_preds fn)
Proof
  strip_tac >> drule_all make_ssa_sorted_cfg >> strip_tac >>
  drule make_ssa_current_fn_labels >> strip_tac >>
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >>
  gvs[first_block_no_preds_def] >>
  `h'.bb_label = h.bb_label` by gvs[] >>
  `!l. (?bb. MEM bb fn'.fn_blocks /\ MEM l (bb_succs bb)) <=>
       (?bb. MEM bb fn.fn_blocks /\ MEM l (bb_succs bb))` by
    (qpat_x_assum `fn_cfg_edge _ = _` mp_tac >>
     simp[FUN_EQ_THM, fn_cfg_edge_def] >> metis_tac[]) >>
  qpat_x_assum `!l. _ <=> _` (qspec_then `h.bb_label` mp_tac) >>
  simp[EVERY_MEM] >> metis_tac[]
QED
