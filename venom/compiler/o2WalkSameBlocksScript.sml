Theory o2WalkSameBlocks
Ancestors
  unitShapeDefs venomWf venomInst list

Theorem copy_phi_var_same_insts:
  fn_insts f = fn_insts g ==> (copy_phi_var origin f x <=> copy_phi_var origin g x)
Proof
  strip_tac >> eq_tac >> strip_tac >> drule copy_phi_var_mono >>
  disch_then irule >> simp[]
QED

Theorem reachable_fn_same_blocks:
  f.fn_blocks = g.fn_blocks ==> (reachable_fn f).fn_blocks = (reachable_fn g).fn_blocks
Proof
  strip_tac >>
  `fn_cfg_edge f = fn_cfg_edge g` by simp[FUN_EQ_THM, fn_cfg_edge_def] >>
  `fn_reachable f = fn_reachable g` by
    simp[FUN_EQ_THM, fn_reachable_def, fn_entry_label_def, entry_block_def] >>
  `reachable_preds f = reachable_preds g` by
    simp[FUN_EQ_THM, reachable_preds_def] >>
  `reachable_inst f = reachable_inst g` by
    simp[FUN_EQ_THM, reachable_inst_def] >>
  simp[reachable_fn_def]
QED
