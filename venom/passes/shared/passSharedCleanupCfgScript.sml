Theory passSharedCleanupCfg
Ancestors
  passSharedDefs passSharedProps cfgWf venomWf venomInst list

Theorem clear_nops_cfg:
  wf_function func ==>
  fn_cfg_edge (clear_nops_function func) = fn_cfg_edge func /\
  fn_dominates (clear_nops_function func) = fn_dominates func
Proof
  strip_tac >>
  `fn_cfg_edge (clear_nops_function func) = fn_cfg_edge func` by (
    `!bb. MEM bb func.fn_blocks ==>
          bb_succs (clear_nops_block bb) = bb_succs bb` by
      metis_tac[clear_nops_succs, wf_function_def] >>
    simp[FUN_EQ_THM, fn_cfg_edge_def, clear_nops_function_def,
         MEM_MAP, PULL_EXISTS] >>
    rpt gen_tac >> eq_tac >> strip_tac >>
    rename1 `MEM bb func.fn_blocks` >>
    first_x_assum drule >> strip_tac >>
    qexists_tac `bb` >> fs[clear_nops_block_def]) >>
  `!path. is_fn_path (clear_nops_function func) path = is_fn_path func path` by (
    Induct >> simp[is_fn_path_def] >>
    gen_tac >> Cases_on `path` >> fs[is_fn_path_def]) >>
  simp[FUN_EQ_THM, fn_dominates_def, fn_reachable_def,
       clear_nops_preserves_entry_label]
QED
