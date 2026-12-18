Theory acReachability
Ancestors
  cfgReachability acSupplyProofs assertCombinerDefs mmWfProofs
  makeSsaCurrentCfg cfgWf venomWf venomInst list pred_set

Triviality ac_list_rel_successors:
  !xs ys.
    LIST_REL (\bb bb'. ?s1 s2. ac_transform_block dfg s1 bb = (bb',s2)) xs ys /\
    EVERY (\bb. bb_well_formed bb /\
      ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)) xs ==>
    block_succs_map ys = block_succs_map xs
Proof
  Induct >> simp[] >> Cases_on `ys` >> simp[] >> rpt strip_tac >>
  metis_tac[ac_transform_block_label, ac_transform_block_shape]
QED

Theorem ac_preserves_all_reachable:
  wf_function fn /\ all_reachable fn ==>
  all_reachable (FST (ac_transform_function su fn))
Proof
  strip_tac >> simp[ac_transform_function_def] >>
  Cases_on `ac_transform_blocks (dfg_build_function fn) su fn.fn_blocks` >>
  rename1 `_ = (bbs,su')` >> simp[] >>
  qabbrev_tac `fn' = fn with fn_blocks := bbs` >>
  `block_succs_map fn'.fn_blocks = block_succs_map fn.fn_blocks` by
    (simp[Abbr `fn'`] >> irule ac_list_rel_successors >>
     simp[EVERY_MEM] >> conj_tac
     >- metis_tac[wf_function_def, fn_inst_ids_distinct_block] >>
     qexists_tac `dfg_build_function fn` >>
     metis_tac[ac_transform_blocks_rel]) >>
  drule succs_map_cfg_edge >> strip_tac >>
  `fn_labels fn' = fn_labels fn` by
    metis_tac[block_succs_map_labels, fn_labels_def] >>
  irule cfg_preserves_all_reachable >> qexists_tac `fn` >> simp[]
QED
