Theory branchOptCarries
Ancestors
  cfgReachability branchOptDefs branchOptSupplyProofs
  cfgWf venomWf venomInst venomState list rich_list pred_set stackPlanTypes unitShapeDefs

Triviality branch_opt_block_cfg:
  (!v prev. dfg_get_def dfg v = SOME prev /\ prev.inst_opcode = ISZERO ==>
    ?op. prev.inst_operands = [op] /\ ~is_label_operand op) /\
  branch_opt_block_supply dfg live_at s bb = (bb',s') ==>
  bb'.bb_label = bb.bb_label /\ set (bb_succs bb') = set (bb_succs bb)
Proof
  strip_tac >> drule branch_opt_block_supply_cases >> strip_tac >> gvs[] >>
  simp[EXTENSION, bb_succs_def, get_successors_def, get_label_def, is_terminator_def] >>
  Cases_on `front` >>
  gvs[LAST_CONS_cond, LAST_APPEND_CONS, get_successors_def, get_label_def, is_terminator_def,
      DISJ_COMM] >>
  qpat_assum `!v prev. _` (qspecl_then [`v`,`prev`] mp_tac) >> simp[] >>
  strip_tac >> Cases_on `op` >> gvs[is_label_operand_def, get_label_def, DISJ_COMM]
QED

Triviality branch_opt_blocks_cfg:
  !bbs s bbs' s'.
    (!v prev. dfg_get_def dfg v = SOME prev /\ prev.inst_opcode = ISZERO ==>
      ?op. prev.inst_operands = [op] /\ ~is_label_operand op) /\
    branch_opt_blocks_supply dfg live_at s bbs = (bbs',s') ==>
    MAP (\bb. (bb.bb_label,set (bb_succs bb))) bbs' =
    MAP (\bb. (bb.bb_label,set (bb_succs bb))) bbs
Proof
  Induct >> simp[branch_opt_blocks_supply_def] >> rpt gen_tac >>
  Cases_on `branch_opt_block_supply dfg live_at s h` >> rename1 `_ = (bb1,s1)` >>
  Cases_on `branch_opt_blocks_supply dfg live_at s1 bbs` >>
  simp[] >> strip_tac >> gvs[] >> metis_tac[branch_opt_block_cfg]
QED

Theorem branch_opt_preserves_all_reachable:
  fn_inst_wf fn /\ EVERY label_positions_ok (fn_insts fn) /\ all_reachable fn /\
  branch_opt_function_supply live_at s fn = (fn',s') ==>
  all_reachable fn'
Proof
  strip_tac >> mp_tac (Q.INST [`fn` |-> `fn`] iszero_def_operand) >> simp[] >> strip_tac >>
  qpat_x_assum `branch_opt_function_supply _ _ _ = _` mp_tac >>
  simp[branch_opt_function_supply_def] >>
  Cases_on `branch_opt_blocks_supply (dfg_build_function fn) live_at s fn.fn_blocks` >>
  simp[] >> strip_tac >> gvs[] >>
  drule_all branch_opt_blocks_cfg >> strip_tac >>
  rename1 `MAP _ bbs' = MAP _ fn.fn_blocks` >>
  qabbrev_tac `fn' = fn with fn_blocks := bbs'` >>
  `fn_labels fn' = fn_labels fn` by
    (qpat_assum `MAP _ bbs' = MAP _ fn.fn_blocks`
      (mp_tac o Q.AP_TERM `MAP FST`) >>
     simp[Abbr `fn'`, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]) >>
  `fn_entry_label fn' = fn_entry_label fn` by
    (Cases_on `fn'.fn_blocks` >> Cases_on `fn.fn_blocks` >>
     gvs[fn_labels_def, fn_entry_label_def, entry_block_def]) >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by
    (simp[FUN_EQ_THM, fn_cfg_edge_def] >> rpt gen_tac >>
     `!a ss. MEM (a,ss) (MAP (\bb. (bb.bb_label,set (bb_succs bb))) fn'.fn_blocks) <=>
             MEM (a,ss) (MAP (\bb. (bb.bb_label,set (bb_succs bb))) fn.fn_blocks)` by
       simp[Abbr `fn'`] >>
     fs[MEM_MAP] >> metis_tac[]) >>
  irule cfg_preserves_all_reachable >> qexists_tac `fn` >> simp[]
QED
