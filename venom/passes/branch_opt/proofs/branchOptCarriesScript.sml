Theory branchOptCarries
Ancestors
  cfgReachability branchOptDefs branchOptSupplyProofs
  cfgWf venomWf venomInst venomState list rich_list pred_set stackPlanTypes unitShapeDefs
  ssaBlockTransport ssaAvailablePred dfgAnalysisProps irSupply o2UnitShapeDefs

Triviality branch_opt_iszero_operand:
  fn_inst_wf fn /\
  (!i. MEM i (fn_insts fn) /\ i.inst_opcode = ISZERO ==>
       EVERY (\op. ~is_label_operand op) i.inst_operands) ==>
  !v prev. dfg_get_def (dfg_build_function fn) v = SOME prev /\
    prev.inst_opcode = ISZERO ==>
    ?op. prev.inst_operands = [op] /\ ~is_label_operand op
Proof
  rpt strip_tac >> drule dfg_build_function_correct >> strip_tac >>
  `inst_wf prev` by
    (gvs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  first_x_assum (qspec_then `prev` mp_tac) >> simp[]
QED

Triviality branch_opt_o2_iszero_operand:
  fn_inst_wf fn /\ EVERY o2_label_positions_ok (fn_insts fn) ==>
  !v prev. dfg_get_def (dfg_build_function fn) v = SOME prev /\
    prev.inst_opcode = ISZERO ==>
    ?op. prev.inst_operands = [op] /\ ~is_label_operand op
Proof
  strip_tac >> mp_tac (Q.INST [`fn` |-> `fn`] branch_opt_iszero_operand) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> fs[EVERY_MEM] >>
      `o2_label_positions_ok i` by metis_tac[] >>
      qpat_x_assum `!e. MEM e (fn_insts fn) ==> _` kall_tac >>
      qpat_x_assum `o2_label_positions_ok i` mp_tac >>
      simp[o2_label_positions_ok_def] >> simp[label_positions_ok_def, EVERY_MEM]) >>
  DISCH_THEN ACCEPT_TAC
QED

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

Triviality branch_opt_function_cfg:
  fn_inst_wf fn /\ EVERY o2_label_positions_ok (fn_insts fn) /\
  branch_opt_function_supply live_at s fn = (fn',s') ==>
  fn_entry_label fn' = fn_entry_label fn /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\ fn_labels fn' = fn_labels fn
Proof
  strip_tac >> mp_tac (Q.INST [`fn` |-> `fn`] branch_opt_o2_iszero_operand) >> simp[] >> strip_tac >>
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
  simp[]
QED

Theorem branch_opt_preserves_all_reachable:
  fn_inst_wf fn /\ EVERY o2_label_positions_ok (fn_insts fn) /\ all_reachable fn /\
  branch_opt_function_supply live_at s fn = (fn',s') ==>
  all_reachable fn'
Proof
  strip_tac >> drule_all branch_opt_function_cfg >> strip_tac >>
  irule cfg_preserves_all_reachable >> qexists_tac `fn` >> simp[]
QED

Triviality branch_opt_input_available:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ all_reachable fn /\
  MEM bb fn.fn_blocks /\ n < LENGTH bb.bb_instructions /\
  (EL n bb.bb_instructions).inst_opcode = JNZ /\
  MEM (Var v) (EL n bb.bb_instructions).inst_operands /\
  dfg_get_def (dfg_build_function fn) v = SOME prev /\
  prev.inst_opcode = ISZERO /\ MEM (Var x) prev.inst_operands ==>
  (!P. boundary_pred fn bb n P ==> P x)
Proof
  strip_tac >>
  `!P. boundary_pred fn bb n P ==> P v` by
    (rpt strip_tac >> irule boundary_pred_operand >>
     qexistsl [`bb`,`fn`,`n`] >> simp[]) >>
  drule dfg_build_function_correct >> strip_tac >>
  `fn_reachable fn bb.bb_label` by metis_tac[all_reachable_def] >>
  mp_tac (Q.INST [`di` |-> `prev`, `out` |-> `v`, `v` |-> `x`]
    boundary_pred_definition_input_available) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
  DISCH_THEN ACCEPT_TAC
QED

Triviality branch_opt_block_ssa_transport:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ all_reachable fn /\
  MEM bb fn.fn_blocks /\
  (!v prev. dfg_get_def (dfg_build_function fn) v = SOME prev /\
    prev.inst_opcode = ISZERO ==> ?op. prev.inst_operands = [op]) /\
  branch_opt_block_supply (dfg_build_function fn) live_at s bb = (bb',s') ==>
  bb'.bb_label = bb.bb_label /\
  (!i v. MEM i bb.bb_instructions /\ MEM v i.inst_outputs ==>
    ?j. MEM j bb'.bb_instructions /\ MEM v j.inst_outputs) /\
  (!i. MEM i bb'.bb_instructions /\ i.inst_opcode = PHI ==>
    MEM i bb.bb_instructions) /\
  (!n v. n < LENGTH bb'.bb_instructions /\
    (EL n bb'.bb_instructions).inst_opcode <> PHI /\
    MEM (Var v) (EL n bb'.bb_instructions).inst_operands ==>
    (?db di. MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
      MEM v di.inst_outputs /\ db.bb_label <> bb.bb_label /\
      fn_dominates fn db.bb_label bb.bb_label) \/
    (?j. j < n /\ MEM v (EL j bb'.bb_instructions).inst_outputs))
Proof
  strip_tac >> drule branch_opt_block_supply_cases >> strip_tac >> gvs[] >>
  rpt conj_tac >> rpt strip_tac >> gvs[MEM_APPEND]
  >- (metis_tac[])
  >- (`!P. boundary_pred fn bb n P ==> P v` by metis_tac[boundary_pred_operand] >>
      fs[boundary_pred_available_iff] >> metis_tac[])
  >- metis_tac[]
  >- (qexists_tac `i with inst_operands := [HD prev.inst_operands; Label g; Label f]` >> simp[])
  >- (Cases_on `n < LENGTH front`
      >- (`!P. boundary_pred fn bb n P ==> P v'` by
            (rpt strip_tac >> irule boundary_pred_operand >>
             qexistsl [`bb`,`fn`,`n`] >> gvs[EL_APPEND_EQN]) >>
          fs[boundary_pred_available_iff] >> gvs[EL_APPEND_EQN]
          >- (disj1_tac >> qexistsl [`db`,`di`] >> simp[]) >>
          disj2_tac >> qexists_tac `j` >> simp[]) >>
      `n = LENGTH front` by decide_tac >> gvs[EL_APPEND_EQN] >>
      qpat_assum `!v prev. _` (qspecl_then [`v`,`prev`] mp_tac) >> simp[] >>
      strip_tac >> gvs[] >>
      `!P. boundary_pred fn bb (LENGTH front) P ==> P v'` by
        (mp_tac (Q.INST [`n` |-> `LENGTH (front:instruction list)`, `x` |-> `v'`] branch_opt_input_available) >>
         impl_tac >- gvs[EL_APPEND_EQN] >> DISCH_THEN ACCEPT_TAC) >>
      fs[boundary_pred_available_iff] >> gvs[EL_APPEND_EQN]
      >- (disj1_tac >> qexistsl [`db`,`di`] >> simp[]) >>
      disj2_tac >> qexists_tac `j` >> simp[])
  >- metis_tac[]
  >- (qexists_tac `i with inst_operands := [Var tmp; Label g; Label f]` >> simp[])
  >- (Cases_on `n < LENGTH front`
      >- (`!P. boundary_pred fn bb n P ==> P v'` by
            (rpt strip_tac >> irule boundary_pred_operand >>
             qexistsl [`bb`,`fn`,`n`] >> gvs[EL_APPEND_EQN]) >>
          fs[boundary_pred_available_iff] >> gvs[EL_APPEND_EQN]
          >- (disj1_tac >> qexistsl [`db`,`di`] >> simp[]) >>
          disj2_tac >> qexists_tac `j` >> simp[]) >>
      Cases_on `n = LENGTH front`
      >- (gvs[EL_APPEND_EQN] >>
          `!P. boundary_pred fn bb (LENGTH front) P ==> P v` by
            (rpt strip_tac >> irule boundary_pred_operand >>
             qexistsl [`bb`,`fn`,`LENGTH (front:instruction list)`] >> gvs[EL_APPEND_EQN]) >>
          fs[boundary_pred_available_iff] >> gvs[EL_APPEND_EQN]
          >- (disj1_tac >> qexistsl [`db`,`di`] >> simp[]) >>
          disj2_tac >> qexists_tac `j` >> simp[]) >>
      `n = LENGTH front + 1` by decide_tac >> gvs[EL_APPEND_EQN] >>
      disj2_tac >> qexists_tac `LENGTH (front:instruction list)` >> simp[EL_APPEND_EQN])
QED

Triviality branch_opt_blocks_rel:
  !bbs s bbs' s'.
    EVERY (\bb. MEM bb fn.fn_blocks) bbs /\
    branch_opt_blocks_supply (dfg_build_function fn) live_at s bbs = (bbs',s') ==>
    LIST_REL (\bb bb'. MEM bb fn.fn_blocks /\
      ?s1 s2. branch_opt_block_supply (dfg_build_function fn) live_at s1 bb = (bb',s2))
      bbs bbs'
Proof
  Induct >> simp[branch_opt_blocks_supply_def] >> rpt gen_tac >>
  Cases_on `branch_opt_block_supply (dfg_build_function fn) live_at s h` >>
  rename1 `_ = (bb1,s1)` >>
  Cases_on `branch_opt_blocks_supply (dfg_build_function fn) live_at s1 bbs` >>
  simp[] >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem branch_opt_preserves_wf_ssa:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ all_reachable fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\
  branch_opt_function_supply live_at s fn = (fn',s') ==>
  wf_ssa fn'
Proof
  strip_tac >> drule_all branch_opt_function_cfg >> strip_tac >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `ssa_form fn'` by metis_tac[branch_opt_function_supply_ssa_form] >>
  `def_dominates_uses fn` by fs[wf_ssa_def] >>
  `!v prev. dfg_get_def (dfg_build_function fn) v = SOME prev /\
    prev.inst_opcode = ISZERO ==> ?op. prev.inst_operands = [op]` by
    metis_tac[branch_opt_o2_iszero_operand] >>
  simp[wf_ssa_def] >> irule block_transport_def_dominates_uses >>
  qexists_tac `fn` >> simp[] >>
  qpat_x_assum `branch_opt_function_supply _ _ _ = _` mp_tac >>
  simp[branch_opt_function_supply_def] >>
  Cases_on `branch_opt_blocks_supply (dfg_build_function fn) live_at s fn.fn_blocks` >>
  simp[] >> strip_tac >> gvs[] >>
  `EVERY (\bb. MEM bb fn.fn_blocks) fn.fn_blocks` by simp[EVERY_MEM] >>
  drule_all branch_opt_blocks_rel >> strip_tac >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt gen_tac >> CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >>
  drule_all branch_opt_block_ssa_transport >> simp[]
QED
