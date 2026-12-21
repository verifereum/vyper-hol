Theory firstRepeatSccp
Ancestors
  firstRepeatCfg firstRepeatPhi firstRepeatCarry
  sccpDefs passTransform passSimulationProps passSharedDefs simplifyCfgStruct
  venomInst venomWf list rich_list indexedLists

Triviality sccp_subst_label_member[simp]:
  MEM (Label lbl) (MAP (const_subst_op st) ops) <=> MEM (Label lbl) ops
Proof
  Induct_on `ops` >> simp[] >>
  Cases_on `h` >> simp[const_subst_op_def] >> BasicProvers.TOP_CASE_TAC >> simp[]
QED

Triviality sccp_branch_or_same:
  sccp_inst st i = i \/
  sccp_inst st i = i with inst_operands := MAP (const_subst_op st) i.inst_operands \/
  (sccp_inst st i).inst_opcode = NOP \/
  (i.inst_opcode = JNZ /\ (sccp_inst st i).inst_opcode = JMP /\
   !lbl. MEM (Label lbl) (sccp_inst st i).inst_operands ==>
     MEM (Label lbl) (MAP (const_subst_op st) i.inst_operands))
Proof
  Cases_on `i.inst_opcode = PHI` >> simp[sccp_inst_def] >>
  qabbrev_tac `ops = MAP (const_subst_op st) i.inst_operands` >>
  Cases_on `i.inst_opcode = JNZ` >> simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[mk_nop_inst_def]) >>
  qpat_assum `MAP (const_subst_op st) i.inst_operands = _` (fn eq =>
     mp_tac (Q.GEN `lbl` (PURE_REWRITE_RULE [eq, MEM] (Q.INST [`ops` |-> `i.inst_operands`]
       sccp_subst_label_member)))) >>
  metis_tac[]
QED

Triviality sccp_successor_and_phi:
  (MEM lbl (get_successors (sccp_inst st i)) ==> MEM lbl (get_successors i)) /\
  ((sccp_inst st i).inst_opcode = PHI ==> sccp_inst st i = i)
Proof
  mp_tac sccp_branch_or_same >> simp[] >>
  rpt strip_tac >> gvs[get_successors_mem_label, is_terminator_def] >>
  fs[sccp_inst_def]
QED

Triviality sccp_block_successors:
  MEM lbl (bb_succs (analysis_block_transform sccp_bottom result
    (\lat i. [if lat.sl_executable then sccp_inst lat.sl_vals i else i]) bb)) ==>
  MEM lbl (bb_succs bb)
Proof
  qabbrev_tac `rewrite_inst = \idx i.
    let lat = df_at sccp_bottom result bb.bb_label idx in
    if lat.sl_executable then sccp_inst lat.sl_vals i else i` >>
  `(analysis_block_transform sccp_bottom result
       (\lat i. [if lat.sl_executable then sccp_inst lat.sl_vals i else i]) bb).bb_instructions =
    MAPi rewrite_inst bb.bb_instructions` by
    simp[analysis_block_transform_def, flat_mapi_singleton, Abbr `rewrite_inst`] >>
  Cases_on `bb.bb_instructions` >> simp[bb_succs_def, MEM_nub] >>
  rename1 `bb.bb_instructions = head::tail` >>
  qspecl_then [`rewrite_inst`, `head::tail`] mp_tac last_mapi >>
  simp[] >> disch_then SUBST1_TAC >>
  simp[Abbr `rewrite_inst`] >> COND_CASES_TAC >> simp[] >> metis_tac[sccp_successor_and_phi]
QED

Theorem sccp_first_repeat_carry:
  sccp_function func = SOME func' /\ ALL_DISTINCT (fn_labels func) /\
  fn_first_repeat_preds_bounded func /\ fn_first_repeat_phis_non_degenerate func ==>
  fn_first_repeat_preds_bounded func' /\ fn_first_repeat_phis_non_degenerate func'
Proof
  strip_tac >>
  `func'.fn_blocks = MAP (analysis_block_transform sccp_bottom (sccp_df_analyze func)
        (\lat i. [if lat.sl_executable then sccp_inst lat.sl_vals i else i])) func.fn_blocks` by
    gvs[sccp_function_def, AllCaseEqs(), analysis_function_transform_def,
       function_map_transform_def] >>
  `fn_labels func' = fn_labels func` by
    simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF, analysis_block_transform_def] >>
  `!src dst. fn_cfg_edge func' src dst ==> fn_cfg_edge func src dst` by
    (simp[fn_cfg_edge_def, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
     rename1 `MEM source func.fn_blocks` >> qexists_tac `source` >>
     fs[analysis_block_transform_def] >>
     metis_tac[REWRITE_RULE [analysis_block_transform_def] sccp_block_successors]) >>
  irule fn_first_repeat_carry >> qexists_tac `func` >> simp[] >>
  simp[analysis_block_transform_def, flat_mapi_singleton, MEM_MAP, MEM_MAPi, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  COND_CASES_TAC >> gvs[] >> metis_tac[sccp_successor_and_phi, EL_MEM]
QED
