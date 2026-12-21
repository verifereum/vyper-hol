Theory firstRepeatSteps
Ancestors
  firstRepeatCfgCollapse firstRepeatMakeSsa firstRepeatSimpleCarries
  firstRepeatAlgebraicRows firstRepeatSccp firstRepeatMem2Var firstRepeatLoadElim
  firstRepeatRevertToAssert firstRepeatInternalForward firstRepeatReadonlyForward
  firstRepeatLatePasses firstRepeatIteratedPasses firstRepeatDretCfg
  lowerDloadPtrStatic o2PassContract o1PassContract venomPassDispatcher
  venomWf list pair

Theorem simplify_cfg_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SimplifyCFG) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_phis_cover_preds f /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac simplify_cfg_first_repeat_carry >> simp[]
QED

Theorem first_make_ssa_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_MakeSSA) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
    make_ssa_input_ok f /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac fn_pass_step_input_covers_fn >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac first_make_ssa_first_repeat_carry >> simp[]
QED

Theorem phi_elimination_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_PhiElimination) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac phi_elimination_first_repeat_carry >> simp[]
QED

Theorem affine_folding_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AffineFolding) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  `ALL_DISTINCT (fn_labels f)` by fs[o1_fn_shape_at_def, wf_function_def] >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac affine_folding_first_repeat_carry >> simp[]
QED

Theorem algebraic_opt_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AlgebraicOptimization) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_phi_operand_defs_assign_or_phi f /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac fn_pass_step_input_covers_fn >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac (BETA_RULE algebraic_opt_first_repeat_carry_from_origins) >> simp[]
QED

Theorem sccp_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SCCP) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  `ALL_DISTINCT (fn_labels f)` by fs[o1_fn_shape_at_def, wf_function_def] >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac sccp_first_repeat_carry >> simp[]
QED

Theorem assign_elimination_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AssignElimination) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac assign_elim_first_repeat_carry >> simp[]
QED

Theorem mem2var_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  `ALL_DISTINCT (fn_labels f)` by fs[o1_fn_shape_at_def, wf_function_def] >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  PairCases_on `z` >> gvs[] >>
  drule_all_then strip_assume_tac mem2var_first_repeat_carry >> simp[]
QED

Theorem make_ssa_with_output_ssa_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_MakeSSA) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    all_reachable f /\
    fn_defs_reach_uses f /\
    wf_ssa out.fpo_function /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac fn_pass_step_input_covers_fn >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac make_ssa_first_repeat_carry_with_output_ssa >> simp[]
QED

Theorem load_elimination_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_LoadElimination) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac fn_pass_step_input_covers_fn >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac load_elim_supplied_first_repeat_carry >> simp[]
QED

Theorem revert_to_assert_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_RevertToAssert) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac revert_to_assert_first_repeat_carry >> simp[]
QED

Theorem internal_return_forward_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac internal_return_forward_first_repeat_carry >> simp[]
QED

Theorem readonly_invoke_forward_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac readonly_invoke_forward_first_repeat_carry >> simp[]
QED

Theorem lower_dload_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_LowerDload) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac lower_dload_first_repeat_carry >> simp[]
QED

Theorem remove_unused_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_RemoveUnusedVariables) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac remove_unused_first_repeat_carry >> simp[]
QED

Theorem cse_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_CSE 6) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac cse_first_repeat_carry >> simp[]
QED

Theorem concretize_memloc_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_ConcretizeMemLoc) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac concretize_memloc_first_repeat_carry >> simp[]
QED

Theorem fmp_lowering_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_FmpLowering) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac fmp_lowering_first_repeat_carry >> simp[]
QED

Theorem dret_desugar_step_first_repeat_carry:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_DretDesugar) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
    fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
     fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then strip_assume_tac dret_desugar_first_repeat_carry >> simp[]
QED
