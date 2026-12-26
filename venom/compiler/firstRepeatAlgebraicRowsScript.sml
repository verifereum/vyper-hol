Theory firstRepeatAlgebraicRows
Ancestors
  firstRepeatAlgebraicOpt firstRepeatAlgebraicOrigins firstRepeatMem2VarOrigins
  firstRepeatCfg firstRepeatPhi
  firstRepeatSsaPhiOrigins firstRepeatSimplifyOrigins firstRepeatPhiOrigins
  makeSsaDefs cfgWf venomWf venomInst o1PassContract o2UnitShapeDefs irSupply
  simplifyCfgDefs phiTransform affineFoldingDefs algebraicOptDefs sccpDefs
  assignElimDefs mem2varDefs unitShapeDefs o2PassContract venomPassDispatcher
  lowerDloadPtrStatic list

val origins = ``fn_phi_operand_defs_assign_or_phi``;

Triviality no_phi_input_facts:
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) ==>
  fn_phi_operands_single_def fn /\ fn_phi_outputs_single_def fn /\
  fn_phis_cover_preds fn /\ fn_phi_operand_defs_assign_or_phi fn
Proof
  simp[fn_phi_operands_single_def_def, fn_phi_outputs_single_def_def,
       fn_phis_cover_preds_def, fn_phi_operand_defs_assign_or_phi_def,
       EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

(* PARKED FOR A TYPECHECK ONLY
Proof
  strip_tac >>
  `!bb inst. MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions /\
     inst.inst_opcode = PHI ==>
     ao_resolve_iszero_inst (ao_compute_fn_iszero_targets func) inst = inst` by
    (rpt strip_tac >> irule algebraic_opt_phi_iszero_identity >> simp[] >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  drule_all algebraic_opt_phi_operand_defs_assign_or_phi >> strip_tac >> simp[] >>
  irule algebraic_opt_first_repeat_carry >>
  qexistsl_tac [`func`,`supply`,`supply'`] >> simp[] >> metis_tac[]
QED
*)
Theorem algebraic_opt_first_repeat_carry_from_origins:
  wf_function func /\ fn_inst_wf func /\ fn_shape_ok_at ShapeO2 func /\
  ir_supply_covers_fn supply func /\ ir_supply_inst_ok supply /\
  fn_first_repeat_preds_bounded func /\ fn_first_repeat_phis_non_degenerate func /\
  ^origins func /\ ao_transform_function_supply supply func = (func',supply') ==>
  fn_first_repeat_preds_bounded func' /\ fn_first_repeat_phis_non_degenerate func' /\
  ^origins func'
Proof
  strip_tac >>
  drule_all_then assume_tac algebraic_opt_phi_operand_defs_assign_or_phi >>
  `!tbl bb inst.
      MEM bb func.fn_blocks /\ fn_first_repeat_label func bb.bb_label /\
      MEM inst bb.bb_instructions /\ inst.inst_opcode = PHI /\
      set (MAP FST tbl) SUBSET set (MAP FST (ao_compute_fn_iszero_targets func)) ==>
      ao_resolve_iszero_inst tbl inst = inst` by
    (rpt strip_tac >> metis_tac[algebraic_opt_phi_iszero_identity, fn_insts_def, MEM_fn_insts_blocks]) >>
  drule_all_then strip_assume_tac algebraic_opt_first_repeat_carry >> simp[]
QED

Theorem make_ssa_step_phi_operand_origins:
  fn_pass_step rp (CFP_Simple VP_MakeSSA) unit s func out /\
  o1_fn_shape_at ShapeO2 unit.cu_context func /\ ir_supply_inst_ok s /\
  all_reachable func /\ fn_defs_reach_uses func /\
  fn_phi_operands_single_def func /\ fn_phi_outputs_single_def func /\
  fn_phis_cover_preds func /\ fn_nonassign_outputs_single_def func /\
  fn_phi_operand_defs_assign_or_phi func ==>
  fn_phi_operand_defs_assign_or_phi out.fpo_function
Proof
  strip_tac >> drule_then assume_tac fn_pass_step_input_covers_fn >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
      fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then ACCEPT_TAC make_ssa_phi_operand_defs_assign_or_phi
QED

Theorem first_make_ssa_step_phi_operand_origins:
  fn_pass_step rp (CFP_Simple VP_MakeSSA) unit s func out /\
  o1_fn_shape_at ShapeO2 unit.cu_context func /\ ir_supply_inst_ok s /\
  all_reachable func /\ fn_defs_reach_uses func /\
  EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts func) /\
  fn_nonassign_outputs_single_def func ==>
  fn_phi_operand_defs_assign_or_phi out.fpo_function
Proof
  strip_tac >> drule_then strip_assume_tac no_phi_input_facts >>
  drule_all_then ACCEPT_TAC make_ssa_step_phi_operand_origins
QED

Theorem mem2var_step_phi_operand_origins:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) unit s func out /\
  o1_fn_shape_at ShapeO2 unit.cu_context func /\ ir_supply_inst_ok s /\
  ssa_form func /\ m2v_fresh_names_disjoint func /\
  fn_phi_operand_defs_assign_or_phi func ==>
  fn_phi_operand_defs_assign_or_phi out.fpo_function /\
  fn_nonassign_outputs_single_def out.fpo_function
Proof
  strip_tac >> drule_then assume_tac fn_pass_step_input_covers_fn >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
      fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  rename1 `m2v_transform_function_supply _ _ = SOME result` >>
  PairCases_on `result` >> gvs[] >>
  drule_all_then ACCEPT_TAC mem2var_phi_operand_defs_assign_or_phi
QED

Theorem phi_elimination_step_phi_operand_origins:
  fn_pass_step rp (CFP_Simple VP_PhiElimination) unit s func out /\
  fn_phi_operand_defs_assign_or_phi func ==>
  fn_phi_operand_defs_assign_or_phi out.fpo_function
Proof
  strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  metis_tac[phi_elim_phi_operand_defs_assign_or_phi]
QED

Theorem affine_folding_step_phi_operand_origins:
  fn_pass_step rp (CFP_Simple VP_AffineFolding) unit s func out /\
  fn_phi_operand_defs_assign_or_phi func ==>
  fn_phi_operand_defs_assign_or_phi out.fpo_function
Proof
  strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  metis_tac[affine_folding_phi_operand_defs_assign_or_phi]
QED

Theorem algebraic_opt_step_phi_operand_origins:
  fn_pass_step rp (CFP_Simple VP_AlgebraicOptimization) unit s func out /\
  o1_fn_shape_at ShapeO2 unit.cu_context func /\ ir_supply_inst_ok s /\
  fn_phi_operand_defs_assign_or_phi func ==>
  fn_phi_operand_defs_assign_or_phi out.fpo_function
Proof
  strip_tac >> drule_then assume_tac fn_pass_step_input_covers_fn >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
      fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then ACCEPT_TAC algebraic_opt_phi_operand_defs_assign_or_phi
QED

Theorem sccp_step_phi_operand_origins:
  fn_pass_step rp (CFP_Simple VP_SCCP) unit s func out /\
  fn_phi_operand_defs_assign_or_phi func ==>
  fn_phi_operand_defs_assign_or_phi out.fpo_function
Proof
  strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
  drule_all_then ACCEPT_TAC sccp_phi_operand_defs_assign_or_phi
QED

Theorem simplify_cfg_step_phi_operand_origins:
  fn_pass_step rp (CFP_Simple VP_SimplifyCFG) unit s func out /\
  o1_fn_shape_at ShapeO2 unit.cu_context func /\
  fn_phi_operand_defs_assign_or_phi func ==>
  fn_phi_operand_defs_assign_or_phi out.fpo_function
Proof
  strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
      fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then ACCEPT_TAC simplify_cfg_phi_operand_defs_assign_or_phi
QED

Theorem assign_elimination_step_phi_operand_origins:
  fn_pass_step rp (CFP_Simple VP_AssignElimination) unit s func out /\
  fn_phi_operand_defs_assign_or_phi func ==>
  fn_phi_operand_defs_assign_or_phi out.fpo_function
Proof
  strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  metis_tac[assign_elim_phi_operand_defs_assign_or_phi]
QED

Theorem simplify_cfg_step_nonassign_outputs:
  fn_pass_step rp (CFP_Simple VP_SimplifyCFG) unit s func out /\
  o1_fn_shape_at ShapeO2 unit.cu_context func /\
  fn_nonassign_outputs_single_def func ==>
  fn_nonassign_outputs_single_def out.fpo_function
Proof
  strip_tac >>
  gvs[fn_pass_step_def, o1_fn_shape_at_def, execute_configured_fn_pass_def,
      fn_pass_output_def, AllCaseEqs(), pairTheory.pair_case_eq, LET_THM] >>
  drule_all_then ACCEPT_TAC simplify_cfg_unique_nonassign_defs
QED
