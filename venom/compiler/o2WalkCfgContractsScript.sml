Theory o2WalkCfgContracts
Ancestors
  o2WalkFirstRepeat
  o2WalkSimplifyCfg o2WalkRta o2WalkConcretize o2WalkStepWrappers o2WalkCert
  o2WalkCertIntro o2FnRowCheck o2RowSimplifyCfg o2RowLabelAdd o2RowPreFmp o2RowSsa
  o2ScfgDjumpSccpRow o2ScfgDjumpSccpShape
  o2PassContract o1PassContract o2UnitShapeDefs o2UnitShapeProps fnScheduleRowContract
  venomPassSchedule venomPassDispatcher venomFnScheduleRunnerProps
  o1ContractSimplifyCfg simplifyCfgDefs simplifyCfgCorrectness simplifyCfgWfssa simplifyCfgPhiRepair simplifyCfgPhiProps
  rtaDefs rtaWeakSsa fmpStepBridge concretizeMemLocDefs concretizeReachability concretizeStageShape
  callLayoutDefs venomWeakSsaDefs venomWf venomInst list pair

fun finish_row_from source = drule_all_then (fn th => mp_tac th >> simp[] >> NO_TAC) source

Triviality o2_walk_simplify_cfg_shared:
  MEM k [6; 12; 22; 41] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row k rp (CFP_Simple VP_SimplifyCFG)
Proof
  disch_tac >> simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  mp_tac (Q.SPECL [`k`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_SimplifyCFG`] o2_walk_first_repeat_facts) >>
  impl_tac >- (simp[] >> fs[o2_fn_passes_def] >> gvs[]) >> strip_tac >>
  drule_all o2_simplify_cfg_structural >> strip_tac >>
  drule_then assume_tac simplify_cfg_pass_step_function >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)` by
    (mp_tac (Q.SPECL [`MEMTOP`, `CFP_Simple VP_SimplifyCFG`,
      `rp`, `observed`, `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
     fs[o2_fn_passes_def, o2_fn_row_def, Excl "isPREFIX"]) >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    first_block_no_phi fn /\ EVERY o2_label_positions_ok (fn_insts fn)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def, inst_shape_ok_at_def, EVERY_MEM] >>
  `ssa_weak fn` by fs[o2_fn_row_def] >>
  `scfg_phi_safe fn` by metis_tac[simplify_cfg_fn_ok_phi_safe, scfg_fn_ok_weak_ssa] >>
  `wf_ssa (simplify_cfg_fn fn)` by (irule simplify_cfg_fn_ssa_invariant_o2 >> simp[]) >>
  qpat_x_assum `out.fpo_function = _` (fn th => SUBST_ALL_TAC th >> assume_tac th) >>
  qpat_x_assum `MEM k [6; 12; 22; 41]`
    (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o SIMP_RULE (srw_ss()) []) >>
  asm_rewrite_tac[] >> qpat_x_assum `o2_fn_row _ fn` mp_tac >>
  simp[o2_fn_row_def, Excl "isPREFIX"] >> strip_tac >>
  simp[Excl "isPREFIX"] >>
  TRY (`EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks)` by
    (Cases_on `fn.fn_blocks` >> fs[canonical_param_prefix_def])) >>
  rpt conj_tac >>
  FIRST [
    finish_row_from (SPEC_ALL o2_simplify_cfg_pre_fmp_syntax_ok),
    finish_row_from (SPEC_ALL o2_simplify_cfg_no_late_params),
    finish_row_from (SPEC_ALL o2_simplify_cfg_no_alloca_names),
    finish_row_from (SPEC_ALL o2_simplify_cfg_pseudos_prefix),
    finish_row_from (SPEC_ALL o2_simplify_cfg_canonical_params),
    finish_row_from simplify_cfg_fn_no_alloca,
    finish_row_from simplify_cfg_establishes_all_reachable,
    finish_row_from (SIMP_RULE (srw_ss()) [GSYM simplify_cfg_fn_def]
      o2_simplify_cfg_no_label_second_add)]
QED

Theorem o2_walk_simplify_cfg_linear_steps:
  MEM k [6; 12; 22; 41] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp k rp (CFP_Simple VP_SimplifyCFG)
Proof
  strip_tac >> irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_simplify_cfg_shared]
QED

Theorem o2_walk_simplify_cfg_table_step:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 41 rp (CFP_Simple VP_SimplifyCFG)
Proof
  irule o2_walk_step_djmp_tail >> simp[o2_walk_simplify_cfg_shared]
QED

Triviality o2_walk_rta_shared:
  rows_step_contract_with_shape ShapeO2 o2_fn_row 21 rp (CFP_Simple VP_RevertToAssert)
Proof
  simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  mp_tac (Q.SPECL [`21`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_RevertToAssert`] o2_walk_first_repeat_facts) >>
  simp[o2_fn_passes_def] >> strip_tac >>
  drule_all o2_walk_cert_rta >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)` by
    (mp_tac (Q.SPECL [`MEMTOP`, `CFP_Simple VP_RevertToAssert`,
      `rp`, `observed`, `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
     fs[o2_fn_passes_def, o2_fn_row_def]) >>
  `rta_transform_function_supply s fn = (out.fpo_function,out.fpo_supply)` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member, lookup_unique_function_member] >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  qpat_x_assum `o2_fn_row 21 fn` (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_def]) >>
  `ssa_form fn` by fs[ssa_weak_def] >>
  simp[o2_fn_row_def] >> rpt conj_tac >>
  FIRST [
    finish_row_from (SPEC_ALL o2_revert_to_assert_pre_fmp_syntax_ok),
    finish_row_from rta_preserves_ssa_weak,
    finish_row_from (SIMP_RULE (srw_ss()) [] o2_revert_to_assert_no_label_second_add)]
QED

Theorem o2_walk_rta_linear:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 21 rp (CFP_Simple VP_RevertToAssert)
Proof
  irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_rta_shared]
QED

Triviality o2_walk_concretize_shared:
  rows_step_contract_with_shape ShapeO2 o2_fn_row 36 rp (CFP_Simple VP_ConcretizeMemLoc)
Proof
  simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  mp_tac (Q.SPECL [`36`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_ConcretizeMemLoc`] o2_walk_first_repeat_facts) >>
  simp[o2_fn_passes_def] >> strip_tac >>
  drule_all walk_cert_concretize_nonopaque >> strip_tac >>
  drule_all walk_cert_structural_nonopaque_dalloca >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)` by
    (mp_tac (Q.SPECL [`MEMTOP`, `CFP_Simple VP_ConcretizeMemLoc`,
      `rp`, `observed`, `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
     fs[o2_fn_passes_def, o2_fn_row_def]) >>
  `concretize_function_fuel_in_context (concretize_memloc_fuel fn)
     observed.cu_context observed.cu_context.ctx_global_reserved fn = SOME out.fpo_function` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_concretize, AllCaseEqs()] >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  qpat_x_assum `o2_fn_row 36 fn` (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_def]) >>
  simp[o2_fn_row_def] >> rpt conj_tac >>
  FIRST [
    finish_row_from concretize_function_in_context_pre_fmp_syntax_ok,
    finish_row_from (SPEC_ALL o2_concretize_mem_loc_wf_ssa),
    finish_row_from concretize_preserves_all_reachable,
    finish_row_from (SIMP_RULE (srw_ss()) [] o2_concretize_no_label_second_add)]
QED

Theorem o2_walk_concretize_linear:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 36 rp (CFP_Simple VP_ConcretizeMemLoc)
Proof
  irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_concretize_shared]
QED
