Theory o2WalkRewriteContracts
Ancestors
  o2WalkFirstRepeat firstRepeatMakeSsaRetained
  o2WalkMakeSsa o2WalkMemMerge o2WalkSue o2WalkCert o2WalkCertIntro
  o2WalkStepWrappers o2FnRowCheck o2RowPseudos o2RowLabelAdd o2RowReachable
  fnScheduleRowContract o2PassContract o1PassContract o2UnitShapeDefs
  o1ContractMakeSsaPtrOk makeSsaDefs o1ContractSueStep singleUseExpansionSupplySim
  singleUseExpansionDefs mmTransformSupply
  o2ScfgOpcodeAbsenceEarly o2ScfgOpcodeAbsenceMemMerge fmpStepBridge o1MakeSsaFormats ctxLookupAgreeHelpers
  venomInst venomWf venomPassSchedule venomPassDispatcher venomFnScheduleRunnerProps
  fmpStepContract fmpStepRestrictions fmpRestoreEraseProps list pair

Theorem o2_fmp_lowering_row_38:
  fn_pass_step rp (CFP_Simple VP_FmpLowering) observed s fn out /\
  o1_fn_shape_at ShapeO2 observed.cu_context fn /\ ir_supply_inst_ok s /\
  o2_fn_row 37 fn ==> o2_fn_row 38 out.fpo_function
Proof
  strip_tac >>
  `MEM (CFP_Simple VP_FmpLowering) o2_fn_passes` by simp[o2_fn_passes_def] >>
  drule_all_then assume_tac o2_walk_step_memtop_absent >>
  mp_tac (Q.SPECL [`37`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_FmpLowering`] o2_walk_first_repeat_facts) >>
  simp[o2_fn_passes_def] >> strip_tac >>
  drule_then strip_assume_tac fmp_fn_pass_step_result >>
  `fmp_lower_function_with_restores observed.cu_context s fn =
    SOME (out.fpo_function,out.fpo_supply)` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
  fs[o2_fn_row_def] >>
  drule_all_then strip_assume_tac o2_fmp_lowering_phi_input_facts >>
  drule_all_then assume_tac o2_fmp_lowering_all_reachable >>
  drule_then mp_tac o2_fmp_lowering_no_label_second_add >> simp[] >> strip_tac >>
  drule_then assume_tac fmp_lower_function_canonical_param_prefix >>
  simp[o2_fn_row_def] >> conj_tac >- first_assum ACCEPT_TAC >>
  irule fmp_lower_function_no_alloca >>
  goal_assum (drule_at Any) >> fs[EVERY_MEM, strip_dalloca_restores_insts, MEM_FILTER]
QED

Triviality o2_walk_make_ssa_shared:
  MEM k [1; 9; 38] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row k rp (CFP_Simple VP_MakeSSA)
Proof
  disch_tac >> simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac walk_step_input_shape >>
  `make_ssa_precondition fn` by
    (qpat_x_assum `MEM k [1; 9; 38]`
       (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o SIMP_RULE (srw_ss()) []) >>
     metis_tac[o2_fn_row_one_make_ssa_precondition, o2_make_ssa_input_precondition, MEM]) >>
  `walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
    icf_outputs_single_def {DALLOCA} out.fpo_function` by
    (match_mp_tac (Q.INST [`k` |-> `k`, `rp` |-> `rp`] o2_walk_cert_make_ssa) >> simp[]) >>
  drule_all walk_cert_structural >> strip_tac >>
  `MEM (CFP_Simple VP_MakeSSA) o2_fn_passes` by simp[o2_fn_passes_def] >>
  drule_all_then assume_tac o2_walk_step_memtop_absent >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, lookup_unique_function_member, ir_supply_covers_unit_member] >>
  `?t. make_ssa_current_fn s fn = (out.fpo_function,t)` by
    (Cases_on `make_ssa_current_fn s fn` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  `wf_ssa out.fpo_function` by
    (fs[o1_fn_shape_at_def] >> drule_all_then ACCEPT_TAC mssa_wf_ssa) >>
  mp_tac (Q.SPECL [`k`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_MakeSSA`] o2_walk_first_repeat_facts) >>
  impl_tac >- (simp[] >> fs[o2_fn_passes_def] >> gvs[]) >> strip_tac >>
  qpat_x_assum `MEM k [1; 9; 38]`
    (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o SIMP_RULE (srw_ss()) []) >>
  fs[o2_fn_row_def, Excl "isPREFIX"] >> rpt conj_tac >>
  FIRST [
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_make_ssa_no_late_params),
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_make_ssa_all_reachable),
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_make_ssa_pseudos_prefix),
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_make_ssa_canonical_param_prefix),
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] o2_make_ssa_no_label_second_add),
    drule_all_then ACCEPT_TAC (SPEC_ALL walk_cert_no_alloca_names),
    (mp_tac (Q.INST [`fn` |-> `fn`, `fn'` |-> `out.fpo_function`,
       `s` |-> `s`, `s'` |-> `t`, `P` |-> `\lbl opc. opc <> ALLOCA`]
       make_ssa_current_fn_opcodes) >>
     simp[fn_insts_def, fn_insts_EVERY_block] >> fs[fn_insts_def, fn_insts_EVERY_block] >> NO_TAC),
    fs[o1_fn_shape_at_def] >> drule_all_then ACCEPT_TAC make_ssa_current_fn_pre_fmp_syntax_ok]
QED

Theorem o2_walk_make_ssa_linear_steps:
  MEM k [1; 9; 38] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp k rp (CFP_Simple VP_MakeSSA)
Proof
  disch_tac >> irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_make_ssa_shared]
QED

Triviality o2_walk_mem_merge_shared:
  rows_step_contract_with_shape ShapeO2 o2_fn_row 42 rp (CFP_MemMerge F)
Proof
  simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac walk_step_input_shape >>
  drule_all o2_walk_cert_mem_merge_row_facts >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `?t. transform_function_supply s fn = (out.fpo_function,t)` by
    (Cases_on `transform_function_supply s fn` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  fs[o2_fn_row_def] >>
  rpt conj_tac >>
  FIRST [
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (Q.INST
      [`excluded` |-> `MEMTOP`] scfg_opcode_absence_mem_merge)),
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (Q.INST
      [`excluded` |-> `ALLOCA`] scfg_opcode_absence_mem_merge)),
    drule_all_then ACCEPT_TAC o2_mem_merge_pseudos_prefix,
    drule_all_then ACCEPT_TAC o2_mem_merge_canonical_param_prefix,
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] o2_mem_merge_no_label_second_add)]
QED

Theorem o2_walk_mem_merge_linear:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 42 rp (CFP_MemMerge F)
Proof
  irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_mem_merge_shared]
QED

Theorem o2_walk_mem_merge_table:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 42 rp (CFP_MemMerge F)
Proof
  irule o2_walk_step_djmp_tail >> simp[o2_walk_mem_merge_shared]
QED

Triviality o2_walk_single_use_shared:
  rows_step_contract_with_shape ShapeO2 o2_fn_row 57 rp (CFP_Simple VP_SingleUseExpansion)
Proof
  simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  drule_all o2_walk_cert_sue >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `?t. sue_expand_function_supply s fn = (out.fpo_function,t)` by
    (Cases_on `sue_expand_function_supply s fn` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, lookup_unique_function_member, ir_supply_covers_unit_member] >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  fs[o2_fn_row_def] >>
  rpt conj_tac >>
  FIRST [
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (Q.INST
      [`op` |-> `MEMTOP`] scfg_opcode_absence_sue)),
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) []
      (Q.INST [`P` |-> `\opc. opc <> ALLOCA`] sue_expand_function_supply_opcodes)),
    drule_all_then ACCEPT_TAC sue_expand_function_supply_wf_ssa,
    drule_all_then ACCEPT_TAC sue_expand_function_supply_pseudos_prefix]
QED

Theorem o2_walk_single_use_linear:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 57 rp
    (CFP_Simple VP_SingleUseExpansion)
Proof
  irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_single_use_shared]
QED

Theorem o2_walk_single_use_table:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 57 rp
    (CFP_Simple VP_SingleUseExpansion)
Proof
  irule o2_walk_step_djmp_tail >> simp[o2_walk_single_use_shared]
QED
