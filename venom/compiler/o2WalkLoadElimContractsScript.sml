Theory o2WalkLoadElimContracts
Ancestors
  o2WalkFirstRepeat
  o2WalkLoadElim o2WalkLoadElimInstructions o2WalkCert o2WalkCertIntro
  o2WalkStepWrappers o2RowLoadElimSsa o2RowLoadElimLayout o2RowPreFmp
  o2FnRowCheck o2PassContract o1PassContract fnScheduleRowContract o2UnitShapeDefs
  venomPassSchedule venomPassDispatcher venomFnScheduleRunnerProps
  loadElimDefs fmpStepBridge fmpRestoreCheck fmpRestoreEraseProps unitLabelMapIdentity
  venomWfProps venomWf venomInst list pair

Triviality o2_load_elim_pre_fmp:
  MEM k [16; 25] /\ o2_fn_row k fn /\
  fn_pass_step rp (CFP_Simple VP_LoadElimination) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  pre_fmp_syntax_ok out.fpo_function
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\ first_block_no_phi fn /\
    opaque_use_ok fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `ssa_form fn /\ all_reachable fn /\ pre_fmp_syntax_ok fn` by
    fs[o2_fn_row_def, wf_ssa_def] >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member, lookup_unique_function_member] >>
  `out.fpo_function = FST (load_elim_function_supplied s fn)` by
    (Cases_on `load_elim_function_supplied s fn` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  mp_tac (Q.INST [`s` |-> `s`, `fn` |-> `fn`] walk_load_elim_instructions) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (qspec_then `out.fpo_function` mp_tac) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  irule pre_fmp_syntax_ok_intro >> rpt strip_tac >>
  `MEM i (fn_insts fn)` by
    (qpat_x_assum `MEM i (fn_insts (FST _))` mp_tac >>
     simp_tac bool_ss [fn_insts_MEM] >> rpt strip_tac >>
     qpat_x_assum `!b j. MEM b _ /\ MEM j _ ==> _`
       (drule_all_then (DISJ_CASES_THEN strip_assume_tac))
     >- (simp_tac bool_ss [fn_insts_MEM] >> metis_tac[]) >>
     qpat_x_assum `MEM i.inst_opcode [PHI; ASSIGN; NOP]` mp_tac >>
     qpat_x_assum `~pre_fmp_opcode i.inst_opcode` mp_tac >>
     simp[pre_fmp_opcode_def] >> rpt strip_tac >> gvs[]) >>
  `i.inst_opcode = SETFMP` by metis_tac[pre_fmp_syntax_ok_opcode] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >> simp[] >>
  rename1 `alloc.inst_opcode = DALLOCA` >> rename1 `alloc.inst_outputs = [v]` >>
  `MEM alloc (fn_insts fn)` by metis_tac[MEM_FILTER, MEM] >>
  `MEM alloc (fn_insts (FST (load_elim_function_supplied s fn)))` by
    (first_x_assum irule >> simp[]) >>
  qexists_tac `alloc` >> simp[] >> irule restore_def_from_ssa >> simp[]
QED

Triviality o2_walk_load_elim_shared:
  MEM k [16; 25; 43] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row k rp (CFP_Simple VP_LoadElimination)
Proof
  disch_tac >> simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  mp_tac (Q.SPECL [`k`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_LoadElimination`] o2_walk_first_repeat_facts) >>
  impl_tac >- (simp[] >> fs[o2_fn_passes_def] >> gvs[]) >> strip_tac >>
  drule_all o2_walk_cert_load_elim >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  drule_all (SPEC_ALL o2_load_elim_wf_ssa_and_reachability) >> strip_tac >>
  drule_all (SPEC_ALL o2_load_elim_no_label_second_add) >> simp[] >> strip_tac >>
  `MEM (CFP_Simple VP_LoadElimination) o2_fn_passes` by simp[o2_fn_passes_def] >>
  drule_all_then assume_tac o2_walk_step_memtop_absent >>
  qpat_x_assum `MEM k [16; 25; 43]`
    (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o SIMP_RULE (srw_ss()) []) >>
  simp[o2_fn_row_def] >>
  fs[] >>
  metis_tac[o2_load_elim_pre_fmp, o2_load_elim_pseudos_prefix,
    o2_load_elim_canonical_and_no_alloca, MEM]
QED

Theorem o2_walk_load_elim_linear_steps:
  MEM k [16; 25; 43] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp k rp (CFP_Simple VP_LoadElimination)
Proof
  strip_tac >> irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_load_elim_shared]
QED

Theorem o2_walk_load_elim_table_step:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 43 rp (CFP_Simple VP_LoadElimination)
Proof
  irule o2_walk_step_djmp_tail >> simp[o2_walk_load_elim_shared]
QED
