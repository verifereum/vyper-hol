Theory o2LoweredWalkInput
Ancestors
  o2LoweredWalkShape o2WalkInputStatements o2WalkInputInvariant
  o2ForwardingWalkInput o2PassContract unitShapeDefs venomCompilerWf
  venomFnScheduleRunner venomInst fcgDefs fcgBridge irSupply
  compileUnit vyperCompiler vyperTypeContract loweringInvokeOriginScratch string list

val invoke_origin = ``\(unit : compilation_unit).
  unit.cu_context.ctx_entry = SOME (if deploy then "__deploy" else "__entry") /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
     inst.inst_opcode = INVOKE ==>
     ?target args. inst.inst_operands = Label target :: args /\
       isPREFIX "internal " target /\ MEM target (ctx_fn_names unit.cu_context))``

Theorem lowered_no_invoke_of_entry_from_origin:
  ^invoke_origin unit ==>
  !entry. unit.cu_context.ctx_entry = SOME entry ==>
    ~MEM entry (unit_invoke_targets unit)
Proof
  BETA_TAC >> strip_tac >> gen_tac >> strip_tac >> CCONTR_TAC >>
  qpat_x_assum `~~MEM entry (unit_invoke_targets unit)`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [unit_invoke_targets_def, MEM_FLAT, MEM_MAP, PULL_EXISTS,
       fn_invoke_targets_def, fcg_scan_function_def, mem_get_invoke_targets]) >>
  `isPREFIX "internal " entry` by
    (qpat_x_assum `!fn inst. _ ==> _` drule_all >> simp[]) >>
  Cases_on `deploy` >> gvs[isPREFIX_THM]
QED

Triviality o2_lowered_walk_input_linear_from_invoke_origin:
  rp.rpol_frontend_dispatch = Linear /\
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit /\
  ^invoke_origin unit ==>
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  unit_fmp_unsealed unit /\ o1_ctx_shape_at ShapeO2 unit.cu_context /\
  walk_input_invariant unit (init_ir_supply unit)
Proof
  BETA_TAC >> strip_tac >> drule_all o2_lowered_walk_shapes >> strip_tac >>
  drule_all (BETA_RULE lowered_linear_data_facts) >> strip_tac >>
  `!entry. unit.cu_context.ctx_entry = SOME entry ==>
    ~MEM entry (unit_invoke_targets unit)` by
    (mp_tac (BETA_RULE (Q.INST [`deploy` |-> `deploy`, `unit` |-> `unit`]
       lowered_no_invoke_of_entry_from_origin)) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     REWRITE_TAC []) >>
  simp[walk_input_invariant_def, init_ir_supply_inst_ok, o2_ctx_shape_reachable,
       Excl "MEM_unit_data_label_refs"] >>
  conj_tac
  >- fs[o1_ctx_shape_at_def] >>
  conj_tac
  >- fs[unit_wf_def] >>
  fs[o1_source_unit_ok_def, unit_shape_ok_def, fn_shape_ok_def,
     inst_shape_ok_def, EVERY_MEM] >> metis_tac[]
QED

Theorem o2_lowered_walk_input_linear:
  rp.rpol_frontend_dispatch = Linear /\
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit ==>
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  unit_fmp_unsealed unit /\ o1_ctx_shape_at ShapeO2 unit.cu_context /\
  walk_input_invariant unit (init_ir_supply unit)
Proof
  strip_tac >> drule (BETA_RULE (SPEC_ALL lower_vyper_unit_invoke_targets_internal)) >>
  strip_tac >> mp_tac (BETA_RULE o2_lowered_walk_input_linear_from_invoke_origin) >>
  asm_rewrite_tac []
QED

Theorem o2_lowered_walk_input:
  !deploy mods exps rp runtime_bc unit layouts addr art.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\ unit_wf unit ==>
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    unit_fmp_unsealed unit /\ o1_ctx_shape_at ShapeO2 unit.cu_context /\
    walk_input_invariant unit (init_ir_supply unit)
Proof
  rpt gen_tac >> strip_tac >>
  `rp.rpol_frontend_dispatch = Linear` by
    (qpat_x_assum `(if deploy then _ else _) = SOME unit` mp_tac >>
     Cases_on `deploy` >> simp[]
     >- (simp[lower_vyper_deploy_unit_mods_def, AllCaseEqs()] >> strip_tac >>
         rpt (pairarg_tac >> gvs[]) >>
         gvs[run_deploy_lowering_def, AllCaseEqs(), lowering_policy_ok_def]) >>
     simp[lower_vyper_runtime_unit_mods_def, AllCaseEqs()] >> strip_tac >>
     rpt (pairarg_tac >> gvs[]) >>
     gvs[run_lowering_def, run_grouped_lowering_def, AllCaseEqs(),
         lowering_policy_ok_def]) >>
  mp_tac o2_lowered_walk_input_linear >> asm_rewrite_tac []
QED
