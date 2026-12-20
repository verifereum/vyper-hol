Theory o2LoweredWalkInput
Ancestors
  o2LoweredWalkShape o2WalkInputStatements o2WalkInputInvariant
  o2ForwardingWalkInput o2PassContract o1PassContract unitShapeDefs venomCompilerWf venomWf
  venomFnScheduleRunner venomInst fcgDefs fcgBridge irSupply
  compileUnit vyperCompiler vyperTypeContract loweringInvokeOriginScratch string list
  loweringParamPrefix paramLayout functionInlinerContract functionInlinerSiteShape
  cfgTransformProps cfgTransform venomFnInstsProofs ASCIInumbers
  loweringOutputFreshnessScratch loweringInvokeIndexScratch ctxLookupAgreeHelpers
  deployUnitProducers fcgPostorder cfgHelpers fmpAnalysisProps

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

Theorem o2_lowered_inline_entry_param_layout:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\ unit_wf unit ==>
  EVERY param_layout_ok (reachable_ctx unit.cu_context).ctx_functions /\
  (!caller inst callee args.
     MEM caller (reachable_ctx unit.cu_context).ctx_functions /\
     MEM inst (fn_insts caller) /\
     MEM callee (reachable_ctx unit.cu_context).ctx_functions /\
     inst.inst_opcode = INVOKE /\ inst.inst_operands = Label callee.fn_name :: args ==>
     LENGTH (rotate_invoke_ops inst.inst_operands) =
       LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)))
Proof
  strip_tac >> conj_tac
  >- (drule lower_vyper_unit_param_layout_ok >>
      simp[reachable_ctx_def, EVERY_MEM, MEM_FILTER]) >>
  rpt strip_tac >>
  `ctx_wf (reachable_ctx unit.cu_context)` by
    (irule reachable_ctx_wf_of_ctx_wf >>
     drule_all o2_lowered_walk_input >>
     simp[o1_ctx_shape_at_def]) >>
  `lookup_function callee.fn_name (reachable_ctx unit.cu_context).ctx_functions = SOME callee`
    by metis_tac[ctx_wf_lookup_function_self] >>
  `decode_invoke inst = SOME (callee.fn_name,args)`
    by simp[venomExecSemanticsTheory.decode_invoke_def] >>
  drule_all (BETA_RULE lower_vyper_unit_invoke_physical_arity) >> simp[]
QED

Triviality lowered_unit_context_ok:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
  lowering_context_ok unit.cu_context
Proof
  Cases_on `deploy` >> simp[]
  >- (simp[lower_vyper_deploy_unit_mods_def] >>
      pairarg_tac >> simp[] >> pairarg_tac >> simp[bool_case_eq] >>
      metis_tac[run_deploy_lowering_context_ok]) >>
  simp[lower_vyper_runtime_unit_mods_def] >> pairarg_tac >>
  simp[bool_case_eq] >>
  metis_tac[run_lowering_context_ok, run_grouped_lowering_context]
QED

Triviality lowered_inline_rank:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit ==>
  ?rank : string -> num.
    !caller callee. fn_directly_calls (reachable_ctx unit.cu_context) caller callee ==>
                    rank callee < rank caller
Proof
  strip_tac >>
  drule_all o2_lowered_walk_input >> strip_tac >>
  drule (BETA_RULE lowered_unit_entry_and_call_targets) >> strip_tac >>
  drule lowered_unit_context_ok >> strip_tac >>
  `ctx_wf unit.cu_context` by fs[walk_input_invariant_def] >>
  `reachable_fcg_acyclic unit.cu_context (fcg_analyze unit.cu_context)` by
    fs[lowering_context_ok_def] >>
  qabbrev_tac `entry = if deploy then "__deploy" else "__entry"` >>
  qexists_tac `\name. THE (list_index name (fcg_postorder (fcg_analyze unit.cu_context) entry))` >>
  simp[fn_directly_calls_scan, reachable_ctx_def] >>
  rpt strip_tac >>
  `MEM func unit.cu_context.ctx_functions /\ func.fn_name = caller /\
   fcg_is_reachable (fcg_analyze unit.cu_context) caller` by
    (drule_then assume_tac lookup_function_MEM >>
     drule_then assume_tac lookup_function_name >> gvs[MEM_FILTER]) >>
  `fn_directly_calls unit.cu_context caller callee` by
    (simp[fn_directly_calls_scan] >>
     metis_tac[ctx_wf_lookup_function_self]) >>
  mp_tac (Q.INST [`ctx` |-> `unit.cu_context`, `fcg` |-> `fcg_analyze unit.cu_context`]
    reachable_fcg_acyclic_direct_edge_rank) >> simp[] >>
  strip_tac >> simp[]
QED

(* The lowered_unit_var_names conclusion covers all operands of the
   packaged functions, including instructions in unreachable blocks. *)
Triviality no_inline_prefix_of_unit_var_names:
  EVERY (\v. ?n. v = "%" ++ toString n) (unit_ir_vars unit) ==>
  EVERY (\fn. EVERY (\v. ~isPREFIX "inl" v) (cfgTransform$fn_all_vars fn))
    (reachable_ctx unit.cu_context).ctx_functions
Proof
  simp[fn_all_vars_in, inst_vars_in_def, EVERY_MEM, reachable_ctx_def, MEM_FILTER] >>
  rpt strip_tac >>
  qpat_x_assum `!v. MEM v (unit_ir_vars unit) ==> _` (qspec_then `v` mp_tac) >>
  impl_tac
  >- (fs[MEM_unit_ir_vars, fn_insts_def, fn_insts_blocks_flat, MEM_FLAT,
         MEM_MAP, PULL_EXISTS, inst_ir_vars_def] >> metis_tac[]) >>
  strip_tac >> gvs[isPREFIX_THM]
QED

Triviality lowered_unit_param_single_writers:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
  EVERY (\fn.
    EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts fn)) = 1)
      (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) (fn_insts fn)))))
    (reachable_ctx unit.cu_context).ctx_functions
Proof
  `(if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    !func inst v.
      MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
      inst.inst_opcode <> ASSIGN /\ MEM v inst.inst_outputs ==>
      FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]` by
    (Cases_on `deploy` >> simp[] >> strip_tac
     >- (drule (BETA_RULE lowering_deploy_unique_nonassign_outputs) >> simp[]) >>
     drule (BETA_RULE lowering_runtime_unique_nonassign_outputs) >> simp[]) >>
  simp[EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS, MEM_FILTER, reachable_ctx_def] >>
  rpt strip_tac >>
  qpat_x_assum `_ ==> !func inst v. _` (mp_tac o UNDISCH) >>
  disch_then (qspecl_then [`fn`, `i`, `x`] mp_tac) >>
  simp[]
QED

Triviality lowered_unit_invoke_outputs_distinct:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\ exports_ok layouts addr mods exps /\
  unit_wf unit ==>
  EVERY (\fn. EVERY (\inst. inst.inst_opcode = INVOKE ==>
      ALL_DISTINCT inst.inst_outputs) (fn_insts fn))
    (reachable_ctx unit.cu_context).ctx_functions
Proof
  strip_tac >> drule_all o2_lowered_walk_input >> strip_tac >>
  `wf_invoke_targets (reachable_ctx unit.cu_context)` by
    (fs[walk_input_invariant_def, o1_ctx_shape_at_def, o1_fn_shape_at_def,
        wf_invoke_targets_def, fn_invoke_ok_def, EVERY_MEM] >> metis_tac[]) >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `wf_invoke_targets _` (strip_assume_tac o REWRITE_RULE [wf_invoke_targets_def]) >>
  first_x_assum drule_all >> strip_tac >>
  `?callee. lookup_function lbl (reachable_ctx unit.cu_context).ctx_functions =
            SOME callee` by metis_tac[ctx_fn_names_def, lookup_function_exists_for_name] >>
  `decode_invoke inst = SOME (lbl,rest)` by simp[venomExecSemanticsTheory.decode_invoke_def] >>
  drule_all lowering_module_invoke_outputs_distinct >> simp[]
QED
