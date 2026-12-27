Theory o2LoweredWalkInput
Ancestors
  o2LoweredWalkFacts o2LoweredWalkShape o2WalkInputStatements o2WalkInputInvariant
  o2ForwardingWalkInput o2PassContract o1PassContract unitShapeDefs venomCompilerWf venomWf
  venomFnScheduleRunner venomInst fcgDefs fcgBridge irSupply
  compileUnit vyperCompiler vyperTypeContract loweringInvokeOrigin string list
  loweringParamPrefix paramLayout functionInlinerContract functionInlinerSiteShape
  cfgTransformProps cfgTransform venomFnInstsProofs ASCIInumbers
  loweringOutputFreshness loweringInvokeIndex ctxLookupAgreeHelpers
  deployUnitProducers fcgPostorder cfgHelpers fmpAnalysisProps
  loweringLabelNamespace o2LoweredNames integer_word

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

Triviality o2_lowered_inline_return_arity:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\ unit_wf unit ==>
  !caller inst callee args.
    MEM caller (reachable_ctx unit.cu_context).ctx_functions /\
    MEM inst (fn_insts caller) /\
    MEM callee (reachable_ctx unit.cu_context).ctx_functions /\
    inst.inst_opcode = INVOKE /\ inst.inst_operands = Label callee.fn_name :: args ==>
    IS_SOME (fn_retpc_param callee) /\
    EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
      (fn_return_insts callee)
Proof
  strip_tac >>
  `ctx_wf (reachable_ctx unit.cu_context)` by
    (irule reachable_ctx_wf_of_ctx_wf >>
     drule_all o2_lowered_walk_input >>
     simp[o1_ctx_shape_at_def]) >>
  rpt gen_tac >> strip_tac >>
  `lookup_function callee.fn_name (reachable_ctx unit.cu_context).ctx_functions = SOME callee`
    by metis_tac[ctx_wf_lookup_function_self] >>
  `decode_invoke inst = SOME (callee.fn_name,args)`
    by simp[venomExecSemanticsTheory.decode_invoke_def] >>
  drule_all (BETA_RULE lower_vyper_unit_invoke_return_origin) >> strip_tac >> gvs[]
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
  EVERY (\v. ?n. v = "%" ++ integer_word$toString n) (unit_ir_vars unit) ==>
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

val inline_support =
  let
    val (premises, _) = dest_imp (snd (strip_forall (concl o2_inline_input_shape)))
  in
    mk_abs (``unit:compilation_unit``, List.nth (strip_conj premises, 1))
  end

Theorem o2_lowered_inline_support_from_disjoint_invokes:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\ unit_wf unit /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode = INVOKE ==>
      EVERY (\op. !v. op = Var v ==> ~MEM v inst.inst_outputs)
        (TL inst.inst_operands)) (fn_insts fn))
    (reachable_ctx unit.cu_context).ctx_functions ==>
  ^inline_support unit /\
  EVERY (\inst. inst.inst_opcode <> PHI)
    (FLAT (MAP fn_insts unit.cu_context.ctx_functions))
Proof
  BETA_TAC >> strip_tac >>
  drule_all o2_lowered_inline_entry_param_layout >> strip_tac >>
  mp_tac o2_lowered_inline_return_arity >> asm_rewrite_tac [] >> strip_tac >>
  mp_tac lowered_inline_rank >> asm_rewrite_tac [] >> strip_tac >>
  drule lowered_unit_param_single_writers >> strip_tac >>
  drule_all lowered_unit_invoke_outputs_distinct >> strip_tac >>
  drule_all o2_lowered_walk_shapes >> strip_tac >>
  asm_rewrite_tac [] >> rpt conj_tac
  >- (Cases_on `deploy` >> fs[Excl "isPREFIX", Excl "isPREFIX_def", Excl "isPREFIX_THM"]
      >- (drule (BETA_RULE lowered_deploy_label_namespace) >> simp_tac bool_ss [])
      >> drule (BETA_RULE lowered_runtime_label_namespace) >> simp_tac bool_ss [])
  >- (irule no_inline_prefix_of_unit_var_names >>
      drule (BETA_RULE (SPEC_ALL lowered_unit_var_names)) >> simp_tac bool_ss [])
  >- (fs[EVERY_MEM] >> metis_tac[])
  >- (qexists_tac `rank` >> first_assum ACCEPT_TAC)
  >- (fs[o1_source_unit_ok_def, EVERY_FLAT, EVERY_MAP, EVERY_MEM] >>
      rpt strip_tac >>
      qpat_assum `!fn. MEM fn unit.cu_context.ctx_functions ==>
        !inst. MEM inst (fn_insts fn) ==> raw_opcode_ok _ \/ _`
        (drule_all_then mp_tac) >>
      fs[raw_opcode_ok_def])
QED
