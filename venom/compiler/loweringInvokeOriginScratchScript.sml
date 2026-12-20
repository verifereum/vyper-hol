Theory loweringInvokeOriginScratch
Ancestors
  list rich_list compileUnit moduleLowering loweringShapeDefs
  venomInst venomExecSemantics callLayoutDefs functionInlinerContract
  functionInlinerDefs vyperTypeContract loweringInvokeIndexScratch loweringRunnerInsts o2WalkInputStatements venomWf
  compileEnv vyperAST alist

val lowering_succeeds = ``\deploy mods exps rp runtime_bc unit.
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit``;

val lower_vyper_unit_invoke_targets_internal = ``
  !deploy mods exps rp runtime_bc unit.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit ==>
    unit.cu_context.ctx_entry = SOME (if deploy then "__deploy" else "__entry") /\
    (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
       inst.inst_opcode = INVOKE ==>
       ?target args. inst.inst_operands = Label target :: args /\
         isPREFIX "internal " target /\ MEM target (ctx_fn_names unit.cu_context))``;

val invoke_targets_internal = ``\inst.
  inst.inst_opcode = INVOKE ==>
  ?target args. inst.inst_operands = Label target :: args /\
    isPREFIX "internal " target``;

val lowering_generators_invoke_targets_internal = ``
  (!selectors externals internals fallback dispatch buckets metadata dense entry_info entry.
    EVERY ^invoke_targets_internal (state_insts (SND (compile_generate_runtime
      selectors externals internals fallback dispatch buckets metadata dense
      entry_info (initial_compile_state entry))))) /\
  (!groups internals fallback entry.
    EVERY ^invoke_targets_internal (state_insts (SND (compile_generate_grouped_runtime
      groups internals fallback (initial_compile_state entry))))) /\
  (!has_ctor runtime_size imm_len args data_size internals ce body
     payable nonreentrant key transient entry.
    EVERY ^invoke_targets_internal (state_insts (SND (compile_generate_deploy
      has_ctor runtime_size imm_len args data_size internals ce body
      payable nonreentrant key transient (initial_compile_state entry)))))``;

val lower_vyper_unit_invoke_physical_arity = ``
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps ==>
    !fn inst nm args callee.
      MEM fn (reachable_ctx unit.cu_context).ctx_functions /\
      MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
      decode_invoke inst = SOME (nm,args) /\
      lookup_function nm (reachable_ctx unit.cu_context).ctx_functions = SOME callee ==>
      LENGTH (rotate_invoke_ops inst.inst_operands) =
      LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))``;

val lower_vyper_unit_invoke_return_origin = ``
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps ==>
    !caller inst nm args callee.
      MEM caller (reachable_ctx unit.cu_context).ctx_functions /\
      MEM inst (fn_insts caller) /\ inst.inst_opcode = INVOKE /\
      decode_invoke inst = SOME (nm,args) /\
      lookup_function nm (reachable_ctx unit.cu_context).ctx_functions = SOME callee ==>
      ?src tops vis mut nr raw name formals defaults ret body rc.
        ALOOKUP mods src = SOME tops /\
        MEM (FunctionDecl vis mut nr raw name formals defaults ret body) tops /\
        vis <> External /\ check_function_body_in_mode deploy vis /\
        function_live layouts addr mods (live_functions layouts addr mods) (src,name) /\
        nm = internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
          (nsid_to_string (src,name)) (MAP SND formals) deploy /\
        rc = returns_stack_count
          (\s. MAP (FST o SND) (get_struct_fields (make_struct_fields_map_mods mods) s)) ret /\
        LENGTH inst.inst_outputs = rc /\ IS_SOME (fn_retpc_param callee) /\
        EVERY (\r. raw_return_user_arity r = SOME rc) (fn_return_insts callee)``;

val _ =
  if List.all (List.null o free_vars)
       [lower_vyper_unit_invoke_targets_internal, lowering_generators_invoke_targets_internal,
        lower_vyper_unit_invoke_physical_arity, lower_vyper_unit_invoke_return_origin]
  then ()
  else raise Fail "Unexpected free variables in module-list INVOKE statements";

Theorem lowering_generators_invoke_targets_internal:
  ^lowering_generators_invoke_targets_internal
Proof
  BETA_TAC >>
  simp_tac bool_ss [lowering_runtime_generator_invokes_internal,
    lowering_grouped_generator_invokes_internal, lowering_deploy_generator_invokes_internal]
QED

fun lift_generator_invokes run runner generator =
  simp_tac bool_ss [Abbr `P`] >>
  qpat_assum run (fn eq =>
    match_mp_tac (BETA_RULE (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] runner) eq))) >>
  MATCH_ACCEPT_TAC (BETA_RULE generator);

Triviality lower_vyper_unit_invoke_prefix:
  ^lowering_succeeds deploy mods exps rp runtime_bc unit ==>
  EVERY (\fn. EVERY ^invoke_targets_internal (fn_insts fn)) unit.cu_context.ctx_functions
Proof
  BETA_TAC >> qabbrev_tac `P = ^invoke_targets_internal` >>
  Cases_on `deploy` >> simp[]
  >- (simp[lower_vyper_deploy_unit_mods_def] >> pairarg_tac >> simp[] >>
      pairarg_tac >> simp[bool_case_eq] >> strip_tac >>
      lift_generator_invokes `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _`
        run_deploy_lowering_every_inst lowering_deploy_generator_invokes_internal) >>
  simp[lower_vyper_runtime_unit_mods_def] >> pairarg_tac >> simp[bool_case_eq] >>
  strip_tac
  >- lift_generator_invokes `run_grouped_lowering _ _ _ _ _ = _`
       run_grouped_lowering_every_inst lowering_grouped_generator_invokes_internal >>
  lift_generator_invokes `run_lowering _ _ _ _ _ _ _ _ _ _ = _`
    run_lowering_every_inst lowering_runtime_generator_invokes_internal
QED

Theorem lower_vyper_unit_invoke_targets_internal:
  ^lower_vyper_unit_invoke_targets_internal
Proof
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  drule (BETA_RULE lowered_unit_entry_and_call_targets) >> strip_tac >>
  drule (BETA_RULE lower_vyper_unit_invoke_prefix) >>
  qpat_x_assum `wf_invoke_targets _` (assume_tac o PURE_REWRITE_RULE [wf_invoke_targets_def]) >>
  simp_tac bool_ss [EVERY_MEM] >>
  rpt strip_tac >> res_tac >> gvs[] >> metis_tac[]
QED

Theorem lower_vyper_unit_invoke_physical_arity:
  ^lower_vyper_unit_invoke_physical_arity
Proof
  rpt gen_tac >> BETA_TAC >> Cases_on `deploy` >> simp_tac bool_ss [] >> strip_tac
  >- (drule_all lower_vyper_deploy_module_invoke_arity >>
      simp_tac bool_ss []) >>
  drule_all lower_vyper_runtime_module_invoke_arity >>
  simp_tac bool_ss []
QED
