Theory loweringInvokeOriginScratch
Ancestors
  list rich_list compileUnit moduleLowering loweringShapeDefs
  venomInst venomExecSemantics callLayoutDefs functionInlinerContract
  functionInlinerDefs vyperTypeContract loweringInvokeIndexScratch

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
    check_contract deploy layouts addr mods = SOME art ==>
    !fn inst nm args callee.
      MEM fn (reachable_ctx unit.cu_context).ctx_functions /\
      MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
      decode_invoke inst = SOME (nm,args) /\
      lookup_function nm (reachable_ctx unit.cu_context).ctx_functions = SOME callee ==>
      LENGTH (rotate_invoke_ops inst.inst_operands) =
      LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))``;

val _ =
  if List.all (List.null o free_vars)
       [lower_vyper_unit_invoke_targets_internal, lowering_generators_invoke_targets_internal,
        lower_vyper_unit_invoke_physical_arity]
  then ()
  else raise Fail "Unexpected free variables in module-list INVOKE statements";

Theorem lowering_generators_invoke_targets_internal:
  ^lowering_generators_invoke_targets_internal
Proof
  BETA_TAC >>
  simp_tac bool_ss [lowering_runtime_generator_invokes_internal,
    lowering_grouped_generator_invokes_internal, lowering_deploy_generator_invokes_internal]
QED
