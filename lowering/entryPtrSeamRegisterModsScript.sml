Theory entryPtrSeamRegisterMods
Ancestors dispatchEntryRelationsMods
  entryModuleLocations entryPtrSeamRegister e2eModsDefs e2eDefs
  compileUnit compileVyper compileEnv constSubstMods
  vyperCompiler vyperLoweringCorrect exprLoweringProps loweringStateRelDefs
  entryStateRel allocaFrontierRoom allocaFrontierBound[qualified]
  moduleLowering moduleLoweringProps bodyPtrDefs bodyInvSplit
  vyperInterpreter vyperContext vyperState vyperAST vyperTypeContract
  vyperTypeContractContext vyperTypeContractGetter supportedProgram supportedDecls
  venomInst venomState venomMemDefs[qualified] fragExec
  list alist pair finite_map words

Theorem linked_registration_endpoint_from_frame:
  immutable_section_layout_mods mods cenv /\
  storage_vars_rel cenv (initial_evaluation_context am.sources am.layouts tx src) /\
  transient_vars_rel cenv (initial_evaluation_context am.sources am.layouts tx src) /\
  ALL_DISTINCT (MAP FST args) /\
  unit_alloca_budget ctx < 2 ** 254 /\
  ~cenv.ce_is_ctor /\ cenv.ce_imm_alloca = NONE /\ cenv.ce_return_pc = NONE /\
  vs.vs_accounts = accounts_after_transfer tx am.accounts /\
  vs.vs_transient = am.tStorage /\ am.logs = [] /\ vs.vs_logs = [] /\
  venom_env_rel tx vs /\ vs.vs_requests = [] /\
  vs.vs_pending_deletions = am.pending_deletions /\
  immutables_section_rel_mods mods (account_immutables am tx.target)
    vs.vs_data_section /\
  bind_arguments (type_env_all_modules mods) args vals = SOME env /\
  send_call_value mut (initial_evaluation_context am.sources am.layouts tx src)
    (initial_state am [env] with <|outcomes := SOME vs.vs_outcomes; requests := []|>) =
    (INL (),es0) /\
  vars_pc_only (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>) s1 /\
  fmp_room ctx efn s0 /\
  LIST_REL (\ty tv. evaluate_type (type_env_all_modules mods) ty = SOME tv)
    (MAP SND args) tvs /\
  local_ptrs_rel efn cenv [env] s0 /\
  (!j. j < LENGTH args ==> ?aid q p n.
    FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
    FLOOKUP cenv.ce_vars (FST (EL j args)) = SOME (PtrVar (Var q) n) /\
    lookup_var q s0 = SOME (n2w p) /\ ptr_covers G0 tn0 q s0 n /\
    (!mem. mem_agree_outside tn0.t_mem s0.vs_memory mem ==>
      val_in_memory (EL j tvs) (EL j vals) p mem)) /\
  alloca_inv s0 /\ alloca_frontier_inv ctx efn site s0 /\
  tn0.t_stor = {} /\ tn0.t_trans = {} /\ tn0.t_imm = {} /\
  s0.vs_call_ctx = s1.vs_call_ctx /\ s0.vs_accounts = s1.vs_accounts /\
  s0.vs_transient = s1.vs_transient /\ s0.vs_logs = s1.vs_logs /\
  s0.vs_outcomes = s1.vs_outcomes /\ s0.vs_requests = s1.vs_requests /\
  s0.vs_pending_deletions = s1.vs_pending_deletions /\ s0.vs_tx_ctx = s1.vs_tx_ctx /\
  s0.vs_block_ctx = s1.vs_block_ctx /\ s0.vs_data_section = s1.vs_data_section /\
  s0.vs_code = s1.vs_code /\
  (!inst w b n. MEM inst (fn_insts efn) /\ inst.inst_opcode = ALLOCA /\
    inst.inst_operands = [Lit w] /\
    FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,n) ==> n = w2n w) ==>
  stmt_state_rel H ctx efn cenv
    (initial_evaluation_context am.sources am.layouts tx src) es0 s0 /\
  ghost_inv H NONE cenv (initial_evaluation_context am.sources am.layouts tx src)
    es0 G0 tn0 s0
Proof
  strip_tac >> fs[vars_pc_only_def, venom_state_component_equality] >>
  mp_tac (SPEC_ALL linked_registration_endpoint_from_fields) >>
  asm_simp_tac bool_ss [] >> disch_then irule >>
  asm_simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC
QED

Theorem registration_actual_endpoint_relations_from_prefix_mods:
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit /\
  source_typing_ok_mods mods exps am tx /\
  source_deployment_rel_mods mods exps am tx /\
  value_transfer_ok tx am.accounts /\
  vs.vs_accounts = accounts_after_transfer tx am.accounts /\
  vs.vs_transient = am.tStorage /\ am.logs = [] /\ vs.vs_logs = [] /\
  venom_env_rel tx vs /\ vs.vs_requests = [] /\
  vs.vs_pending_deletions = am.pending_deletions /\
  immutables_section_rel_mods mods (account_immutables am tx.target)
    vs.vs_data_section /\
  src = ALOOKUP exps tx.function_name /\ ALOOKUP mods src = SOME tops /\
  vyperInterpreter$lookup_function src tx.function_name External tops =
    SOME (mut,nr,args,[],ret,fbody) /\
  bind_arguments (type_env_all_modules mods) args tx.args = SOME env /\
  send_call_value mut (initial_evaluation_context am.sources am.layouts tx src)
    (initial_state am [env] with <|outcomes := SOME vs.vs_outcomes; requests := []|>) =
    (INL (),es0) /\
  lookup_function "__entry" unit.cu_context.ctx_functions = SOME efn /\
  set_external_package_target rpolicy.rpol_target
    (package_external_fn_unit mods T (K global_nonreentrant_slot)
      (src, subst_consts_fn_mods (consts_env_mods mods)
        (mut,nr,lookup_raw_return_or_F src tx.function_name External tops,
         tx.function_name,args,[],ret,fbody))) =
    (lbl,cenv0,pos_args,mincd,pay,nr,key,ut',iv,lowered_body,rt) /\
  compile_register_positional_args cenv0 pos_args 4 st = (cenv,sa) /\
  vars_pc_only (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>) s1 /\
  fmp_room unit.cu_context efn s0 /\
  LIST_REL (\ty tv. evaluate_type (type_env_all_modules mods) ty = SOME tv)
    (MAP SND args) tvs /\
  local_ptrs_rel efn cenv [env] s0 /\
  (!j. j < LENGTH args ==> ?aid q p n.
    FLOOKUP s0.vs_allocas aid = SOME (p,n) /\
    FLOOKUP cenv.ce_vars (FST (EL j args)) = SOME (PtrVar (Var q) n) /\
    lookup_var q s0 = SOME (n2w p) /\ ptr_covers G0 tn0 q s0 n /\
    (!mem. mem_agree_outside tn0.t_mem s0.vs_memory mem ==>
      val_in_memory (EL j tvs) (EL j tx.args) p mem)) /\
  cenv = cenv0 with ce_vars := cenv.ce_vars /\
  alloca_inv s0 /\ alloca_frontier_inv unit.cu_context efn site s0 /\
  tn0.t_stor = {} /\ tn0.t_trans = {} /\ tn0.t_imm = {} /\
  s0.vs_call_ctx = s1.vs_call_ctx /\ s0.vs_accounts = s1.vs_accounts /\
  s0.vs_transient = s1.vs_transient /\ s0.vs_logs = s1.vs_logs /\
  s0.vs_outcomes = s1.vs_outcomes /\ s0.vs_requests = s1.vs_requests /\
  s0.vs_pending_deletions = s1.vs_pending_deletions /\ s0.vs_tx_ctx = s1.vs_tx_ctx /\
  s0.vs_block_ctx = s1.vs_block_ctx /\ s0.vs_data_section = s1.vs_data_section /\
  s0.vs_code = s1.vs_code /\
  (!inst w b n. MEM inst (fn_insts efn) /\ inst.inst_opcode = ALLOCA /\
    inst.inst_operands = [Lit w] /\
    FLOOKUP s0.vs_allocas inst.inst_id = SOME (b,n) ==> n = w2n w) ==>
  stmt_state_rel H unit.cu_context efn cenv
    (initial_evaluation_context am.sources am.layouts tx src) es0 s0 /\
  ghost_inv H NONE cenv (initial_evaluation_context am.sources am.layouts tx src)
    es0 G0 tn0 s0
Proof
  strip_tac >>
  qpat_x_assum `vars_pc_only _ s1`
    (strip_assume_tac o SIMP_RULE (srw_ss())
       [vars_pc_only_def, venom_state_component_equality]) >>
  mp_tac (SPEC_ALL registration_actual_endpoint_relations_from_fields_mods) >>
  asm_simp_tac bool_ss [] >> disch_then irule >> first_assum ACCEPT_TAC
QED
