Theory dispatchEntryRelations
Ancestors entryRegistrationParameters dispatchFrameDefs allocaFrontierRoom allocaSiteResource compileAllocaProvenance
  decoderOriginAllocationFrame fragGasPathFrameMem
  memSafeRun unitTransformDefs codegenRel venomInstProofs
  fragGasOriginPtr fragGasOrigin fragGasSeqPtr fragGasSeqMem instMemFrontier ptrSafetyTransport decoderNavigationPtr decoderMemberPrefixPtr
  sourceOwnedCoherentPtr sourceOwnedComplexPtr sourceOwnedArrayConstructorPtr decoderArrayInitPtr abiDecoderValidArray[qualified] actualDecoderAllocationPtr
  acceptedContextPhi sourceWordDecoderPtr sourceBytesRepresentation
  sourceEncodingWindows sourceEncodingLayout sourcePrimitiveMemberPtr sourcePrimitiveReentryPtr canonicalMemberTraversalPtr sourceRecursiveComplexPtr
  entryStateRel entryArgPtrs entryLocals registrationGuardPtr
  entryDecodePlanProps entryDecodeProps bodySimEntry actualRegistrationCode
  vyperCompiler moduleLoweringProps exprLoweringProps vyperInterpreter
  vyperContext venomExecSemantics venomState compileEnv loweringStateRelDefs supportedProgram
  fragExec venomInst ptrDiscipline ptrSafeRun vyperLoweringCorrect
  bodyPtrDefs moduleLowering venomWf
  list rich_list selectorDispatch byte contractABI vyperABIRoundtrip
  valueEncoding valueEncodingDefs entryDispatchProps ctorDeployInitcode abiCallerBuiltinInput compileVyper
  ctorDeployMemoryFrontier registrationSizeAdmissibility argumentRegistrationOpen
  sourceEntrySelection entryReachBodyFmp entryValueRevertPtr

Theorem registration_indexed_locals_ghost:
  bind_arguments tenv args vals = SOME env /\
  ALL_DISTINCT (MAP FST args) /\
  LIST_REL (\ty tv. evaluate_type tenv ty = SOME tv) (MAP SND args) tvs /\
  es.scopes = [env] /\
  (!j. j < LENGTH args ==> ?q p n.
    FLOOKUP cenv.ce_vars (FST (EL j args)) = SOME (PtrVar (Var q) n) /\
    lookup_var q s = SOME (n2w p) /\ p < dimword (:256) /\
    ptr_covers G tn q s n /\
    (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
      val_in_memory (EL j tvs) (EL j vals) p mem)) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
    op_taint tn (Var x) = {}) /\
  tn.t_stor = {} /\ tn.t_trans = {} /\ tn.t_imm = {} ==>
  ghost_inv H NONE cenv cx es G tn s
Proof
  strip_tac >>
  simp[bodyPtrDefsTheory.ghost_inv_def, bodyPtrDefsTheory.return_buf_ptr_def,
       bodyPtrDefsTheory.stor_taint_ok_def] >>
  rpt gen_tac >> strip_tac >>
  `FLOOKUP env name = SOME entry` by
    gvs[vyperStateTheory.lookup_scopes_def, AllCaseEqs()] >>
  drule_all vyperTypeBindArgumentsTheory.bind_arguments_scope_lookup >> strip_tac >>
  `?j. j < LENGTH args /\ EL j args = (name,typ)` by metis_tac[MEM_EL] >>
  drule_all bind_arguments_lookup_index >> strip_tac >>
  qpat_assum `LIST_REL (\ty tv. evaluate_type _ ty = SOME tv) _ _`
    (mp_tac o SRULE [LIST_REL_EL_EQN]) >> strip_tac >>
  `evaluate_type tenv (SND (EL j args)) = SOME (EL j tvs)` by
    metis_tac[EL_MAP] >>
  qpat_x_assum `!j. j < LENGTH args ==> ?q p n. _`
    (qspec_then `j` mp_tac) >> simp[] >> strip_tac >>
  gvs[]
QED

Theorem registration_actual_endpoint_relations_from_prefix_at:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  supported_program tops /\ source_typing_ok tops am tx /\
  source_deployment_rel tops am tx /\
  initial_venom_state_rel tops am tx vs /\
  lookup_function NONE tx.function_name External tops = SOME (mut,nr,args,[],ret,fbody) /\
  bind_arguments (type_env tops) args tx.args = SOME env /\
  send_call_value mut (initial_evaluation_context am.sources am.layouts tx NONE)
    (initial_state am [env] with <|outcomes := SOME vs.vs_outcomes; requests := []|>) =
    (INL (),es0) /\
  lookup_function "__entry" unit.cu_context.ctx_functions = SOME efn /\
  set_external_package_target rpolicy.rpol_target
    (package_external_fn tops T (K global_nonreentrant_slot)
      (mut,nr,lookup_raw_return_or_F (NONE:num option) tx.function_name External tops,
       tx.function_name,args,[],ret,fbody)) =
    (lbl,cenv0,pos_args,mincd,pay,nr,key,ut',iv,fbody,rt) /\
  compile_register_positional_args cenv0 pos_args 4 st = (cenv,sa) /\
  dispatch_entry_frame lo (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>) s1 /\
  fmp_room unit.cu_context efn s0 /\
  LIST_REL (\ty tv. evaluate_type (type_env tops) ty = SOME tv) (MAP SND args) tvs /\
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
    (initial_evaluation_context am.sources am.layouts tx NONE) es0 s0 /\
  ghost_inv H NONE cenv (initial_evaluation_context am.sources am.layouts tx NONE)
    es0 G0 tn0 s0
Proof
  strip_tac >>
  conj_tac >- suspend "actual_stmt" >>
  `ALL_DISTINCT (MAP FST args)` by
    (drule_all registration_source_parameter_inputs_nr >> simp[]) >>
  `es0.scopes = [env]` by
    (drule send_call_value_accounts >> simp[initial_state_def]) >>
  irule registration_indexed_locals_ghost >>
  conj_tac >- (drule_all_then assume_tac registration_external_return_pc >> simp[]) >>
  simp[] >>
  qexistsl_tac [`args`, `type_env tops`, `tvs`, `tx.args`] >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `!j. j < LENGTH args ==> ?aid q p n. _`
    (qspec_then `j` mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`q`, `p`, `n`] >> simp[] >>
  `p + n <= s0.vs_alloca_next` by
    metis_tac[venomMemDefsTheory.alloca_inv_def,
      venomMemDefsTheory.alloca_next_valid_def] >>
  `unit_alloca_budget unit.cu_context < dimword (:256)` by
    (drule lower_vyper_runtime_unit_context_entry >> metis_tac[lowering_context_ok_alloca_budget]) >>
  qpat_x_assum `alloca_frontier_inv _ _ _ s0` mp_tac >>
  simp[allocaFrontierBoundTheory.alloca_frontier_inv_def] >> decide_tac
QED

Resume registration_actual_endpoint_relations_from_prefix_at[actual_stmt]:
  `cenv0.ce_modules = [(NONE,tops)] /\ cenv0.ce_module = NONE /\
   ~cenv0.ce_is_ctor /\ cenv0.ce_imm_alloca = NONE /\
   cenv0.ce_module_vars = add_immutable_locations
     (get_struct_fields (make_struct_fields_map tops)) tops 0
     (add_module_var_locations tops FEMPTY)` by
    (qpat_x_assum `set_external_package_target _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[package_external_fn_def, set_external_package_target_def] >> strip_tac >>
     gvs[update_cenv_nonreentrant_def] >>
     rw[update_cenv_ret_abi_def, build_compile_env_def] >>
     rpt (pairarg_tac >> gvs[])) >>
  `cenv.ce_modules = [(NONE,tops)] /\ cenv.ce_module = NONE /\
   ~cenv.ce_is_ctor /\ cenv.ce_imm_alloca = NONE /\
   cenv.ce_module_vars = cenv0.ce_module_vars` by
    (qpat_assum `cenv = cenv0 with ce_vars := cenv.ce_vars`
      (fn th => pure_once_rewrite_tac[th]) >> simp[]) >>
  `unit_alloca_budget unit.cu_context < dimword (:256)` by
    (drule lower_vyper_runtime_unit_context_entry >> metis_tac[lowering_context_ok_alloca_budget]) >>
  `alloca_room unit.cu_context efn s0` by
    (drule_all registration_frontier_alloca_room >> simp[]) >>
  irule stateRelProjTheory.stmt_state_rel_intro >>
  simp[immutable_alloca_sep_def, immutable_decl_sep_def, immutable_base_zero_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  suspend "actual_state"
QED

Resume registration_actual_endpoint_relations_from_prefix_at[actual_state]:
  `supported_declaration_headers tops` by fs[supported_program_def] >>
  drule source_typing_ok_vtype_keys_distinct >> strip_tac >>
  `storage_vars_rel cenv (initial_evaluation_context am.sources am.layouts tx NONE) /\
   transient_vars_rel cenv (initial_evaluation_context am.sources am.layouts tx NONE)` by
    (irule entry_storage_vars_rel_immutable >> simp[initial_evaluation_context_def] >>
     qexistsl_tac [`am`, `tops`, `tx`] >> simp[]) >>
  `immutable_section_layout cenv tops` by
    (qspecl_then [`tops`, `External`, `mut`, `tx.function_name`, `args`, `ret`,
       `fbody`, `F`] mp_tac
       immutableLocationPropsTheory.immutable_build_compile_env_layout >>
     qpat_x_assum `cenv.ce_module_vars = cenv0.ce_module_vars` mp_tac >>
     qpat_x_assum `cenv0.ce_module_vars = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[immutableRelationTheory.immutable_section_layout_def,
       build_compile_env_def] >> rpt (pairarg_tac >> gvs[])) >>
  qpat_x_assum `dispatch_entry_frame lo _ s1` mp_tac >>
  simp[dispatch_entry_frame_def, venom_state_component_equality] >> strip_tac >>
  drule send_call_value_accounts >> strip_tac >>
  `immutables_rel cenv tx.target NONE F es0 s0` by
    (irule immutableSectionRelTheory.immutables_section_rel_runtime_fallback >>
     qexistsl_tac [`vs.vs_data_section`, `tops`] >>
     gvs[initial_venom_state_rel_def, initial_state_def,
         e2eDefsTheory.account_immutables_def, initial_evaluation_context_def]) >>
  gvs[initial_venom_state_rel_def, venom_env_rel_def, state_rel_def,
      initial_state_def, initial_evaluation_context_def] >>
  `s0.vs_call_ctx.cc_address = tx.target` by fs[call_ctx_rel_def] >>
  simp[storage_rel_def, transient_rel_def, contract_storage_def,
       contract_transient_def, logs_rel_def, accounts_rel_def,
       accounts_agree_def, transient_agree_def]
QED

Finalise registration_actual_endpoint_relations_from_prefix_at
