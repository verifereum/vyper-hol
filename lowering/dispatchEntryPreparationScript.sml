Theory dispatchEntryPreparation
Ancestors
  dispatchedSelectedFacts dispatchedSelectedPrefix externalEntryJoint
  dispatchEntryResources constSubst supportedDecls supportedProgram vyperTypeABI
  transfer words list rich_list entryStateRel vyperLoweringCorrect entryRejectCode
  defaultDispatchFacts dispatchedSignatureArgs entryDispatchProps entryRegistrationParameters
  calldataSourceSize moduleLowering compileEnv selectorDispatch compileVyper
  entryExternalParameterAdmissibility

Theorem selection_type_list_unique[local]:
  OPT_MMAP f tys = SOME tvs /\
  LIST_REL (\ty tv. f ty = SOME tv) tys us ==> us = tvs
Proof
  strip_tac >> drule OPT_MMAP_LIST_REL >> strip_tac >>
  `right_unique (LIST_REL (\ty tv. f ty = SOME tv))` by
    (irule LIST_REL_right_unique >> simp[right_unique_def] >> metis_tac[optionTheory.SOME_11]) >>
  fs[right_unique_def] >> metis_tac[]
QED

(* The selector route supplies the package, the entry state, and its allocation
   debit. Preparing the same decoder does not depend on how the hit was reached. *)
Theorem dispatched_selected_registration_preparation_nr_at:
  lowering_context_ok unit.cu_context /\ unit.cu_context.ctx_entry = SOME "__entry" /\
  venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME efn /\
  supported_program tops /\ source_typing_ok tops am tx /\
  initial_venom_state_rel tops am tx vs /\
  vyperInterpreter$lookup_function NONE tx.function_name External tops =
    SOME (mut,nr,args,[],ret,fbody) /\
  bind_arguments (type_env tops) args tx.args = SOME env /\
  set_external_package_target rpolicy.rpol_target
    (package_external_fn tops T (K global_nonreentrant_slot)
       (subst_consts_fn (module_consts_env tops [])
         (mut,nr,lookup_raw_return_or_F (NONE:num option)
           tx.function_name External tops,tx.function_name,args,([]:expr list),ret,fbody))) =
    (lbl,cenv0,pos_args,min_cds,is_payable,nr,nkey,ut',iv,
      subst_consts_stmts (module_consts_env tops []) fbody,rt) /\
  fn_allocs_ok tops
    (mut,nr,lookup_raw_return_or_F (NONE:num option) tx.function_name External tops,
      tx.function_name,args,([]:expr list),ret,subst_consts_stmts (module_consts_env tops []) fbody) /\
  dispatch_entry_frame lo
    (vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry"; vs_inst_idx := 0|>) s1 /\
  lo + remaining_alloca_budget (fn_insts efn) s1 <= unit_alloca_frame unit.cu_context /\
  FIND (\(name,tys). abi_method_id (type_env tops) name tys =
    cd_selector vs.vs_call_ctx.cc_calldata) (abi_external_signatures tops) =
    SOME (tx.function_name,MAP SND args) /\
  OPT_MMAP (evaluate_type (type_env tops)) (MAP SND args) = SOME tvs /\
  calldata_decode_args vs.vs_call_ctx.cc_calldata tvs 0 = SOME tx.args /\
  4 <= LENGTH vs.vs_call_ctx.cc_calldata /\
  4 + SUM (MAP tv_abi_size tvs) <= LENGTH vs.vs_call_ctx.cc_calldata ==>
  s1.vs_call_ctx = vs.vs_call_ctx /\
  FIND (\(name,tys). abi_method_id (type_env tops) name tys =
    cd_selector s1.vs_call_ctx.cc_calldata) (abi_external_signatures tops) =
    SOME (tx.function_name,MAP SND args) /\
  calldata_decode_args s1.vs_call_ctx.cc_calldata tvs 0 = SOME tx.args /\
  4 <= LENGTH s1.vs_call_ctx.cc_calldata /\
  min_cds = 4 + SUM (MAP tv_abi_size tvs) /\
  min_cds <= LENGTH s1.vs_call_ctx.cc_calldata /\
  LENGTH s1.vs_call_ctx.cc_calldata < dimword (:256) /\
  ALL_DISTINCT (MAP FST args) /\ pos_args = build_positional_args cenv0 args /\
  dec_cenv_agrees cenv0 (type_env tops) /\
  (!k. ~MEM k (MAP FST args) ==> FLOOKUP cenv0.ce_vars k = NONE) /\
  LIST_REL (\ty tv. evaluate_type (type_env tops) ty = SOME tv) (MAP SND args) tvs /\
  LIST_REL (abi_decoder_coherent cenv0 (type_env tops) cenv0.ce_struct_fields)
    (MAP SND args) tvs /\
  LIST_REL value_has_type tvs tx.args /\
  (!i. i < LENGTH args ==> ?off.
    FLOOKUP cenv0.ce_vars (FST (EL i args)) =
      SOME (MemLoc off (type_memory_size (EL i tvs)))) /\
  (!i. i < LENGTH args ==> type_memory_size (EL i tvs) < dimword (:256)) /\
  s1.vs_alloca_next = lo /\ alloca_inv s1 /\ allocas_from 0 s1 /\
  (!site. alloca_frontier_inv unit.cu_context efn site s1) /\
  unit_alloca_budget unit.cu_context < dimword (:256) /\
  (!label bb. lookup_block label efn.fn_blocks = SOME bb ==>
    phi_prefix_length bb.bb_instructions = 0)
Proof
  strip_tac >>
  `set_external_package_target rpolicy.rpol_target
    (package_external_fn tops T (K global_nonreentrant_slot)
      (mut,nr,lookup_raw_return_or_F (NONE:num option) tx.function_name External tops,
       tx.function_name,args,([]:expr list),ret,fbody)) =
    (lbl,cenv0,pos_args,min_cds,is_payable,nr,nkey,ut',iv,fbody,rt)` by
    (rewrite_tac[Q.INST [`E` |-> `module_consts_env tops []`]
       external_package_subst_consts] >> first_assum ACCEPT_TAC) >>
  drule_all registration_source_parameter_inputs_nr >> strip_tac >>
  rename1 `LIST_REL value_has_type us tx.args` >>
  `us = tvs` by (drule_all selection_type_list_unique >> simp[]) >>
  qpat_x_assum `us = tvs` SUBST_ALL_TAC >>
  mp_tac (Q.INST [
    `rr` |-> `lookup_raw_return_or_F (NONE:num option) tx.function_name External tops`,
    `fname` |-> `tx.function_name`, `dflts` |-> `[]:expr list`,
    `compiled_body` |-> `subst_consts_stmts (module_consts_env tops []) fbody`]
      (SPEC_ALL registration_parameter_memory_sizes)) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  drule_all registration_initial_ptr_resources_at >>
  disch_then (strip_assume_tac o REWRITE_RULE [FORALL_AND_THM]) >>
  drule_all initial_venom_state_calldata_length >> strip_tac >>
  `min_cds = 4 + SUM (MAP (abi_embedded_static_size cenv0.ce_struct_fields)
                              (MAP SND args))` by
    (qpat_x_assum `set_external_package_target _ (package_external_fn _ _ _
         (mut,nr,_,_,args,[],ret,fbody)) = _` mp_tac >>
     Cases_on `ret = NoneT` >>
     simp[package_external_fn_def, set_external_package_target_def,
          update_cenv_nonreentrant_def, update_cenv_ret_abi_def,
          min_calldata_size_def, MAP_COMPOSE, combinTheory.o_DEF, pairTheory.LAMBDA_PROD] >>
     strip_tac >> gvs[]) >>
  `MAP (abi_embedded_static_size cenv0.ce_struct_fields) (MAP SND args) =
   MAP tv_abi_size tvs` by
    (fs[LIST_EQ_REWRITE, LIST_REL_EL_EQN, EL_MAP] >>
     rpt strip_tac >>
     qpat_x_assum `!n. _ ==> abi_decoder_coherent _ _ _ _ _`
       (qspec_then `x` mp_tac) >> simp[] >>
     disch_then (ACCEPT_TAC o MATCH_MP calldata_coherent_embedded_size)) >>
  qpat_assum `!site. s1.vs_alloca_next = lo /\ _`
    (qspec_then `ARB:instruction` strip_assume_tac) >>
  `!site. alloca_frontier_inv unit.cu_context efn site s1` by
    (gen_tac >> qpat_assum `!site. s1.vs_alloca_next = lo /\ _`
       (qspec_then `site` strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  fs[] >> first_assum ACCEPT_TAC
QED
