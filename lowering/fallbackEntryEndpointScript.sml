(*
 * The runtime entry for calldata dispatching to __default__ (fewer than 4
 * bytes, or a selector matching no signature) reaches the body's endpoint
 * (runtimeEntryEndpoint) at the fallback: the Linear dispatch falls
 * through every selector check to the fallback label, whose payable check
 * is compile_entry_checks at minimum calldata size 4.
 *
 * TOP-LEVEL:
 *   dispatched_entry_endpoint_default
 *   fallback_entry_registration_joint
 *)
Theory fallbackEntryEndpoint
Ancestors
  runtimeEntryEndpoint constSubst vyperCalldata defaultDispatchFacts defaultEntryResourceInit
  defaultConcreteRegistrationInit defaultConcreteRegistrationEnd
  defaultConcreteWordHead defaultConcreteBytesRegistration
  defaultConcreteRegistrationCapacity defaultGetterArguments
  defaultEntrySourcePreparation defaultEntryEndpointAssembly
  argumentRegistrationOpen selectedEntryPrefixCode
  defaultDispatchPlacement defaultDispatchRouting defaultConcreteRegistrationDefs
  entryStateRel abiAllocationHistory
  exprLoweringProps loweringPosts
  vyperLoweringCorrect fragExec loweringStateRelDefs bodyPtrDefs
  compileVyper compileEnv moduleLowering loweringShapeProps loweringShapeDefs
  entryReachBodyFmp entryRejectCode acceptedContextPhi venomWf venomInst
  moduleLoweringProps entryDispatchProps emitHelper vyperCompiler
  runtimeBodyStartDefs runtimeFallbackPackageEnvironment

Theorem dispatched_entry_endpoint_default:
  !tops rpolicy unit am tx ret vs mut args fbody env es0.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    supported_program tops /\
    ~EXISTS external_has_defaults (FST (classify_functions tops)) /\
    source_typing_ok tops am tx /\
    source_deployment_rel tops am tx /\
    calldata_dispatch tops vs.vs_call_ctx.cc_calldata =
      SOME (tx.function_name, tx.args) /\
    tx.function_name = "__default__" /\
    initial_venom_state_rel tops am tx vs /\
    (ctx_has_dalloca unit.cu_context ==>
      unit_alloca_budget unit.cu_context <= w2n vs.vs_initial_fmp /\
      w2n vs.vs_initial_fmp < 2 ** 254) /\
    lookup_function NONE tx.function_name External tops =
      SOME (mut, F, args, [], ret, fbody) /\
    bind_arguments (type_env tops) args tx.args = SOME env /\
    send_call_value mut
      (initial_evaluation_context am.sources am.layouts tx NONE)
      (initial_state am [env] with
         <| outcomes := SOME vs.vs_outcomes; requests := [] |>) =
      (INL (), es0) ==>
    runtime_entry_endpoint tops rpolicy unit am tx vs es0 mut args ret
      (subst_consts_stmts (module_consts_env tops []) fbody)
Proof
  rpt gen_tac >> strip_tac >>
  drule vyperLoweringCorrectTheory.lower_vyper_runtime_unit_context_entry >> strip_tac >>
  `fn_entry_label fn = SOME "__entry"` by
    (irule lower_vyper_runtime_unit_entry_label >>
     qexistsl_tac [`rpolicy`,`tops`,`unit`] >> simp[]) >>
  drule_all default_dispatch_cases >>
  disch_then (qx_choosel_then
    [`lbl`,`ce_ext`,`ce`,`pa`,`mc`,`pay`,`key`,`ut`,`iv`,`rt`,
     `fallback`,`label_st`,`mid`,`dispatch_st`,`checks`,`st`,`ce'`,`body_st`,`st'`]
    (map_every assume_tac o CONJUNCTS)) >>
  `pay = (mut = Payable)` by
    (qpat_assum `set_external_package_target _ _ = _` mp_tac >>
     simp_tac (srw_ss()) [package_external_fn_def,
          set_external_package_target_def, LET_THM]) >>
  `lbl = "fn___default__"` by
    (qpat_assum `set_external_package_target _ _ = _` mp_tac >>
     Cases_on `ret = NoneT` >>
     gvs[package_external_fn_def,set_external_package_target_def,LET_THM]) >>
  `fallback <> lbl` by
    (qpat_assum `linear_runtime_dispatch_prefix _ _ _ _` mp_tac >>
     gvs[linear_runtime_dispatch_prefix_def,fresh_label_def,fresh_label_output_def,initial_compile_state_def]) >>
  qabbrev_tac `sels = MAP (\(sel,l,z). (sel,l))
    (build_selectors (type_env tops) (FST (classify_functions tops)))` >>
  qabbrev_tac `packages = MAP (set_external_package_target rpolicy.rpol_target o
    package_external_fn tops T (K global_nonreentrant_slot))
    (FST (classify_functions tops))` >>
  qabbrev_tac `pkg =
    (lbl,ce,pa,mc,pay,F,key,ut,iv,subst_consts_stmts (module_consts_env tops []) fbody,rt)` >>
  (Q_TAC (fn tm => SUBGOAL_THEN tm ASSUME_TAC)
    `(linear_runtime_selected_open sels packages mid dispatch_st pkg checks /\
       (!fl. linear_dispatch_target vs.vs_call_ctx.cc_calldata sels fl = FST pkg)) \/
      (linear_runtime_fallback_open sels packages fallback mid dispatch_st checks /\
       linear_dispatch_target vs.vs_call_ctx.cc_calldata sels fallback = fallback)`
   >- (qpat_assum `(_ /\ runtime_selected_body_start _ _ _ _ /\ _) \/ _`
       (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
       >- (disj1_tac >> simp[Abbr `pkg`] >>
           `4 <= LENGTH vs.vs_call_ctx.cc_calldata` by
             (CCONTR_TAC >> `LENGTH vs.vs_call_ctx.cc_calldata < 4` by decide_tac >>
              fs[linear_dispatch_target_short]) >>
           `EVERY (\(sel,l). sel < 2 ** 32) sels` by simp[Abbr `sels`,linear_selectors_lt] >>
           `selector_hit (calldata_method_id vs.vs_call_ctx.cc_calldata) sels = SOME lbl` by
             (qpat_x_assum `linear_dispatch_target _ sels fallback = lbl` mp_tac >>
              simp[linear_dispatch_target_selector_hit] >>
              Cases_on `selector_hit (calldata_method_id vs.vs_call_ctx.cc_calldata) sels` >> gvs[]) >>
           simp[linear_dispatch_target_selector_hit]) >>
       disj2_tac >> simp[])) >>
  (Q_TAC (fn tm => SUBGOAL_THEN tm ASSUME_TAC) `mc <= 4 \/ mc <= LENGTH vs.vs_call_ctx.cc_calldata`
   >- (qpat_assum `(_ /\ runtime_selected_body_start _ _ _ _ /\ _) \/ _`
       (DISJ_CASES_THEN strip_assume_tac) >> simp[])) >>
  mp_tac (Q.INST [`site` |-> `ARB`, `opened` |-> `checks`, `ds` |-> `label_st`,
    `de` |-> `dispatch_st`, `elbl` |-> `"__entry"`] default_runtime_entry_prefix_resources) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `sels`,Abbr `packages`])) >>
  strip_tac >>
  qpat_x_assum `(_ /\ runtime_selected_body_start _ _ _ _ /\ _) \/ _` strip_assume_tac >>
  `?types. OPT_MMAP (evaluate_type (type_env tops)) (MAP SND args) = SOME types /\
    calldata_decode_args vs.vs_call_ctx.cc_calldata types 0 = SOME tx.args` by
    metis_tac[vyperCalldataTheory.calldata_decode_args_def,
      listTheory.OPT_MMAP_def, listTheory.MAP] >>
  pop_assum strip_assume_tac >>
  drule_all default_entry_source_preparation >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all default_entry_package_preparation >> strip_tac >>
  `ce_ext.ce_modules = [(NONE,tops)]` by
    (qpat_assum `set_external_package_target _ _ = _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     Cases_on `ret = NoneT` >>
     simp[package_external_fn_def, set_external_package_target_def,
          update_cenv_nonreentrant_def, update_cenv_ret_abi_def,
          LET_THM, build_compile_env_ce_modules] >>
     strip_tac >> qpat_assum `_ = ce_ext` (SUBST1_TAC o SYM) >>
     simp[build_compile_env_ce_modules]) >>
  `ce.ce_modules = [(NONE,tops)]` by
    (FIRST [qpat_assum `ce = ce_ext` SUBST1_TAC,
            qpat_assum `(_ with <|ce_ret_enc_info := _; ce_ret_dec_info := _;
               ce_max_return_size := _|>) = ce` (SUBST1_TAC o SYM)] >> simp[]) >>
  `ce'.ce_modules = [(NONE,tops)]` by
    (qpat_assum `compile_register_positional_args ce _ _ _ = (ce',_)`
       (SUBST1_TAC o CONJUNCT1 o MATCH_MP compile_register_positional_args_cenv) >>
     simp[]) >>
  `default_registration_invariant tops
     (initial_evaluation_context am.sources am.layouts tx NONE)
     unit.cu_context fn ARB 0 vs ce st args types pa ce' body_st
     ce st 4 pa types s G tn [] /\
   EVERY (\tv. type_memory_size tv < dimword (:256)) types` by
    (Cases_on `ce = ce_ext`
     >- (qpat_x_assum `ce = ce_ext` SUBST_ALL_TAC >>
         conj_asm1_tac >- (drule_all default_registration_package_initial >>
           disch_then (qspec_then `G` ACCEPT_TAC)) >>
         drule_at (Pat `default_registration_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)
           default_registration_capacity_from_lowering >>
         disch_then (drule_at (Pat `lower_vyper_runtime_unit _ _ = _`)) >>
         disch_then (drule_at (Pat `set_external_package_target _ _ = _`)) >>
         disch_then (qspec_then
           `lookup_raw_return_or_F (NONE:num option) tx.function_name External tops` mp_tac) >>
         Cases_on `classify_functions tops` >> PairCases_on `r` >>
         qpat_assum `MEM _ _ \/ _ = SOME _` mp_tac >>
         qpat_assum `tx.function_name = _` (fn th =>
           simp_tac (srw_ss()) [th])) >>
     FIRST [qpat_assum `ce = ce_ext` (fn eq =>
              qpat_assum `ce <> ce_ext` (CONTR_TAC o C MATCH_MP eq)),
            ALL_TAC] >>
     qpat_assum `args = []` SUBST_ALL_TAC >>
     qpat_assum `pa = []` SUBST_ALL_TAC >>
     `types = []` by fs[listTheory.OPT_MMAP_def] >>
     `ce.ce_module = NONE /\ ~ce.ce_is_ctor /\ ce.ce_imm_alloca = NONE /\
      ce.ce_return_pc = NONE /\ ce.ce_return_buf = NONE /\
      storage_vars_rel ce (initial_evaluation_context am.sources am.layouts tx NONE) /\
      transient_vars_rel ce (initial_evaluation_context am.sources am.layouts tx NONE) /\
      immutable_section_layout ce tops` by
       (qpat_x_assum `ce_ext = if _ then _ else _` kall_tac >>
        qpat_assum `(_ with <|ce_ret_enc_info := _; ce_ret_dec_info := _;
          ce_max_return_size := _|>) = ce`
          (fn th => once_rewrite_tac[GSYM th]) >>
        gvs[loweringStateRelDefsTheory.storage_vars_rel_def,
            loweringStateRelDefsTheory.transient_vars_rel_def,
            immutableRelationTheory.immutable_section_layout_def]) >>
     simp[] >> irule default_registration_invariant_initial >>
     simp[default_registration_ptr_reservation_def]) >>
  pop_assum strip_assume_tac >>
  `fn_inst_ids_distinct fn` by
    metis_tac[lowered_runtime_function_inst_ids_distinct, venomInstTheory.lookup_function_MEM] >>
  `fn.fn_name = "__entry"` by
    metis_tac[vyperCompilerTheory.lookup_function_result_name] >>
  drule_at (Pat `default_registration_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)
    default_registration_concrete_fold >>
  disch_then (drule_at (Pat `send_call_value _ _ _ = _`)) >>
  disch_then (drule_at (Pat `initial_venom_state_rel _ _ _ _`)) >>
  disch_then (drule_at (Pat `bind_arguments _ _ _ = _`)) >>
  disch_then (drule_at (Pat `calldata_decode_args _ _ _ = _`)) >>
  simp[vyperInterpreterTheory.initial_evaluation_context_def] >>
  disch_then (qspecl_then [`0`,`[]`] mp_tac) >>
  (impl_tac >-
    (rpt gen_tac >> Cases_on `prim` >> strip_tac
     >- (irule default_registration_word_head >> simp[] >>
         goal_assum $ drule_at Any >> simp[]) >>
     irule default_registration_bytes_head >> simp[] >>
     goal_assum $ drule_at Any >> simp[])) >>
  strip_tac >>
  drule default_registration_terminal_reserved >> strip_tac >>
  `default_registration_entry_frame vs out /\
   out.vs_current_bb = body_st.cs_current_bb /\
   out.vs_inst_idx = LENGTH body_st.cs_current_insts` by
    (qpat_assum `default_registration_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] [] out _ _ _`
       (mp_tac o REWRITE_RULE [default_registration_invariant_def,
                              default_registration_resources_def]) >>
     simp_tac (srw_ss()) []) >>
  `~block_is_terminated checks` by
    (qpat_assum `(linear_runtime_selected_open _ _ _ _ _ _ /\ _) \/ _` mp_tac >>
     rewrite_tac[linear_runtime_selected_open_def,linear_runtime_fallback_open_def] >>
     strip_tac >> imp_res_tac emitHelperPropsTheory.new_block_props >>
     simp[compileEnvTheory.block_is_terminated_def]) >>
  `~block_is_terminated body_st` by
    metis_tac[selectedEntryPrefixCodeTheory.compile_entry_checks_open,
              argumentRegistrationOpenTheory.compile_register_positional_args_open] >>
  `?bb. lookup_block "__entry" fn.fn_blocks = SOME bb` by
    (Cases_on `fn.fn_blocks` >>
     gvs[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def,
         venomInstTheory.lookup_block_def, listTheory.FIND_thm]) >>
  `phi_prefix_length bb.bb_instructions = 0` by
    metis_tac[acceptedContextPhiTheory.lower_vyper_runtime_unit_block_phi] >>
  irule default_entry_endpoint_from_certificates >>
  goal_assum $ drule_at Any >>
  simp[runtimeBodyStartDefsTheory.runtime_entry_body_start_def,
       vyperInterpreterTheory.initial_evaluation_context_def] >>
  goal_assum $ drule_at Any >> simp[] >>
  goal_assum $ drule_at Any >> simp[] >>
  goal_assum $ drule_at Any >> simp[] >>
  goal_assum $ drule_at Any >> simp[] >>
  goal_assum $ drule_at (Pat `compile_register_positional_args _ _ _ _ = _`) >>
  simp[] >>
  (goal_assum $ drule_at (Pat `gas_path_mem _ _ _ 0 (OK out)`) >> simp[])
  >- (qexistsl [`G`,`tn`] >> gvs[]) >>
  qexistsl [`G`,`ce_ext`,`key`,`lbl`,`mc`,`pay`,`rt`,`st'`,`tn`,`ut`,`iv`] >>
  gvs[]
QED

Theorem fallback_empty_environment:
  set_fallback_package_target target
    (package_fallback_fn tops T (K global_nonreentrant_slot)
      (SOME (mut,nr,rr,"__default__",[],([] : expr list),ret,fbody))) =
    SOME (ce,pay,nr,key,ut,view,fbody,rt) /\
  supported_program tops /\ source_typing_ok tops am tx /\
  source_deployment_rel tops am tx ==>
  ce.ce_vars = FEMPTY /\ ce.ce_module = NONE /\ ~ce.ce_is_ctor /\
  ce.ce_imm_alloca = NONE /\ ce.ce_return_pc = NONE /\ ce.ce_return_buf = NONE /\
  immutable_section_layout ce tops /\
  storage_vars_rel ce (initial_evaluation_context am.sources am.layouts tx NONE) /\
  transient_vars_rel ce (initial_evaluation_context am.sources am.layouts tx NONE)
Proof
  strip_tac >>
  `?lbl ce_ext pa mc pay' nr' key' ut' iv' rt'.
    set_external_package_target target
      (package_external_fn tops T (K global_nonreentrant_slot)
        (mut,nr,rr,"__default__",[],([] : expr list),ret,fbody)) =
      (lbl,ce_ext,pa,mc,pay',nr',key',ut',iv',fbody,rt')` by
    simp[package_external_fn_def, set_external_package_target_def] >>
  pop_assum strip_assume_tac >>
  `ce_ext = ce` by metis_tac[same_source_fallback_package_environment] >> gvs[] >>
  drule targeted_external_package_layout >> strip_tac >>
  `ce.ce_vars = FEMPTY /\ ce.ce_return_pc = NONE /\
   ce.ce_module_vars = add_immutable_locations
     (get_struct_fields (make_struct_fields_map tops)) tops 0
     (add_module_var_locations tops FEMPTY)` by
    (qpat_x_assum `set_fallback_package_target _ _ = _` mp_tac >>
     simp[package_fallback_fn_def, set_fallback_package_target_def,
       update_cenv_nonreentrant_def] >>
     Cases_on `ret = NoneT` >> simp[update_cenv_ret_abi_def] >>
     strip_tac >> gvs[build_compile_env_def, allocate_args_def] >>
     rpt (pairarg_tac >> gvs[])) >>
  simp[] >> irule entry_storage_vars_rel_immutable >> simp[] >>
  qexistsl [`am`,`tops`,`tx`] >>
  simp[vyperInterpreterTheory.initial_evaluation_context_def] >>
  metis_tac[source_typing_ok_vtype_keys_distinct, supportedProgramTheory.supported_program_def]
QED

Theorem fallback_empty_registration_state[local]:
  initial_venom_state_rel tops am tx vs /\
  send_call_value mut
    (initial_evaluation_context am.sources am.layouts tx NONE)
    (initial_state am [env] with
      <|outcomes := SOME vs.vs_outcomes; requests := []|>) = (INL (),es) /\
  fn_inst_ids_distinct fn /\ ce.ce_vars = FEMPTY /\
  ce.ce_modules = [(NONE,tops)] /\ ce.ce_module = NONE /\ ~ce.ce_is_ctor /\ ce.ce_imm_alloca = NONE /\
  ce.ce_return_pc = NONE /\ ce.ce_return_buf = NONE /\
  immutable_section_layout ce tops /\
  storage_vars_rel ce (initial_evaluation_context am.sources am.layouts tx NONE) /\
  transient_vars_rel ce (initial_evaluation_context am.sources am.layouts tx NONE) /\
  default_registration_resources ctx fn site 0 st s tn /\
  default_registration_entry_frame vs s ==>
  alloca_history fn s /\ return_buf_frame NONE ce st s /\
  !H : (bool # bytes32 # type_value) list # num list.
    stmt_state_rel H ctx fn ce
      (initial_evaluation_context am.sources am.layouts tx NONE) es s /\
    ghost_inv H NONE ce
      (initial_evaluation_context am.sources am.layouts tx NONE) es G tn s
Proof
  strip_tac >>
  `local_ptrs_rel fn ce [env] s` by simp[local_ptrs_rel_def, local_region_def] >>
  `!H : (bool # bytes32 # type_value) list # num list.
    state_rel H fn ce (initial_evaluation_context am.sources am.layouts tx NONE) es s` by
    (gen_tac >> irule body_entry_state_rel_runtime >> simp[] >>
     qexistsl [`am`,`env`,`mut`,`vs`] >>
     fs[default_registration_entry_frame_def,
        vyperInterpreterTheory.initial_evaluation_context_def]) >>
  fs[default_registration_resources_def] >>
  simp[return_buf_frame_def, ghost_inv_def, return_buf_ptr_def, stor_taint_ok_def,
       stmt_state_rel_def, immutable_alloca_sep_def, immutable_decl_sep_def,
       immutable_base_zero_def] >>
  rpt strip_tac >> drule_all abi_alloca_history_function_size >> simp[]
QED

(* A raw miss or short calldata runs the fallback's payable check. With no
   arguments to register, that endpoint is the start of the guarded body. *)
Theorem fallback_entry_registration_joint:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  supported_program tops /\ source_typing_ok tops am tx /\
  ~EXISTS external_has_defaults (FST (classify_functions tops)) /\
  source_deployment_rel tops am tx /\ initial_venom_state_rel tops am tx vs /\
  (ctx_has_dalloca unit.cu_context ==>
    unit_alloca_budget unit.cu_context <= w2n vs.vs_initial_fmp /\
    w2n vs.vs_initial_fmp < 2 ** 254) /\
  calldata_dispatch tops vs.vs_call_ctx.cc_calldata =
    SOME (tx.function_name,tx.args) /\
  (LENGTH vs.vs_call_ctx.cc_calldata < 4 \/
   FIND (\(name,tys). abi_method_id (type_env tops) name tys =
       cd_selector vs.vs_call_ctx.cc_calldata) (abi_external_signatures tops) = NONE) /\
  vyperInterpreter$lookup_function NONE tx.function_name External tops =
    SOME (mut,T,args,[],ret,fbody) /\
  bind_arguments (type_env tops) args tx.args = SOME env /\
  send_call_value mut
    (initial_evaluation_context am.sources am.layouts tx NONE)
    (initial_state am [env] with
      <|outcomes := SOME vs.vs_outcomes; requests := []|>) = (INL (),es0) ==>
  ?cenv sa st' func s0 G0 tn0 rt.
    rt = (if ret = NoneT then NONE else SOME ret) /\
    runtime_fallback_body_start tops rpolicy
      ("fn___default__",cenv,[],4,mut = Payable,T,global_nonreentrant_slot,
       T,mut = View,subst_consts_stmts (module_consts_env tops []) fbody,rt) sa /\
    compile_guarded_body cenv T global_nonreentrant_slot T (mut = View)
      (subst_consts_stmts (module_consts_env tops []) fbody) rt sa =
      ((),st') /\
    fn_has_code sa st' func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\ ~block_is_terminated sa /\
    unit.cu_context.ctx_entry = SOME "__entry" /\
    venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME func /\
    fn_entry_label func = SOME "__entry" /\
    (?bb. lookup_block "__entry" func.fn_blocks = SOME bb /\
      phi_prefix_length bb.bb_instructions = 0) /\
    gas_path_mem unit.cu_context func
      (vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry"; vs_inst_idx := 0|>)
      0 (OK s0) /\
    alloca_history func s0 /\ fresh_vars_wrt sa s0 /\
    cenv.ce_return_pc = NONE /\ return_buf_frame NONE cenv sa s0 /\
    ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts /\
    s0.vs_gas_readings = vs.vs_gas_readings /\
    s0.vs_code = vs.vs_code /\ s0.vs_labels = vs.vs_labels /\
    (!D. (!fuel. ptr_safe_run F D 0 fuel unit.cu_context func [] G0 tn0 s0) ==>
      !fuel. ptr_safe_blocks F D 0 fuel unit.cu_context func [] FEMPTY entry_taint
        (vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry"; vs_inst_idx := 0|>)) /\
    (!H : (bool # bytes32 # type_value) list # num list.
      stmt_state_rel H unit.cu_context func cenv
        (initial_evaluation_context am.sources am.layouts tx NONE) es0 s0 /\
      ghost_inv H NONE cenv
        (initial_evaluation_context am.sources am.layouts tx NONE) es0 G0 tn0 s0) /\
    !D explicit.
      gas_origin_ptr_path F (D,0,explicit,unit.cu_context,func,[])
        (vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry"; vs_inst_idx := 0|>,
         FEMPTY,entry_taint) [] (OK s0,G0,tn0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EXISTS is_default_decl tops /\ tx.function_name = "__default__" /\ tx.args = []` by
    (drule default_dispatch_raw_cases >>
     disch_then (DISJ_CASES_THEN2 strip_assume_tac strip_assume_tac) >- simp[] >>
     fs[] >> decide_tac) >>
  `!fallback. linear_dispatch_target vs.vs_call_ctx.cc_calldata
      (MAP (\(sel,lbl,z). (sel,lbl))
        (build_selectors (type_env tops) (FST (classify_functions tops))))
      fallback = fallback` by metis_tac[default_raw_fallback_target] >>
  qpat_x_assum `LENGTH _ < 4 \/ FIND _ _ = NONE` kall_tac >>
  `vyperInterpreter$lookup_function NONE "__default__" External tops =
    SOME (mut,T,args,[],ret,fbody)` by fs[] >>
  `args = []` by metis_tac[default_fallback_no_args] >> fs[] >>
  drule_all default_fallback_classified >> strip_tac >>
  qabbrev_tac `rt = if ret = NoneT then NONE else SOME ret` >>
  `?ce. set_fallback_package_target rpolicy.rpol_target
      (package_fallback_fn tops T (K global_nonreentrant_slot)
        (FST (SND (SND (classify_functions tops))))) =
      SOME (ce,mut = Payable,T,global_nonreentrant_slot,T,mut = View,subst_consts_stmts (module_consts_env tops []) fbody,rt)` by
    simp[package_fallback_fn_def, set_fallback_package_target_def, Abbr `rt`] >>
  rename1 `set_fallback_package_target _ _ = SOME (ce,_,T,_,T,_,_,_)` >>
  drule lower_vyper_runtime_unit_context_entry >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (qx_choose_then `fn` assume_tac))) >>
  `fn_entry_label fn = SOME "__entry"` by
    (irule lower_vyper_runtime_unit_entry_label >>
     qexistsl_tac [`rpolicy`,`tops`,`unit`] >> simp[]) >>
  drule_all (SIMP_RULE std_ss [listTheory.NOT_EXISTS]
    (INST_TYPE [alpha |-> ``:string``] default_fallback_compile_placement)) >>
  disch_then (qspec_then `"fn___default__"` (qx_choosel_then
    [`fallback`,`label_st`,`mid`,`dispatch_st`,`checks`,`st`,`st'`] strip_assume_tac)) >>
  mp_tac (Q.INST [`site` |-> `ARB`, `opened` |-> `checks`, `ds` |-> `label_st`,
    `de` |-> `dispatch_st`, `elbl` |-> `"__entry"`, `mc` |-> `4`,
    `pay` |-> `mut = Payable`, `pkg` |-> `ARB`,
    `sels` |-> `MAP (\(sel,l,z). (sel,l))
      (build_selectors (type_env tops) (FST (classify_functions tops)))`,
    `packages` |-> `MAP (set_external_package_target rpolicy.rpol_target o
      package_external_fn tops T (K global_nonreentrant_slot))
      (FST (classify_functions tops))`] default_runtime_entry_prefix_resources) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
  disch_then (qx_choosel_then [`s0`,`G0`,`tn0`] strip_assume_tac) >>
  `fn_inst_ids_distinct fn` by
    metis_tac[lowered_runtime_function_inst_ids_distinct, venomInstTheory.lookup_function_MEM] >>
  `?bb. lookup_block "__entry" fn.fn_blocks = SOME bb /\
       phi_prefix_length bb.bb_instructions = 0` by
    (`?bb. lookup_block "__entry" fn.fn_blocks = SOME bb` by
       (Cases_on `fn.fn_blocks` >>
        gvs[fn_entry_label_def, entry_block_def, lookup_block_def, listTheory.FIND_thm]) >>
     metis_tac[lower_vyper_runtime_unit_block_phi]) >>
  qpat_assum `FST (SND (SND (classify_functions tops))) = SOME _` (fn eq =>
    qpat_assum `set_fallback_package_target _ _ = SOME _`
      (assume_tac o REWRITE_RULE [eq])) >>
  drule_all fallback_empty_environment >> strip_tac >>
  `ce.ce_modules = [(NONE,tops)]` by
    (qpat_assum `set_fallback_package_target _ (package_fallback_fn _ _ _ (SOME _)) = _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     Cases_on `ret = NoneT` >>
     rw[package_fallback_fn_def, set_fallback_package_target_def,
        update_cenv_nonreentrant_def, update_cenv_ret_abi_def,
        compile_env_accfupds, build_compile_env_ce_modules] >>
     simp[compile_env_accfupds, build_compile_env_ce_modules]) >>
  drule_at (Pat `default_registration_resources _ _ _ _ _ _ _`)
    fallback_empty_registration_state >>
  disch_then (drule_at (Pat `send_call_value _ _ _ = _`)) >>
  disch_then (drule_at (Pat `initial_venom_state_rel _ _ _ _`)) >>
  disch_then (drule_at (Pat `storage_vars_rel _ _`)) >>
  disch_then (qspec_then `G0` mp_tac) >>
  simp[] >> strip_tac >>
  qexistsl [`ce`,`st`,`st'`,`s0`,`G0`,`tn0`] >>
  fs[defaultConcreteRegistrationDefsTheory.default_registration_resources_def,
     defaultConcreteRegistrationDefsTheory.default_registration_entry_frame_def,
     local_ptrs_reserved_def, Abbr `rt`] >>
  qpat_assum `runtime_fallback_body_start _ _ _ _` mp_tac >>
  simp_tac std_ss [runtime_fallback_body_start_def]
QED
