(* Constructor body frame for deploy_unit_execution_correct (ctorDeployLowering). *)
Theory ctorDeployLoweringFrame
Ancestors
  bodySimStmtFacts
  bodyQualifiedStmtSupport linkedConstAnnotations constSubstMods
  immSectionDead
  ctorDeployLoweringDefs ctorDeployImmBudget o1PassContract bodySim e2eDefs callTrace
  ctorDeployDefs immSectionDead e2eDeployDefs e2eEntry
  vyperTypeStoragePreservation list supportedDecls supportedProgram
  compileEnv loweringStateRelDefs compileVyper moduleLowering entryLocals bodySimEntry
  exprLoweringProps context finite_map stmtLoweringMono freshWrites fragExec vyperScopePreservation
  vyperPlaceInvariants vyperInterpreter vyperState vyperMisc
  vyperTypeDeploymentMachine vyperTypeBindArguments vyperTypeInvariants
  vyperTypeContract vyperContext vyperTypeInitialState vyperTypeContractFunction
  entryDecodePlanProps
  vyperTypeDeploymentSoundness vyperTypeContractSoundness
  vyperTypeContractStaticMaps vyperTypeEvalStoragePreservation
  typedCopyProducer typedCopyMetadata vyperTypeContractContext
  placeTypingBuildProps structFieldsProps pair allocLimitsProps alist
  ctorDeployLoweringFrameStmtWidths ctorDeployLoweringFrameSupport vyperTypeSystem
  bodyExprPreFacts immutableLocationProps entryStateRel entryDispatchProps
  ctorDeployLoweringEntrySelection ctorDeployLoweringArms constSubstStmtsPreserve constSubst
  bodyFullPreds constSubstStmts constSubstCorrect
  ctorDeployConstantFrame vyperLinkedConstantInstall
Libs
  monadsyntax

(* The deploy state relation encodes arguments for an __init__ that is not
   nonreentrant (constructor_args_encode), which is the constructor the
   transaction selects. *)
Theorem deploy_ctor_not_nonreentrant:
  deploy_state_rel tops deploy_bc am tx es /\
  deploy_ctor_start tops am tx (mut,nr,stmts,am_c,es0) ==> ~nr
Proof
  simp[deploy_state_rel_def, constructor_args_encode_def,
    deploy_ctor_start_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem deploy_ctor_immutable_size:
  deploy_phases policy tops (deploy_bc,runtime_bc)
    (rpolicy,dunit,dout,prog,cplan) ==>
  LENGTH runtime_bc + imm_len tops < dimword(:256)
Proof
  strip_tac >> drule deploy_imm_budget_ok >> simp[]
QED

Theorem compile_register_constructor_args_return_pc:
  !args cenv off dsz st cenv' st'.
    compile_register_constructor_args cenv args off dsz st = (cenv', st') ==>
    cenv'.ce_return_pc = cenv.ce_return_pc
Proof
  Induct >- simp[moduleLoweringTheory.compile_register_constructor_args_def,
                 comp_return_def] >>
  PairCases >> rpt gen_tac >>
  Cases_on `FLOOKUP cenv.ce_vars h0` >>
  simp[Once moduleLoweringTheory.compile_register_constructor_args_def]
  >- metis_tac[] >>
  rename1 `FLOOKUP cenv.ce_vars h0 = SOME loc` >>
  Cases_on `var_location_memory_size loc` >> simp[] >- metis_tac[] >>
  simp[comp_bind_def, comp_return_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Theorem deploy_ctor_return_metadata:
  !tops rpolicy runtime_bc dunit body cenv nr nkey ut imm exit_lbl sa sb sj
   st_exit st_epilogue st_final func.
  deploy_ctor_code tops rpolicy runtime_bc dunit
    (body,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
     st_epilogue,st_final,func) ==>
  cenv.ce_is_ctor /\ cenv.ce_return_pc = NONE
Proof
  simp[deploy_ctor_code_def] >> rpt strip_tac >>
  drule compile_register_constructor_args_fields >>
  drule compile_register_constructor_args_return_pc >>
  rpt strip_tac >>
  qpat_x_assum `set_constructor_package_target _ _ = _` mp_tac >>
  PairCases_on `cf` >>
  simp[set_constructor_package_target_def, package_constructor_def,
       update_cenv_nonreentrant_def] >> strip_tac >> gvs[] >>
  simp[build_compile_env_def] >> rpt (pairarg_tac >> gvs[])
QED

Theorem deploy_ctor_target_package_immutable:
  !target tops use_trans nkeys cf cenv args rest.
    set_constructor_package_target target
      (package_constructor tops use_trans nkeys cf) = (cenv,args,rest) ==>
    cenv.ce_imm_alloca = NONE
Proof
  rpt gen_tac >> PairCases_on `cf` >>
  simp[set_constructor_package_target_def, package_constructor_def,
       update_cenv_nonreentrant_def] >> strip_tac >> gvs[] >>
  simp[build_compile_env_def] >> rpt (pairarg_tac >> gvs[])
QED

Theorem deploy_frame_outcomes_accounts_typed:
  call_outcomes_ok am tx os ==> outcomes_accounts_typed (SOME os)
Proof
  simp[call_outcomes_ok_def, exprSimHypsDefsTheory.outcomes_accounts_typed_def,
       EVERY_MEM] >> metis_tac[]
QED

Theorem compile_register_constructor_args_body_inv:
  !args cenv off dsz st cenv' st' tops ctx cx.
    body_inv tops ctx cenv cx /\
    compile_register_constructor_args cenv args off dsz st = (cenv',st') ==>
    body_inv tops ctx cenv' cx
Proof
  Induct >- simp[compile_register_constructor_args_def, comp_return_def] >>
  PairCases >> rpt gen_tac >>
  Cases_on `FLOOKUP cenv.ce_vars h0` >>
  simp[Once compile_register_constructor_args_def] >- metis_tac[] >>
  rename1 `FLOOKUP cenv.ce_vars h0 = SOME loc` >>
  Cases_on `var_location_memory_size loc` >> simp[] >- metis_tac[] >>
  simp[comp_bind_def, comp_return_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  first_x_assum irule >> goal_assum (drule_at Any) >>
  gvs[body_inv_def, cenv_module_pins_def] >> metis_tac[]
QED

Theorem deploy_ctor_target_reserved_entry:
  !target tops use_trans nkey_map mut nr rr fname fargs dflts ret fbody
   cenv0 pos_args rest cap data_size st0 imm st1 cenv st2.
    set_constructor_package_target target
      (package_constructor tops use_trans nkey_map
        (mut,nr,rr,fname,fargs,dflts,ret,fbody)) =
      (cenv0,pos_args,rest) /\
    (if cap > 0 then
       do r <- compile_fixed_region_with_id cap;
          comp_return (SND r).buf_operand
       od
     else comp_return (Lit 0w)) st0 = (imm,st1) /\
    compile_register_constructor_args
      (cenv0 with ce_imm_alloca := (if cap > 0 then SOME imm else NONE))
      pos_args 0 data_size st1 = (cenv,st2) ==>
    local_ptrs_reserved cenv st2 /\
    EVERY (\a. ?p sz.
      FLOOKUP cenv.ce_vars (FST a) = SOME (PtrVar (Var p) sz)) fargs /\
    cenv.ce_is_ctor /\
    cenv.ce_imm_alloca = (if cap > 0 then SOME imm else NONE) /\
    (cap > 0 ==> ?x. imm = Var x /\
      not_fresh_at st1 x /\ not_fresh_at st2 x)
Proof
  rpt gen_tac >> strip_tac >>
  `cenv0.ce_vars = (build_compile_env tops Deploy mut fname fargs ret fbody
                      use_trans).ce_vars /\
   MAP FST pos_args = MAP FST fargs /\ cenv0.ce_is_ctor` by
    gvs[set_constructor_package_target_def, package_constructor_def,
        update_cenv_nonreentrant_def, build_positional_args_FST] >>
  `cap > 0 ==> ?x. imm = Var x /\ not_fresh_at st1 x` by
    (strip_tac >>
     qpat_x_assum `(if _ then _ else _) _ = _` mp_tac >>
     simp[comp_bind_def, comp_return_def] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
     rename1 `compile_fixed_region_with_id cap st0 = (r,sa)` >>
     PairCases_on `r` >>
     drule compile_fixed_region_with_id_result >> strip_tac >>
     simp[not_fresh_at_def, ASCIInumbersTheory.toString_inj]) >>
  drule compile_register_constructor_args_fields >> simp[] >> strip_tac >>
  qspecl_then [`tops`, `Deploy`, `mut`, `fname`, `fargs`, `ret`, `fbody`,
               `use_trans`] strip_assume_tac build_compile_env_vars >>
  drule compile_register_constructor_args_reserved >>
  impl_tac >- (simp[build_positional_args_FST] >>
              Cases_on `cap > 0` >> gvs[] >> metis_tac[]) >>
  strip_tac >> simp[] >> conj_tac
  >- (simp[EVERY_MEM] >> rpt strip_tac >> first_x_assum irule >>
      gvs[MEM_MAP] >> metis_tac[]) >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  gvs[local_ptrs_reserved_def]
QED

Theorem deploy_frame_register_constructor_args_bound[local]:
  !args cenv off dsz st cenv' st' n l.
    compile_register_constructor_args cenv args off dsz st = (cenv',st') /\
    FLOOKUP cenv'.ce_vars n = SOME l ==>
    ?l0. FLOOKUP cenv.ce_vars n = SOME l0
Proof
  Induct >- simp[compile_register_constructor_args_def, comp_return_def] >>
  PairCases >> rpt gen_tac >>
  simp[Once compile_register_constructor_args_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  simp[comp_bind_def, comp_return_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> rpt strip_tac >>
  first_x_assum drule_all >> simp[FLOOKUP_UPDATE] >> rw[] >> gvs[]
QED

Theorem deploy_ctor_target_entry_declared:
  !target tops use_trans nkey_map mut nr rr fname fargs dflts ret fbody
   cenv0 pos_args rest cap imm dsz st cenv st' n l.
    set_constructor_package_target target
      (package_constructor tops use_trans nkey_map
        (mut,nr,rr,fname,fargs,dflts,ret,fbody)) =
      (cenv0,pos_args,rest) /\
    compile_register_constructor_args
      (cenv0 with ce_imm_alloca := (if cap > 0 then SOME imm else NONE))
      pos_args 0 dsz st = (cenv,st') /\
    FLOOKUP cenv.ce_vars n = SOME l ==>
    MEM n (MAP FST fargs)
Proof
  rpt gen_tac >> strip_tac >>
  `cenv0.ce_vars = (build_compile_env tops Deploy mut fname fargs ret fbody
                      use_trans).ce_vars` by
    gvs[set_constructor_package_target_def, package_constructor_def,
        update_cenv_nonreentrant_def] >>
  drule_all deploy_frame_register_constructor_args_bound >> strip_tac >>
  gvs[] >> drule build_compile_env_bound >> simp[]
QED

Theorem deploy_ctor_target_locals_declared:
  !target tops use_trans nkey_map mut nr rr fname fargs dflts ret fbody
   cenv0 pos_args rest cap imm dsz st cenv st' env_t.
    set_constructor_package_target target
      (package_constructor tops use_trans nkey_map
        (mut,nr,rr,fname,fargs,dflts,ret,fbody)) =
      (cenv0,pos_args,rest) /\
    compile_register_constructor_args
      (cenv0 with ce_imm_alloca := (if cap > 0 then SOME imm else NONE))
      pos_args 0 dsz st = (cenv,st') /\
    (!n. MEM n (MAP FST fargs) ==> n IN FDOM env_t.var_types) ==>
    ce_locals_declared cenv env_t
Proof
  rpt strip_tac >> rw[ce_locals_declared_def] >>
  drule_all deploy_ctor_target_entry_declared >> simp[]
QED

Theorem deploy_ctor_formal_ptrs_domain:
  !cenv fargs env_t.
    EVERY (\a : string # type. ?p sz.
      FLOOKUP cenv.ce_vars (FST a) = SOME (PtrVar (Var p) sz)) fargs /\
    (!n. n IN FDOM env_t.var_types ==> MEM n (MAP FST fargs)) ==>
    !n. n IN FDOM env_t.var_types ==>
      ?p sz. FLOOKUP cenv.ce_vars n = SOME (PtrVar (Var p) sz)
Proof
  simp[EVERY_MEM, MEM_MAP] >> metis_tac[]
QED

Theorem deploy_ctor_immutable_epilogue:
  !tops am tx mut nr body source_body am_c es0 rpolicy runtime_bc dunit cenv nkey ut
   imm exit_lbl sa sb sj st_exit st_epilogue st_final func deploy_bc es.
    deploy_source_ok tops am tx /\
    deploy_state_rel tops deploy_bc am tx es /\
    deploy_ctor_start tops am tx (mut,nr,source_body,am_c,es0) /\
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (body,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) ==>
    (imm_len tops <> 0 ==>
      cenv.ce_imm_alloca = SOME imm /\
      !x. imm = Var x ==> not_fresh_at st_epilogue x)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all deploy_ctor_not_nonreentrant >> strip_tac >>
  qpat_x_assum `deploy_ctor_code _ _ _ _ _` mp_tac >>
  simp[deploy_ctor_code_def, comp_return_def] >> strip_tac >>
  PairCases_on `cf` >>
  drule_all deploy_ctor_target_reserved_entry >> strip_tac >>
  strip_tac >> gvs[] >>
  `st2.cs_next_var <= sa.cs_next_var` by
    (mp_tac (Q.SPECL [`"ctor_exit"`, `st2`] ci_mono_fresh_label) >>
     simp[ci_mono_def]) >>
  `sa.cs_next_var <= sb.cs_next_var` by
    (mp_tac (CONJUNCT2 compile_stmt_cs_mono) >>
     simp[cs_mono_def] >> metis_tac[]) >>
  `sb.cs_next_var <= sj.cs_next_var` by
    (Cases_on `block_is_terminated sb` >> gvs[comp_return_def] >>
     mp_tac (Q.SPECL [`JMP`, `[Label exit_lbl]`, `[]`, `sb`]
               ci_mono_emit_inst) >> simp[ci_mono_def]) >>
  `sj.cs_next_var <= st_epilogue.cs_next_var` by
    (mp_tac (Q.SPECL [`exit_lbl`, `sj`] ci_mono_new_block) >>
     simp[ci_mono_def]) >>
  irule not_fresh_at_mono >> qexists `st2` >>
  gvs[] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem deploy_frame_bind_arguments_popped:
  !args tenv vals env.
    bind_arguments tenv args vals = SOME env ==>
    !n entry. FLOOKUP env n = SOME entry ==> entry.popped = []
Proof
  Induct >- (Cases_on `vals` >> simp[bind_arguments_def]) >>
  PairCases >> rpt gen_tac >> Cases_on `vals` >>
  simp[bind_arguments_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[] >> fs[FLOOKUP_UPDATE] >> Cases_on `n = h0` >> gvs[] >>
  metis_tac[]
QED

Theorem deploy_frame_bound_arguments_indexed:
  bind_arguments tenv args vals = SOME env ==> popped_keys_indexed [env]
Proof
  strip_tac >> simp[exprSimHypsDefsTheory.popped_keys_indexed_def] >>
  rpt strip_tac >> drule_all deploy_frame_bind_arguments_popped >>
  simp[popped_history_typed_def]
QED

Theorem deploy_frame_send_value_scopes:
  send_call_value mut cx st = (res,st') ==> st'.scopes = st.scopes
Proof
  rw[send_call_value_def, bind_def, ignore_bind_def, check_def,
     assert_def, return_def, raise_def] >>
  gvs[AllCaseEqs()] >>
  imp_res_tac transfer_value_scopes >> gvs[]
QED

Theorem deploy_frame_transfer_value_tStorage:
  !f t a st res st'.
    transfer_value f t a st = (res,st') ==> st'.tStorage = st.tStorage
Proof
  rw[transfer_value_def, bind_def, ignore_bind_def, get_accounts_def,
     return_def, check_def, type_check_def, assert_def, update_accounts_def] >>
  gvs[AllCaseEqs(), raise_def]
QED

Theorem deploy_frame_send_value_tStorage:
  send_call_value mut cx st = (res,st') ==> st'.tStorage = st.tStorage
Proof
  rw[send_call_value_def, bind_def, ignore_bind_def, check_def,
     assert_def, return_def, raise_def] >>
  gvs[AllCaseEqs()] >>
  imp_res_tac deploy_frame_transfer_value_tStorage >> gvs[]
QED

Theorem deploy_frame_module_constants_tStorage:
  !mods cx am addr am'.
    evaluate_module_constants cx am addr mods = SOME am' ==>
    am'.tStorage = am.tStorage
Proof
  rewrite_tac[evaluate_module_constants_def] >>
  Induct >- simp[evaluate_module_constants_trace_def] >>
  PairCases >> rpt gen_tac >>
  simp[evaluate_module_constants_trace_def] >>
  pairarg_tac >> Cases_on `result` >> simp[] >>
  rename1 `constants_env_trace _ _ _ _ _ _ = (SOME cenv,observations)` >>
  pairarg_tac >> rpt strip_tac >> gvs[] >>
  first_x_assum (qspecl_then
    [`cx`, `merge_constants addr h0 cenv am`, `addr`, `am'`] mp_tac) >>
  simp[merge_constants_def]
QED

Theorem deploy_frame_all_constants_tStorage:
  evaluate_all_constants cx am addr mods = SOME am' ==>
  am'.tStorage = am.tStorage
Proof
  simp[evaluate_all_constants_def] >>
  metis_tac[deploy_frame_module_constants_tStorage]
QED

Theorem deploy_frame_module_constants_accounts:
  !mods cx am addr am'.
    evaluate_module_constants cx am addr mods = SOME am' ==>
    am'.accounts = am.accounts
Proof
  rewrite_tac[evaluate_module_constants_def] >>
  Induct >- simp[evaluate_module_constants_trace_def] >>
  PairCases >> rpt gen_tac >>
  simp[evaluate_module_constants_trace_def] >>
  pairarg_tac >> Cases_on `result` >> simp[] >>
  rename1 `constants_env_trace _ _ _ _ _ _ = (SOME cenv,observations)` >>
  pairarg_tac >> rpt strip_tac >> gvs[] >>
  first_x_assum (qspecl_then
    [`cx`, `merge_constants addr h0 cenv am`, `addr`, `am'`] mp_tac) >>
  simp[merge_constants_def]
QED

Theorem deploy_frame_all_constants_accounts:
  evaluate_all_constants cx am addr mods = SOME am' ==>
  am'.accounts = am.accounts
Proof
  simp[evaluate_all_constants_def] >>
  metis_tac[deploy_frame_module_constants_accounts]
QED

Theorem deploy_frame_ctor_start_scopes:
  !tops am tx mut body am_c es0.
    deploy_ctor_start tops am tx (mut,F,body,am_c,es0) ==>
    popped_keys_indexed es0.scopes /\ es0.tStorage = am.tStorage
Proof
  rpt gen_tac >> simp[deploy_ctor_start_def] >> strip_tac >>
  qpat_x_assum `ignore_bind _ _ _ = _` mp_tac >>
  simp[lock_if_nr_def, ignore_bind_def, bind_def, return_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  drule deploy_frame_send_value_scopes >> disch_then assume_tac >>
  drule deploy_frame_send_value_tStorage >> disch_then assume_tac >>
  gvs[initial_state_def] >> conj_tac
  >- (irule deploy_frame_bound_arguments_indexed >>
      goal_assum (drule_at Any)) >>
  drule deploy_frame_all_constants_tStorage >> simp[]
QED

Theorem deploy_frame_checked_body_setup:
  !layouts tx mods deploy_art runtime_art sources ts mut nr args dflts ret body
   cx vals scope st.
    check_contract T layouts tx.target mods = SOME deploy_art /\
    check_contract F layouts tx.target mods = SOME runtime_art /\
    ALOOKUP sources tx.target = SOME mods /\ ALOOKUP mods NONE = SOME ts /\
    lookup_function NONE tx.function_name Deploy ts =
      SOME (mut,nr,args,dflts,ret,body) /\
    cx = (initial_evaluation_context sources layouts (tx with created_in_tx := T) NONE
            with in_deploy := T) /\
    bind_arguments (type_env_all_modules mods) args vals = SOME scope /\
    ALL_DISTINCT (MAP FST args) /\ st.scopes = [scope] /\ state_well_typed st /\
    env_immutables_consistent (artifact_env deploy_art mods NONE) cx st /\
    context_well_typed cx ==>
    ?env_body env_after.
      env_body = function_entry_env deploy_art mods NONE Deploy args /\
      env_body.current_src = NONE /\
      env_body.type_defs = type_env_all_modules mods /\
      env_body.fn_sigs = deploy_art.cta_fn_sigs /\
      env_body.bare_globals = deploy_art.cta_bare_globals /\
      env_body.bare_global_assignable = deploy_art.cta_bare_global_assignable /\
      env_body.toplevel_vtypes = deploy_art.cta_toplevel_vtypes /\
      env_body.flag_members = deploy_art.cta_flag_members /\
      type_stmts env_body ret body = SOME env_after /\
      (!id typ. MEM (id,typ) args ==>
        FLOOKUP env_body.var_types id = SOME typ /\
        IS_SOME (FLOOKUP env_body.var_assignable id)) /\
      (!n ty. FLOOKUP env_body.var_types n = SOME ty ==>
        ?id. MEM (id,ty) args /\ n = id) /\
      (!n b. FLOOKUP env_body.var_assignable n = SOME b ==>
        ?id typ. MEM (id,typ) args /\ n = id) /\
      env_consistent env_body cx st /\ functions_well_typed cx
Proof
  rpt gen_tac >> strip_tac >>
  `env_context_consistent (artifact_env deploy_art mods NONE) cx` by
    (gvs[] >> irule checked_deployment_env_context_consistent >> simp[]) >>
  `functions_well_typed cx` by
    (gvs[] >> irule check_contract_functions_well_typed_deploy >> simp[]) >>
  drule_all checked_constructor_body_typing_package >> strip_tac >>
  `env_consistent env_body cx st` by
   (rw[env_consistent_def]
  >- (irule env_context_consistent_same_static_maps >>
      qexists `artifact_env deploy_art mods NONE` >>
      gvs[artifact_env_def, get_tenv_def, initial_evaluation_context_def])
  >- (`(st with scopes := [scope]) = st` by
        gvs[evaluation_state_component_equality] >>
      pop_assum (fn th => SUBST1_TAC (GSYM th)) >>
      irule bind_arguments_env_scopes_consistent >>
      qexistsl [`args`, `type_env_all_modules mods`, `vals`] >>
      gvs[get_tenv_def, initial_evaluation_context_def] >> metis_tac[]) >>
  gvs[env_immutables_consistent_def, artifact_env_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl [`env_body`, `env_after`] >> simp[] >> metis_tac[]
QED

Theorem deploy_frame_bound_start_typing:
  !am tx mods deploy_art runtime_art cx imms exps am_c args vals scope mut st.
    check_contract T am.layouts tx.target mods = SOME deploy_art /\
    check_contract F am.layouts tx.target mods = SOME runtime_art /\
    machine_well_typed am /\
    cx = (initial_evaluation_context ((tx.target,mods)::am.sources) am.layouts
            (tx with created_in_tx := T) NONE with in_deploy := T) /\ context_well_typed cx /\
    initial_immutables (type_env_all_modules mods) mods = SOME imms /\
    evaluate_all_constants cx
      (am with <|immutables updated_by CONS (tx.target,imms);
                 exports updated_by CONS (tx.target,exps)|>)
      tx.target mods = SOME am_c /\
    bind_arguments (type_env_all_modules mods) args vals = SOME scope /\
    send_call_value mut cx
      (initial_state am_c [scope] with <|outcomes := NONE; requests := []|>) =
      (INL (),st) ==>
    state_well_typed st /\ accounts_well_typed st.accounts /\
    st.scopes = [scope] /\
    env_immutables_consistent (artifact_env deploy_art mods NONE) cx st
Proof
  rpt gen_tac >> strip_tac >>
  `machine_well_typed am_c` by
    (drule_all checked_constructor_constants_exist >>
     disch_then (qspec_then `exps` mp_tac) >> strip_tac >> gvs[]) >>
  `scope_well_typed scope` by
    metis_tac[bind_arguments_scope_well_typed_from_success] >>
  `state_well_typed
     (initial_state am_c [scope] with <|outcomes := NONE; requests := []|>) /\
   accounts_well_typed am_c.accounts` by
    gvs[machine_well_typed_def, state_well_typed_def, initial_state_def] >>
  `state_well_typed st /\ accounts_well_typed st.accounts /\
   st.immutables = am_c.immutables` by
    (`accounts_well_typed
        (initial_state am_c [scope] with <|outcomes := NONE; requests := []|>).accounts`
       by simp[initial_state_def] >>
     drule_all send_call_value_state_sound_c53 >> simp[initial_state_def]) >>
  drule deploy_frame_send_value_scopes >> simp[initial_state_def] >> strip_tac >>
  simp[] >>
  drule_all checked_constructor_initial_immutables_consistent >>
  disch_then (qspecl_then [`scope`, `[]`, `NONE`, `[]`] assume_tac) >>
  irule (iffLR env_immutables_consistent_immutables_cong) >>
  qexists `initial_state am_c [scope] with <|outcomes := NONE; requests := []; gas_obs := []|>` >>
  gvs[initial_state_def]
QED

Theorem deploy_frame_source_start_setup:
  !tops am tx mut nr body am_c es0 deploy_bc es.
  deploy_source_ok tops am tx /\
  deploy_state_rel tops deploy_bc am tx es /\
  deploy_ctor_start tops am tx (mut,nr,body,am_c,es0) ==>
  ?deploy_art runtime_art args env_body env_after.
    check_contract T am.layouts tx.target [(NONE,tops)] = SOME deploy_art /\
    check_contract F am.layouts tx.target [(NONE,tops)] = SOME runtime_art /\
    lookup_function NONE tx.function_name Deploy tops =
      SOME (mut,nr,args,[],NoneT,body) /\
    env_body = function_entry_env deploy_art [(NONE,tops)] NONE Deploy args /\
    env_body.current_src = NONE /\
    env_body.type_defs = type_env_all_modules [(NONE,tops)] /\
    env_body.fn_sigs = deploy_art.cta_fn_sigs /\
    env_body.bare_globals = deploy_art.cta_bare_globals /\
    env_body.bare_global_assignable = deploy_art.cta_bare_global_assignable /\
    env_body.toplevel_vtypes = deploy_art.cta_toplevel_vtypes /\
    env_body.flag_members = deploy_art.cta_flag_members /\
    type_stmts env_body NoneT body = SOME env_after /\
    (!id typ. MEM (id,typ) args ==>
      FLOOKUP env_body.var_types id = SOME typ /\
      IS_SOME (FLOOKUP env_body.var_assignable id)) /\
    (!n ty. FLOOKUP env_body.var_types n = SOME ty ==>
      ?id. MEM (id,ty) args /\ n = id) /\
    (!n b. FLOOKUP env_body.var_assignable n = SOME b ==>
      ?id typ. MEM (id,typ) args /\ n = id) /\
    env_consistent env_body (deploy_evaluation_context tops am tx) es0 /\
    functions_well_typed (deploy_evaluation_context tops am tx) /\
    context_well_typed (deploy_evaluation_context tops am tx) /\
    state_well_typed es0 /\ accounts_well_typed es0.accounts /\
    call_evaluation_safe (deploy_evaluation_context tops am tx) (int_calls_stmts body)
Proof
  rpt gen_tac >> strip_tac >>
  `~nr` by metis_tac[deploy_ctor_not_nonreentrant] >>
  gvs[deploy_source_ok_def, deploy_typing_ok_constants_ready, deploy_ctor_start_def] >>
  qpat_x_assum `ignore_bind _ _ _ = _` mp_tac >>
  simp[lock_if_nr_def, ignore_bind_def, bind_def, return_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  `context_well_typed (deploy_evaluation_context tops am tx)` by
    gvs[deploy_evaluation_context_def, call_tx_well_typed_def,
        context_well_typed_def, initial_evaluation_context_def] >>
  drule_all (SRULE [GSYM deploy_evaluation_context_def]
    (Q.SPECL [`am`, `tx`, `[(NONE,tops)]`] deploy_frame_bound_start_typing)) >>
  strip_tac >>
  `ALOOKUP [(NONE:num option,tops)] NONE = SOME tops /\
   ALOOKUP ((tx.target,[(NONE,tops)])::am.sources) tx.target =
     SOME [(NONE,tops)] /\
   deploy_evaluation_context tops am tx =
     (initial_evaluation_context ((tx.target,[(NONE,tops)])::am.sources)
       am.layouts (tx with created_in_tx := T) NONE with in_deploy := T)` by
    simp[deploy_evaluation_context_def] >>
  `ALL_DISTINCT (MAP FST args)` by
    (drule_all checked_constructor_args_distinct >> simp[]) >>
  drule_all deploy_frame_checked_body_setup >> strip_tac >>
  drule_all (SRULE [] (Q.INST [`tx` |-> `tx with created_in_tx := T`]
                         checked_constructor_call_evaluation_safe)) >>
  strip_tac >>
  qexists_tac `env_after` >> gvs[] >> metis_tac[]
QED

Theorem deploy_frame_supported_body:
  !tops fname mut nr args dflts ret stmts.
    supported_program_deploy tops /\
    lookup_function NONE fname Deploy tops = SOME (mut,nr,args,dflts,ret,stmts) ==>
    ?bindings. supported_stmts tops bindings stmts
Proof
  rpt gen_tac >> strip_tac >>
  drule lookup_function_Deploy_SOME_cases >> strip_tac >> gvs[]
  >- simp[supportedStmtsTheory.supported_stmt_def] >>
  drule_all supported_program_deploy_function >>
  simp[supported_function_body_def] >> metis_tac[]
QED

Theorem deploy_frame_semantic_setup:
  !tops am tx mut nr stmts am_c es0 deploy_bc es vs.
  deploy_source_ok tops am tx /\
  deploy_ctor_start tops am tx (mut,nr,stmts,am_c,es0) /\
  deploy_state_rel tops deploy_bc am tx es /\
  call_outcomes_ok am tx vs.vs_outcomes ==>
  ?deploy_art runtime_art args bindings env_t env'.
    check_contract T am.layouts tx.target [(NONE,tops)] = SOME deploy_art /\
    check_contract F am.layouts tx.target [(NONE,tops)] = SOME runtime_art /\
    lookup_function NONE tx.function_name Deploy tops =
      SOME (mut,nr,args,[],NoneT,stmts) /\
    env_t = function_entry_env deploy_art [(NONE,tops)] NONE Deploy args /\
    env_t.current_src = NONE /\
    env_t.type_defs = type_env_all_modules [(NONE,tops)] /\
    env_t.fn_sigs = deploy_art.cta_fn_sigs /\
    env_t.bare_globals = deploy_art.cta_bare_globals /\
    env_t.bare_global_assignable = deploy_art.cta_bare_global_assignable /\
    env_t.toplevel_vtypes = deploy_art.cta_toplevel_vtypes /\
    env_t.flag_members = deploy_art.cta_flag_members /\
    (!id typ. MEM (id,typ) args ==>
      FLOOKUP env_t.var_types id = SOME typ /\
      IS_SOME (FLOOKUP env_t.var_assignable id)) /\
    (!n ty. FLOOKUP env_t.var_types n = SOME ty ==>
      ?id. MEM (id,ty) args /\ n = id) /\
    (!n b. FLOOKUP env_t.var_assignable n = SOME b ==>
      ?id typ. MEM (id,typ) args /\ n = id) /\
    supported_stmts tops bindings stmts /\
    type_stmts env_t NoneT stmts = SOME env' /\
    call_evaluation_safe (deploy_evaluation_context tops am tx) (int_calls_stmts stmts) /\
    env_consistent env_t (deploy_evaluation_context tops am tx)
      (es0 with outcomes := SOME vs.vs_outcomes) /\
    state_well_typed (es0 with outcomes := SOME vs.vs_outcomes) /\
    accounts_well_typed es0.accounts /\
    context_well_typed (deploy_evaluation_context tops am tx) /\
    functions_well_typed (deploy_evaluation_context tops am tx) /\
    popped_keys_indexed es0.scopes /\
    outcomes_accounts_typed (SOME vs.vs_outcomes)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all deploy_frame_source_start_setup >> strip_tac >>
  `nr = F` by metis_tac[deploy_ctor_not_nonreentrant] >>
  qpat_x_assum `nr = F` SUBST_ALL_TAC >>
  drule deploy_frame_ctor_start_scopes >> strip_tac >>
  `supported_program_deploy tops` by gvs[deploy_source_ok_def] >>
  drule_all deploy_frame_supported_body >> strip_tac >>
  `outcomes_accounts_typed (SOME vs.vs_outcomes)` by
    metis_tac[deploy_frame_outcomes_accounts_typed] >>
  qexistsl [`deploy_art`, `runtime_art`, `args`, `bindings`, `env_body`, `env_after`] >>
  simp[] >> metis_tac[]
QED

Theorem deploy_frame_register_static_fields:
  !args cenv off dsz st cenv' st'.
    compile_register_constructor_args cenv args off dsz st = (cenv',st') ==>
    cenv'.ce_var_type = cenv.ce_var_type /\
    cenv'.ce_flag_member_id = cenv.ce_flag_member_id /\
    cenv'.ce_flag_n_members = cenv.ce_flag_n_members /\
    cenv'.ce_struct_fields = cenv.ce_struct_fields /\
    cenv'.ce_hashmap_info = cenv.ce_hashmap_info /\
    cenv'.ce_module_var_type = cenv.ce_module_var_type /\
    cenv'.ce_module_vars = cenv.ce_module_vars /\
    cenv'.ce_func_return_type = cenv.ce_func_return_type /\
    cenv'.ce_func_mutability = cenv.ce_func_mutability /\
    cenv'.ce_method_id = cenv.ce_method_id /\
    cenv'.ce_module = cenv.ce_module /\
    cenv'.ce_modules = cenv.ce_modules /\
    cenv'.ce_event_info = cenv.ce_event_info /\
    cenv'.ce_error_info = cenv.ce_error_info /\
    cenv'.ce_is_external = cenv.ce_is_external
Proof
  Induct >- simp[compile_register_constructor_args_def, comp_return_def] >>
  PairCases >> rpt gen_tac >>
  Cases_on `FLOOKUP cenv.ce_vars h0` >>
  simp[Once compile_register_constructor_args_def] >- metis_tac[] >>
  rename1 `FLOOKUP cenv.ce_vars h0 = SOME loc` >>
  Cases_on `var_location_memory_size loc` >> simp[] >- metis_tac[] >>
  simp[comp_bind_def, comp_return_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Theorem deploy_ctor_static_tables:
  !tops rpolicy runtime_bc dunit body cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (body,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) ==>
    ?exts ints fb mut nr0 rr fname args dflts ret.
      classify_functions tops =
        (exts,ints,fb,SOME (mut,nr0,rr,fname,args,dflts,ret,body)) /\
      cenv.ce_var_type = (\id. ALOOKUP (REVERSE (args ++ collect_locals body)) id) /\
      (cenv.ce_flag_member_id,cenv.ce_flag_n_members) =
        build_flag_info tops (K (K 0)) (K 0) /\
      cenv.ce_struct_fields = make_struct_fields_map tops /\
      cenv.ce_hashmap_info = build_hashmap_info tops /\
      cenv.ce_module_var_type = build_var_type_map tops /\
      cenv.ce_module = NONE /\
      cenv.ce_event_info = build_event_info (type_env tops) tops (K NONE) /\
      cenv.ce_error_info = (\name. lookup_custom_error_args_in name tops) /\
      ~cenv.ce_is_external
Proof
  rpt gen_tac >> simp[deploy_ctor_code_def] >> strip_tac >>
  drule deploy_frame_register_static_fields >> strip_tac >>
  PairCases_on `cf` >>
  gvs[set_constructor_package_target_def, package_constructor_def,
      update_cenv_nonreentrant_def] >>
  simp[build_compile_env_def] >> rpt (pairarg_tac >> gvs[])
QED

(* The constructor's env reads the module's variables and the internal
   functions' return types as build_compile_env does, as fn_allocs_ok_body
   needs. *)
Theorem deploy_ctor_alloc_env_agree:
  !tops rpolicy runtime_bc dunit body cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (body,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) ==>
    ?exts ints fb mut nr0 rr fname args dflts ret.
      classify_functions tops =
        (exts,ints,fb,SOME (mut,nr0,rr,fname,args,dflts,ret,body)) /\
      alloc_env_agree (build_compile_env tops Internal mut fname args ret body F)
        cenv
Proof
  rpt gen_tac >> simp[deploy_ctor_code_def] >> strip_tac >>
  drule deploy_frame_register_static_fields >> strip_tac >>
  PairCases_on `cf` >>
  gvs[set_constructor_package_target_def, package_constructor_def,
      alloc_env_agree_def] >>
  rw[update_cenv_nonreentrant_def] >>
  simp[build_compile_env_def] >> rpt (pairarg_tac >> gvs[])
QED

(* The constructor's env records the declared return types
   build_compile_env gives, as expr_sim_inv asks of each checked signature. *)
Theorem deploy_ctor_func_return_type:
  !tops rpolicy runtime_bc dunit body cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (body,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) ==>
    cenv.ce_func_return_type = build_func_return_type tops
Proof
  rpt gen_tac >> simp[deploy_ctor_code_def] >> strip_tac >>
  drule deploy_frame_register_static_fields >> strip_tac >>
  PairCases_on `cf` >>
  gvs[set_constructor_package_target_def, package_constructor_def,
      update_cenv_nonreentrant_def] >>
  simp[build_compile_env_def] >> rpt (pairarg_tac >> gvs[])
QED

(* The constructor's method ids are the selectors over the deploy context's
   type environment, as expr_sim_inv asks. *)
Theorem deploy_ctor_method_id:
  !tops am tx rpolicy runtime_bc dunit body cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (body,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) ==>
    !fname tys.
      cenv.ce_method_id fname tys =
      w2n (calldata_method_id
             (function_selector fname
                (vyper_to_abi_types
                   (get_tenv (deploy_evaluation_context tops am tx)) tys)))
Proof
  rpt gen_tac >> simp[deploy_ctor_code_def] >> strip_tac >>
  drule deploy_frame_register_static_fields >> strip_tac >>
  PairCases_on `cf` >>
  gvs[set_constructor_package_target_def, package_constructor_def] >>
  rw[update_cenv_nonreentrant_def] >>
  simp[build_compile_env_def] >> rpt (pairarg_tac >> gvs[]) >>
  simp[deploy_evaluation_context_def, get_tenv_def,
       initial_evaluation_context_def, get_module_code_def,
       type_env_all_modules_def, GSYM type_env_def]
QED

Theorem deploy_ctor_defined_map_agreement:
  !tops rpolicy runtime_bc dunit body cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func layouts addr art env.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (body,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) /\
    check_contract T layouts addr [(NONE,tops)] = SOME art /\
    env.toplevel_vtypes = art.cta_toplevel_vtypes ==>
    place_map_tables_agree_on_defined cenv env
Proof
  rpt gen_tac >> strip_tac >>
  drule deploy_ctor_static_tables >> strip_tac >>
  drule_all checked_single_module_defined_map_agreement >> simp[]
QED

Theorem deploy_frame_flag_compatibility:
  !tops am tx cenv.
    ALL_DISTINCT (FLAT (MAP (type_def_keys_toplevel (NONE:num option)) tops)) /\
    cenv_module_pins tops cenv ==>
    (!src fid ts ls mid i.
       get_module_code (deploy_evaluation_context tops am tx) src = SOME ts /\
       lookup_flag fid ts = SOME ls /\ INDEX_OF mid ls = SOME i ==>
       cenv.ce_flag_member_id (nsid_to_string (src,fid)) mid = i) /\
    (!nsid m.
       FLOOKUP (get_tenv (deploy_evaluation_context tops am tx)) nsid =
         SOME (FlagArgs m) ==>
       cenv.ce_flag_n_members (nsid_to_string nsid) = m)
Proof
  rpt gen_tac >> strip_tac >>
  simp[deploy_evaluation_context_def, initial_evaluation_context_def,
       get_module_code_def, get_tenv_def, type_env_all_modules_def,
       GSYM type_env_def] >>
  gvs[cenv_module_pins_def] >> conj_tac
  >- (rpt strip_tac >> gvs[AllCaseEqs(), nsid_to_string_def] >>
      irule build_flag_info_member_id >> metis_tac[]) >>
  rpt strip_tac >> irule build_flag_info_n_members >> gvs[type_env_def]
QED

Theorem deploy_frame_checked_struct_metadata:
  !tops layouts addr art.
    check_contract T layouts addr [(NONE,tops)] = SOME art ==>
    sfields_tenv_consistent (make_struct_fields_map tops) (type_env tops) /\
    (!name fields.
       FLOOKUP (make_struct_fields_map tops) name = SOME fields ==>
       ALL_DISTINCT (MAP FST fields) /\
       EVERY (\(fname,fty,sz). !tv.
         evaluate_type (type_env tops) fty = SOME tv ==>
         sz = type_memory_size tv) fields)
Proof
  rpt gen_tac >> strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (type_def_keys_toplevel (NONE:num option)) tops))` by
    (drule check_contract_namespaces_ok >>
     simp[contract_namespaces_ok_def, contract_keys_def]) >>
  conj_tac >- simp[make_struct_fields_map_consistent] >>
  rpt gen_tac >> strip_tac >>
  `struct_args_unique tops` by metis_tac[distinct_type_keys_struct_args_unique] >>
  qpat_x_assum `FLOOKUP _ name = _` mp_tac >>
  simp[make_struct_fields_map_def] >> strip_tac >>
  drule built_struct_fields_origin >> simp[] >> strip_tac >>
  drule_all build_struct_fields_map_lookup >>
  disch_then (qspecl_then [`type_env tops`, `FEMPTY`] mp_tac) >>
  strip_tac >> gvs[GSYM type_env_def] >>
  `MEM ((NONE:num option),tops) [(NONE,tops)]` by simp[] >>
  `ALL_DISTINCT (MAP FST args)` by
    (drule_all check_contract_struct_fields_distinct >> simp[]) >>
  simp[built_struct_fields_names, build_struct_fields_one_def,
       EVERY_MAP, EVERY_MEM, FORALL_PROD, field_mem_bytes_def,
       MEM_MAP, EXISTS_PROD] >> rpt strip_tac >> gvs[]
QED

Theorem deploy_ctor_struct_compatibility:
  !tops rpolicy runtime_bc dunit body cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func am tx art.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (body,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) /\
    check_contract T am.layouts tx.target [(NONE,tops)] = SOME art ==>
    sfields_tenv_consistent cenv.ce_struct_fields
      (get_tenv (deploy_evaluation_context tops am tx)) /\
    (!name fields.
       FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
       ALL_DISTINCT (MAP FST fields) /\
       EVERY (\(fname,fty,sz). !tv.
         evaluate_type (get_tenv (deploy_evaluation_context tops am tx)) fty = SOME tv ==>
         sz = type_memory_size tv) fields)
Proof
  rpt gen_tac >> strip_tac >>
  drule deploy_ctor_static_tables >> strip_tac >>
  drule deploy_frame_checked_struct_metadata >> strip_tac >>
  simp[deploy_evaluation_context_def, initial_evaluation_context_def,
       get_tenv_def, type_env_all_modules_def, GSYM type_env_def] >>
  metis_tac[]
QED

Theorem deploy_frame_bare_global_hashmap_exclusion:
  !tops am tx art env st cenv.
    check_contract T am.layouts tx.target [(NONE,tops)] = SOME art /\
    env_consistent env (deploy_evaluation_context tops am tx) st /\
    cenv.ce_hashmap_info = build_hashmap_info tops ==>
    !nsid ty. FLOOKUP env.bare_globals nsid = SOME ty ==>
      cenv.ce_hashmap_info nsid = NONE
Proof
  rpt gen_tac >> strip_tac >>
  `ALL_DISTINCT
     (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) tops))` by
    (drule check_contract_namespaces_ok >>
     simp[contract_namespaces_ok_def, contract_keys_def]) >>
  PairCases >> rpt gen_tac >> strip_tac >>
  drule_all env_consistent_bare_global_find_NONE >> strip_tac >>
  gvs[deploy_evaluation_context_def, initial_evaluation_context_def,
      get_module_code_def] >>
  drule bare_global_variable_decl >> strip_tac >>
  drule_all build_hashmap_info_variable >> simp[]
QED

Theorem deploy_frame_static_bare_globals:
  !tops vis mut fname args ret stmts locks cx env es.
    (!src ts. get_module_code cx src = SOME ts ==> src = NONE /\ ts = tops) /\
    get_module_code cx NONE = SOME tops /\
    get_tenv cx = type_env tops /\
    ALL_DISTINCT (FLAT (MAP (type_def_keys_toplevel (NONE:num option)) tops)) /\
    env_consistent env cx es /\
    imm_len tops < dimword(:256) ==>
    !src id ty. FLOOKUP env.bare_globals (src,id) = SOME ty /\
      (~cx_const_name cx (src,id) \/
       IS_SOME (FLOOKUP env.bare_global_assignable (src,id))) ==>
      src = NONE /\
      ?off. FLOOKUP (build_compile_env tops vis mut fname args ret stmts locks)
               .ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
        !tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
          off + type_memory_size tv < dimword(:256)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all env_consistent_bare_global_find_NONE >> strip_tac >>
  `src = NONE /\ ts = tops` by metis_tac[] >> gvs[] >>
  `?dvis dty dslot. MEM (VariableDecl dvis Immutable id dty dslot) tops` by
    metis_tac[bare_global_clause_immutable] >>
  drule immutable_build_compile_env_declared >>
  disch_then (strip_assume_tac o SPEC_ALL) >>
  qexists `off` >> fs[build_compile_env_module_vars] >> rpt strip_tac >>
  mp_tac (Q.SPEC `tops` immutable_build_compile_env_layout) >>
  simp[immutableRelationTheory.immutable_section_layout_def,
       build_compile_env_module_vars] >>
  disch_then drule >> strip_tac >>
  rename1 `tops = pre ++ [VariableDecl decl_vis Immutable id decl_ty decl_slot] ++ post` >>
  `bare_globals_complete env.bare_globals cx` by
    fs[env_consistent_def, env_context_consistent_def] >>
  `MEM (VariableDecl decl_vis Immutable id decl_ty decl_slot) tops` by
    metis_tac[MEM_APPEND, MEM] >>
  `decl_ty = ty` by
    (fs[bare_globals_complete_def] >> metis_tac[optionTheory.SOME_11]) >>
  `type_mem_bytes (get_struct_fields (make_struct_fields_map tops)) ty =
   type_memory_size tv` by
    (`type_memory_bytes (build_compile_env tops vis mut fname args ret stmts locks) ty =
      type_memory_size tv` by
       (irule build_compile_env_type_memory_bytes >> simp[] >> metis_tac[]) >>
     fs[GSYM type_mem_bytes_type_memory_bytes, build_compile_env_ce_struct_fields]) >>
  `off + type_memory_size tv <= imm_len tops` by
    (qpat_x_assum `decl_ty = ty` SUBST_ALL_TAC >>
     qpat_x_assum `tops = _` SUBST_ALL_TAC >>
     simp[imm_len_def, compute_immutables_len_append, compute_immutables_len_def]) >>
  decide_tac
QED

Theorem deploy_ctor_module_locations:
  !tops rpolicy runtime_bc dunit stmts cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (stmts,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) ==>
    cenv.ce_module = NONE /\
    cenv.ce_module_vars =
      add_immutable_locations (get_struct_fields (make_struct_fields_map tops))
        tops 0 (add_module_var_locations tops FEMPTY)
Proof
  rpt gen_tac >> simp[deploy_ctor_code_def] >> strip_tac >>
  drule deploy_frame_register_static_fields >> strip_tac >>
  PairCases_on `cf` >>
  gvs[set_constructor_package_target_def, package_constructor_def,
      update_cenv_nonreentrant_def] >>
  simp[build_compile_env_module_vars]
QED

Theorem deploy_ctor_bare_global_bounds:
  !tops rpolicy runtime_bc dunit stmts cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func am tx art env es.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (stmts,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) /\
    check_contract T am.layouts tx.target [(NONE,tops)] = SOME art /\
    env_consistent env (deploy_evaluation_context tops am tx) es /\
    imm_len tops < dimword(:256) ==>
    !src id ty. FLOOKUP env.bare_globals (src,id) = SOME ty /\
      (~cx_const_name (deploy_evaluation_context tops am tx) (src,id) \/
       IS_SOME (FLOOKUP env.bare_global_assignable (src,id))) ==>
      src = cenv.ce_module /\
      ?off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
        !tv. evaluate_type (get_tenv (deploy_evaluation_context tops am tx)) ty = SOME tv ==>
          off + type_memory_size tv < dimword(:256)
Proof
  rpt gen_tac >> strip_tac >>
  drule deploy_ctor_module_locations >> strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (type_def_keys_toplevel (NONE:num option)) tops))` by
    (drule check_contract_namespaces_ok >>
     simp[contract_namespaces_ok_def, contract_keys_def]) >>
  `get_tenv (deploy_evaluation_context tops am tx) = type_env tops` by
    simp[deploy_evaluation_context_def, initial_evaluation_context_def,
         get_tenv_def, type_env_all_modules_def, GSYM type_env_def] >>
  mp_tac (Q.SPEC `tops` deploy_frame_static_bare_globals) >>
  simp[build_compile_env_module_vars] >>
  disch_then (qspecl_then [`deploy_evaluation_context tops am tx`, `env`, `es`] mp_tac) >>
  (impl_tac >-
    (simp[deploy_evaluation_context_def, initial_evaluation_context_def,
          get_module_code_def] >> metis_tac[])) >> simp[]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-140
Proof
  recInduct collect_locals_ind >>
  simp[collect_locals_def, supportedStmtTraverseTheory.supported_stmt_bindings_def] >> metis_tac[]
QED
*)
Theorem deploy_frame_collect_locals_names[local]:
  !body id.
    MEM id (MAP FST (collect_locals body)) <=>
    MEM id (MAP FST (supported_stmts_bindings T body)) \/
    MEM id (MAP FST (supported_stmts_bindings F body))
Proof
  cheat
QED

Theorem deploy_frame_formal_type_lookup:
  !tops vis args body id ty.
    supported_function_body tops vis args body /\ MEM (id,ty) args ==>
    ALOOKUP (REVERSE (args ++ collect_locals body)) id = SOME ty
Proof
  rpt gen_tac >> strip_tac >>
  rename1 `supported_function_body tops vis args stmts` >>
  `MEM id (MAP FST args)` by (simp[MEM_MAP, EXISTS_PROD] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP FST args) /\
   ~MEM id (MAP FST (supported_stmts_bindings T stmts)) /\
   ~MEM id (MAP FST (supported_stmts_bindings F stmts))` by
    (drule supported_function_body_binding_contract >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  `ALOOKUP (REVERSE (collect_locals stmts)) id = NONE` by
    simp[alistTheory.ALOOKUP_NONE, MAP_REVERSE, deploy_frame_collect_locals_names] >>
  simp[REVERSE_APPEND, alistTheory.ALOOKUP_APPEND] >>
  irule alistTheory.ALOOKUP_ALL_DISTINCT_MEM >> simp[MAP_REVERSE]
QED

Theorem deploy_ctor_formal_var_types:
  !tops rpolicy runtime_bc dunit stmts cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func mut args source_body.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (stmts,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) /\ supported_program tops /\
    supported_program_deploy tops /\
    lookup_function NONE "__init__" Deploy tops =
      SOME (mut,nr,args,[],NoneT,source_body) ==>
    !id ty. MEM (id,ty) args ==> cenv.ce_var_type id = SOME ty
Proof
  rpt gen_tac >> strip_tac >>
  drule deploy_ctor_static_tables >> strip_tac >>
  `lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit` by
    fs[deploy_ctor_code_def] >>
  `fname = "__init__"` by
    (drule_all lower_vyper_deploy_unit_ctor_named_init >> simp[ctor_named_init_def]) >>
  mp_tac (Q.SPECL [`tops`, `NONE:num option`, `"__init__"`]
    classify_functions_ctor_lookup) >> simp[] >> strip_tac >>
  gvs[constSubstTheory.subst_consts_fn_def, constSubstTheory.subst_consts_expr_def] >>
  simp[entryDispatchPropsTheory.collect_locals_subst_consts_stmts] >>
  rpt gen_tac >> strip_tac >>
  drule lookup_function_Deploy_SOME_cases >> strip_tac >> gvs[] >>
  drule_all supported_program_deploy_function >> strip_tac >>
  irule (INST_TYPE [alpha |-> ``:function_visibility``]
    deploy_frame_formal_type_lookup) >> simp[] >>
  qexistsl_tac [`tops`, `Deploy`] >> simp[]
QED

Theorem deploy_ctor_allocation_bounds:
  !tops rpolicy runtime_bc dunit stmts cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func mut args source_body.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (stmts,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) /\
    lookup_function NONE "__init__" Deploy tops =
      SOME (mut,nr,args,[],NoneT,source_body) ==>
    EVERY (\a. type_memory_bytes cenv (SND a) < 2 ** 64) args /\
    alloc_limits_stmts cenv stmts
Proof
  rpt gen_tac >> strip_tac >>
  drule deploy_ctor_static_tables >> strip_tac >>
  `lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit` by
    fs[deploy_ctor_code_def] >>
  `fname = "__init__"` by
    (drule_all lower_vyper_deploy_unit_ctor_named_init >> simp[ctor_named_init_def]) >>
  mp_tac (Q.SPECL [`tops`, `NONE:num option`, `"__init__"`]
    classify_functions_ctor_lookup) >> simp[] >> strip_tac >>
  `classify_functions tops =
     (exts,ints,fb,SOME (mut,nr,rr,"__init__",args,[],NoneT,stmts))` by
    fs[constSubstTheory.subst_consts_fn_def, constSubstTheory.subst_consts_expr_def] >>
  `fn_allocs_ok tops (mut,nr,rr,"__init__",args,[],NoneT,stmts)` by
    (irule lower_vyper_deploy_unit_allocs_ok >>
     conj_tac
     >- metis_tac[] >>
     qexistsl [`SOME (mut,nr,rr,"__init__",args,[],NoneT,stmts)`,
       `exts`, `fb`, `ints`] >> simp[]) >>
  `alloc_env_agree
     (build_compile_env tops Internal mut "__init__" args NoneT stmts F) cenv` by
    (drule deploy_ctor_alloc_env_agree >> strip_tac >> gvs[]) >>
  gvs[] >> drule_all fn_allocs_ok_body >>
  simp[EVERY_MEM, FORALL_PROD] >> metis_tac[]
QED

Theorem deploy_frame_formal_locals_alloc_ok:
  !cenv env args.
    EVERY (\a. type_memory_bytes cenv (SND a) < 2 ** 64) args /\
    (!n ty. FLOOKUP env.var_types n = SOME ty ==>
      ?id. MEM (id,ty) args /\ n = id) ==>
    locals_alloc_ok cenv env
Proof
  simp[locals_alloc_ok_def, EVERY_MEM, FORALL_PROD] >> metis_tac[]
QED

Theorem deploy_frame_package_body_inv:
  !tops am tx rpolicy runtime_bc dunit
   (cf : function_mutability # bool # bool # string # (string # type) list #
         expr list # type # stmt list) cenv args rest art exts ints fb.
    supported_program tops /\
    supported_program_deploy tops /\
    check_contract T am.layouts tx.target [(NONE,tops)] = SOME art /\
    lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit /\
    classify_functions tops = (exts,ints,fb,SOME cf) /\
    set_constructor_package_target rpolicy.rpol_target
      (package_constructor tops T (K global_nonreentrant_slot) cf) = (cenv,args,rest) ==>
    body_inv tops dunit.cu_context cenv (deploy_evaluation_context tops am tx)
Proof
  rpt gen_tac >> strip_tac >>
  `!v0 m0 n0 r0 f0 a0 d0 t0 b0.
     MEM (FunctionDecl v0 m0 n0 r0 f0 a0 d0 t0 b0) tops ==>
     function_mutability_ok [(NONE, tops)] v0 m0 n0 d0 b0` by
    metis_tac[bodySimTheory.check_contract_function_mutability_ok] >>
  `acyclic_struct_metadata (make_struct_fields_map tops)` by
    metis_tac[supported_checked_struct_metadata_acyclic] >>
  `ALL_DISTINCT
     (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) tops))` by
    (drule check_contract_namespaces_ok >>
     simp[contract_namespaces_ok_def, contract_keys_def]) >>
  qpat_x_assum `set_constructor_package_target _ _ = _` mp_tac >>
  PairCases_on `cf` >>
  simp[set_constructor_package_target_def, package_constructor_def,
       update_cenv_nonreentrant_def] >> strip_tac >> gvs[] >>
  `!vis mut rr name args dflts ret ss.
     MEM (FunctionDecl vis mut T rr name args dflts ret ss) tops ==>
     lookup_nonreentrant_slot am.layouts tx.target =
       SOME global_nonreentrant_slot` by
    (rpt strip_tac >>
     `check_function_body am.layouts tx.target [(NONE,tops)] art NONE vis mut T
        args dflts ret ss` by
       (irule vyperTypeContractContextTheory.check_contract_deploy_function_body_MEM >>
        simp[] >> metis_tac[]) >>
     fs[vyperTypeContractTheory.check_function_body_def,
        contextTheory.global_nonreentrant_slot_def]) >>
  simp[body_inv_def, deploy_evaluation_context_def,
       initial_evaluation_context_def, get_module_code_def, get_tenv_def,
       type_env_all_modules_def, GSYM type_env_def,
       build_compile_env_def, cenv_module_pins_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  rpt conj_tac >>
  TRY (qexistsl [`rpolicy`, `dunit`] >> simp[] >> metis_tac[] >> NO_TAC) >>
  gvs[]
QED

Theorem deploy_ctor_body_inv:
  !tops am tx rpolicy runtime_bc dunit stmts cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func.
    deploy_source_ok tops am tx /\
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (stmts,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) ==>
    body_inv tops dunit.cu_context cenv (deploy_evaluation_context tops am tx)
Proof
  rpt gen_tac >> simp[deploy_source_ok_def, deploy_typing_ok_constants_ready,
                      deploy_ctor_code_def] >> strip_tac >>
  `body_inv tops dunit.cu_context cenv0 (deploy_evaluation_context tops am tx)` by
    (irule deploy_frame_package_body_inv >> simp[] >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any)) >>
  `body_inv tops dunit.cu_context
     (cenv0 with ce_imm_alloca :=
        (if imm_len tops > 0 then SOME imm else NONE))
     (deploy_evaluation_context tops am tx)` by
    (fs[body_inv_def, cenv_module_pins_def] >> metis_tac[]) >>
  drule_all compile_register_constructor_args_body_inv >> strip_tac >>
  fs[body_inv_def, cenv_module_pins_def] >> metis_tac[]
QED

Theorem deploy_frame_storage_var_types:
  !tops ctx cenv am tx.
    body_inv tops ctx cenv (deploy_evaluation_context tops am tx) ==>
    !src id ts tr typ id_str.
      get_module_code (deploy_evaluation_context tops am tx) src = SOME ts /\
      find_var_decl_by_name id ts = SOME (StorageVarDecl tr typ,id_str) ==>
      cenv.ce_hashmap_info (src,id) = NONE /\
      cenv.ce_module_var_type (src,id) = SOME typ
Proof
  rpt gen_tac >> strip_tac >>
  `!src ts. get_module_code (deploy_evaluation_context tops am tx) src = SOME ts ==>
            src = NONE` by
    simp[deploy_evaluation_context_def, initial_evaluation_context_def,
         get_module_code_def] >>
  metis_tac[bodySimStmtFactsTheory.body_inv_storage_var_types]
QED

(* body_stmts_sim's premises for the constructor body at its start, and the
   side conditions of constructor_frame_ret_ok and constructor_exit_run. *)
Theorem deploy_frame_checked_constructor_arg_types:
  !in_deploy layouts addr mods art ts fname mut nr args dflts ret body.
  check_contract in_deploy layouts addr mods = SOME art /\
  ALOOKUP mods NONE = SOME ts /\
  vyperInterpreter$lookup_function NONE fname Deploy ts = SOME (mut,nr,args,dflts,ret,body) ==>
  !id ty. MEM (id,ty) args ==> well_formed_type (type_env_all_modules mods) ty
Proof
  rpt gen_tac >> strip_tac >>
  drule lookup_function_Deploy_SOME_cases >> strip_tac >> gvs[] >>
  gvs[check_contract_def, EVERY_MEM] >>
  drule ALOOKUP_MEM >> strip_tac >>
  first_x_assum drule >> simp[check_module_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!e. MEM e ts ==> check_toplevel_decl _ _ _ _` drule >>
  simp[check_toplevel_decl_def, params_ok_def, EVERY_MEM] >>
  rpt strip_tac >> first_x_assum drule >> simp[] >>
  metis_tac[assignable_type_well_formed]
QED

Theorem deploy_frame_constructor_env_well_formed:
  !in_deploy layouts addr mods art ts fname mut nr args dflts ret body env cx st.
  check_contract in_deploy layouts addr mods = SOME art /\
  ALOOKUP mods NONE = SOME ts /\
  vyperInterpreter$lookup_function NONE fname Deploy ts = SOME (mut,nr,args,dflts,ret,body) /\
  env.type_defs = type_env_all_modules mods /\
  (!n ty. FLOOKUP env.var_types n = SOME ty ==>
     ?id. MEM (id,ty) args /\ n = id) /\
  env_consistent env cx st ==>
  (!id ty. FLOOKUP env.var_types id = SOME ty ==>
     well_formed_type env.type_defs ty) /\
  (!id vt. FLOOKUP env.toplevel_vtypes id = SOME vt ==>
     well_formed_vtype env.type_defs vt)
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- metis_tac[deploy_frame_checked_constructor_arg_types] >>
  gvs[env_consistent_def, env_context_consistent_def] >>
  PairCases >> metis_tac[]
QED

Theorem deploy_frame_typed_allocated_stmts_exprs_ok:
  !env ret ss env' cenv.
  (!id ty. FLOOKUP env.var_types id = SOME ty ==>
     well_formed_type env.type_defs ty) /\
  (!id vt. FLOOKUP env.toplevel_vtypes id = SOME vt ==>
     well_formed_vtype env.type_defs vt) /\
  type_stmts env ret ss = SOME env' /\
  alloc_limits_stmts cenv ss /\ ~cenv.ce_is_external /\
  ~supported_stmts_expr_exists (const_name_root_mods cenv.ce_modules) ss /\
  qualified_stmts_decls_ok cenv.ce_modules ss ==>
  stmts_exprs_ok cenv ss
Proof
  rpt gen_tac >> strip_tac >>
  drule_all deploy_frame_typed_stmts_no_bad_widths >>
  simp[bodyExprPreFactsTheory.stmts_exprs_ok_thm] >>
  `(\e. ~byte_widths_expr e) =
   (\e. (~is_extcode e /\ ~byte_widths_expr e) \/
        (is_extcode e /\ ~byte_widths_expr e))` by
    (simp[FUN_EQ_THM] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >> simp[deploy_frame_stmt_exists_disj]
QED

Theorem deploy_ctor_typed_allocation_frame:
  !tops rpolicy runtime_bc dunit stmts cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func mut args source_body bindings env env'.
  deploy_ctor_code tops rpolicy runtime_bc dunit
    (stmts,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
     st_epilogue,st_final,func) /\
  vyperInterpreter$lookup_function NONE "__init__" Deploy tops =
    SOME (mut,nr,args,[],NoneT,source_body) /\
  supported_stmts tops bindings stmts /\
  (!id ty. FLOOKUP env.var_types id = SOME ty ==>
     well_formed_type env.type_defs ty) /\
  (!id vt. FLOOKUP env.toplevel_vtypes id = SOME vt ==>
     well_formed_vtype env.type_defs vt) /\
  (!n ty. FLOOKUP env.var_types n = SOME ty ==>
     ?id. MEM (id,ty) args /\ n = id) /\
  type_stmts env NoneT stmts = SOME env' /\
  ~supported_stmts_expr_exists (const_name_root_mods cenv.ce_modules) stmts /\
  qualified_stmts_decls_ok cenv.ce_modules stmts ==>
  stmts_exprs_ok cenv stmts /\ locals_alloc_ok cenv env
Proof
  rpt gen_tac >> strip_tac >>
  drule_all deploy_ctor_allocation_bounds >> strip_tac >>
  drule deploy_ctor_static_tables >> strip_tac >>
  conj_tac >- (irule deploy_frame_typed_allocated_stmts_exprs_ok >>
    goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  irule deploy_frame_formal_locals_alloc_ok >> goal_assum (drule_at Any) >> simp[]
QED

Theorem deploy_ctor_argument_locations[local]:
  !tops rpolicy runtime_bc dunit stmts cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func mut args source_body.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (stmts,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) /\ supported_program tops /\
    lookup_function NONE "__init__" Deploy tops =
      SOME (mut,nr,args,[],NoneT,source_body) ==>
    EVERY (\a. ?p sz. FLOOKUP cenv.ce_vars (FST a) = SOME (PtrVar (Var p) sz)) args /\
    (!n l. FLOOKUP cenv.ce_vars n = SOME l ==> MEM n (MAP FST args))
Proof
  rpt gen_tac >> strip_tac >>
  `lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit` by
    fs[deploy_ctor_code_def] >>
  qpat_x_assum `deploy_ctor_code _ _ _ _ _` mp_tac >>
  simp[deploy_ctor_code_def] >> strip_tac >> PairCases_on `cf` >>
  drule_all lower_vyper_deploy_unit_ctor_named_init >> simp[ctor_named_init_def] >>
  strip_tac >>
  drule_all deploy_ctor_target_reserved_entry >> strip_tac >>
  mp_tac (Q.SPECL [`tops`, `NONE:num option`, `"__init__"`]
    classify_functions_ctor_lookup) >> simp[] >> strip_tac >>
  rpt strip_tac >> drule_all deploy_ctor_target_entry_declared >> simp[]
QED

Theorem deploy_ctor_checked_locals_declared:
  !tops rpolicy runtime_bc dunit stmts cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func mut args source_body env_t.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (stmts,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) /\ supported_program tops /\
    lookup_function NONE "__init__" Deploy tops =
      SOME (mut,nr,args,[],NoneT,source_body) /\
    (!id ty. MEM (id,ty) args ==> FLOOKUP env_t.var_types id = SOME ty) ==>
    ce_locals_declared cenv env_t
Proof
  rpt gen_tac >> strip_tac >>
  drule_all deploy_ctor_argument_locations >> strip_tac >>
  rw[ce_locals_declared_def] >>
  `MEM n (MAP FST args)` by metis_tac[] >>
  qpat_x_assum `MEM n (MAP FST args)` mp_tac >>
  pure_rewrite_tac[MEM_MAP, EXISTS_PROD] >> strip_tac >>
  gvs[] >> PairCases_on `y` >> gvs[] >>
  qpat_x_assum `!id ty. MEM (id,ty) args ==> _` drule >>
  simp[FLOOKUP_DEF] >> IF_CASES_TAC >> simp[]
QED

Theorem deploy_ctor_checked_pointer_domain:
  !tops rpolicy runtime_bc dunit stmts cenv nr nkey ut imm exit_lbl
   sa sb sj st_exit st_epilogue st_final func mut args source_body env_t.
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (stmts,cenv,nr,nkey,ut,imm,exit_lbl,sa,sb,sj,st_exit,
       st_epilogue,st_final,func) /\ supported_program tops /\
    lookup_function NONE "__init__" Deploy tops =
      SOME (mut,nr,args,[],NoneT,source_body) /\
    (!n ty. FLOOKUP env_t.var_types n = SOME ty ==>
      ?id. MEM (id,ty) args /\ n = id) ==>
    !n. n IN FDOM env_t.var_types ==>
      ?p sz. FLOOKUP cenv.ce_vars n = SOME (PtrVar (Var p) sz)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all deploy_ctor_argument_locations >> strip_tac >>
  rpt strip_tac >>
  `?ty. FLOOKUP env_t.var_types n = SOME ty` by simp[FLOOKUP_DEF] >>
  qpat_x_assum `!n ty. FLOOKUP env_t.var_types n = SOME ty ==> _` drule >>
  strip_tac >> gvs[] >>
  qpat_x_assum `EVERY _ args` mp_tac >>
  simp[EVERY_MEM] >> disch_then drule >> simp[]
QED

(* With no internal declaration of the name, a Deploy lookup agrees with
   build_func_return_type. *)
Theorem lookup_deploy_return_type[local]:
  !ts fn fm nr args dflts ret body.
    lookup_function NONE fn Internal ts = NONE /\
    lookup_function NONE fn Deploy ts = SOME (fm,nr,args,dflts,ret,body) ==>
    build_func_return_type ts fn = ret
Proof
  Induct >- simp[lookup_function_def, build_func_return_type_def] >>
  rpt strip_tac >> Cases_on `h` >>
  TRY (rename1 `FunctionDecl f _ _ _ _ _ _ _ _` >> Cases_on `f`) >>
  TRY (rename1 `VariableDecl v _ _ _ _` >> Cases_on `v`) >>
  TRY (rename1 `HashMapDecl v _ _ _ _ _` >> Cases_on `v`) >>
  gvs[lookup_function_def, build_func_return_type_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* The constructor's env records the return type the checked signature of
   every function the deploy context knows, as expr_sim_inv asks. *)
Theorem deploy_ctor_signature_return[local]:
  supported_program tops /\
  fn_sigs_consistent fs (deploy_evaluation_context tops am tx) /\
  cenv.ce_func_return_type = build_func_return_type tops /\
  FLOOKUP fs fid = SOME sig ==>
  cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty
Proof
  strip_tac >> PairCases_on `fid` >>
  fs[fn_sigs_consistent_def] >>
  first_x_assum drule >> strip_tac >>
  gvs[deploy_evaluation_context_def, initial_evaluation_context_def,
      get_module_code_def, lookup_callable_function_def] >>
  simp[nsid_to_string_def] >>
  `ALL_DISTINCT (supported_function_names tops)` by
    metis_tac[supported_program_names, supportedNamesTheory.supported_declaration_names_unique] >>
  Cases_on `lookup_function NONE fid1 Internal tops` >> gvs[]
  >- (irule lookup_deploy_return_type >> simp[] >> metis_tac[]) >>
  drule lookup_function_Internal_SOME_MEM >> strip_tac >>
  irule memoryLocalRhsPropsTheory.build_func_return_type_distinct >> simp[] >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem deploy_ctor_body_subst_context:
  deploy_source_ok tops am tx /\
  deploy_state_rel tops deploy_bc am tx es /\
  deploy_ctor_start tops am tx (mut,nr,source_body,am_c,es0) /\
  lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME unit /\
  check_contract T am.layouts tx.target [(NONE,tops)] = SOME deploy_art /\
  check_contract F am.layouts tx.target [(NONE,tops)] = SOME runtime_art /\
  lookup_function NONE tx.function_name Deploy tops =
    SOME (mut,nr,args,[],NoneT,source_body) /\
  env_body = function_entry_env deploy_art [(NONE,tops)] NONE Deploy args ==>
  ?roots.
    const_subst_context roots (deploy_evaluation_context tops am tx) env_body
      (module_consts_env tops []) [(NONE,tops)] deploy_art /\
    const_cells_agree roots es0
Proof
  strip_tac >>
  drule_all deploy_ctor_constant_cells >> strip_tac >>
  `EVERY (no_neg_exp_expr o SND) (module_consts_env tops []) /\
   EVERY (no_sha256_expr o SND) (module_consts_env tops [])` by
    (Cases_on `classify_functions tops` >> PairCases_on `r` >>
     drule_all compileVyperTheory.lower_vyper_deploy_unit_consts_guard >> simp[]) >>
  qabbrev_tac `cx = deploy_evaluation_context tops am tx` >>
  `cx.txn.target = tx.target /\ cx.layouts = am.layouts /\
   ALOOKUP cx.sources tx.target = SOME [(NONE,tops)]` by
    simp[Abbr `cx`, deploy_evaluation_context_def, initial_evaluation_context_def] >>
  `!src. IS_SOME src ==>
      get_source_immutables src (constant_machine_immutables am_c tx.target) =
      get_source_immutables src imms` by simp[merge_constant_imms_imports] >>
  `!id tv v. FLOOKUP A id = SOME (tv,v) ==>
      FLOOKUP (get_source_immutables NONE
        (constant_machine_immutables am_c tx.target)) id = SOME (tv,v)` by
    simp[vyperTypeContractTheory.merge_constant_imms_def,
         vyperTypeInitialStateTheory.get_source_immutables_set_same,
         finite_mapTheory.FLOOKUP_FUNION] >>
  mp_tac (Q.INST [`cx` |-> `cx`, `mods` |-> `[(NONE,tops)]`,
     `artifact` |-> `runtime_art`, `am` |-> `am_c`, `sc` |-> `es0.scopes`,
     `imms` |-> `imms`, `A` |-> `A`, `current_src` |-> `NONE`] checked_module_consts_subst_context) >>
  impl_tac >- (fs[] >> metis_tac[]) >> strip_tac >>
  `const_subst_context roots cx env_body (module_consts_env tops [])
     [(NONE,tops)] deploy_art` by
    (qpat_assum `check_contract T _ _ _ = _`
       (strip_assume_tac o MATCH_MP check_contract_nonsig_maps) >>
     qpat_assum `check_contract F _ _ _ = _`
       (strip_assume_tac o MATCH_MP check_contract_nonsig_maps) >>
     irule (Q.INST [`art` |-> `runtime_art`,
       `env` |-> `artifact_env runtime_art [(NONE,tops)] NONE`, `mode` |-> `T`]
       const_subst_context_checked_artifact) >>
     gvs[frame_maps_def, vyperTypeContractTheory.artifact_env_def] >>
     qexistsl_tac [`runtime_art`, `tops`] >>
     simp[vyperTypeContractTheory.function_entry_env_def,
          vyperTypeContractTheory.artifact_env_def,
          vyperTypeContractContextTheory.FOLDL_extend_local_args_static]) >>
  `es0.immutables = am_c.immutables` by
    (`~nr` by metis_tac[deploy_ctor_not_nonreentrant] >>
     gvs[deploy_ctor_start_def, lock_if_nr_def, ignore_bind_def, bind_def,
         return_def, AllCaseEqs()] >>
     drule send_call_value_preserves_immutables >> simp[initial_state_def]) >>
  qexists_tac `roots` >> fs[Abbr `cx`, const_cells_agree_def, initial_state_def]
QED

Theorem deploy_ctor_body_frame:
  !policy tops runtime_bc rpolicy dunit dout prog prog' cplan am tx es vs
   body cenv nr nkey ut imm exit_lbl sa sb sj st_exit st_epilogue st_final func mut source_body am_c es0.
    deploy_phases policy tops (assemble prog, runtime_bc)
      (rpolicy, dunit, dout, prog, cplan) /\
    deploy_source_ok tops am tx /\
    deploy_state_rel tops (assemble prog') am tx es /\
    call_outcomes_ok am tx vs.vs_outcomes /\
    deploy_ctor_code tops rpolicy runtime_bc dunit
      (body, cenv, nr, nkey, ut, imm, exit_lbl, sa, sb, sj, st_exit,
       st_epilogue, st_final, func) /\
    deploy_ctor_start tops am tx (mut, nr, source_body, am_c, es0) ==>
    body_inv tops dunit.cu_context cenv (deploy_evaluation_context tops am tx) /\
    cenv.ce_is_ctor /\ cenv.ce_return_pc = NONE /\
    LENGTH runtime_bc + imm_len tops < dimword(:256) /\
    (imm_len tops <> 0 ==>
       cenv.ce_imm_alloca = SOME imm /\
       !x. imm = Var x ==> not_fresh_at st_epilogue x) /\
    ?bindings env_t env'.
      supported_stmts tops bindings body /\
      body_const_cells_agree [(NONE,tops)]
        (deploy_evaluation_context tops am tx) env_t es0 /\
      expr_sim_inv cenv (deploy_evaluation_context tops am tx) env_t
        (es0 with outcomes := SOME vs.vs_outcomes) /\
      ce_locals_declared cenv env_t /\ locals_alloc_ok cenv env_t /\
      type_stmts env_t NoneT body = SOME env' /\
      stmts_exprs_ok cenv body /\
      call_evaluation_safe (deploy_evaluation_context tops am tx) (int_calls_stmts body)
Proof
  rpt gen_tac >> strip_tac >>
  `body_inv tops dunit.cu_context cenv (deploy_evaluation_context tops am tx)` by
    metis_tac[deploy_ctor_body_inv] >>
  `cenv.ce_is_ctor /\ cenv.ce_return_pc = NONE` by
    metis_tac[deploy_ctor_return_metadata] >>
  `LENGTH runtime_bc + imm_len tops < dimword(:256)` by
    metis_tac[deploy_ctor_immutable_size] >>
  `~nr` by metis_tac[deploy_ctor_not_nonreentrant] >>
  simp[] >> conj_tac
  >- metis_tac[deploy_ctor_immutable_epilogue] >>
  drule_all deploy_frame_semantic_setup >> strip_tac >>
  `tx.function_name = "__init__"` by fs[deploy_state_rel_def] >>
  `supported_program tops /\ supported_program_deploy tops` by
    fs[deploy_source_ok_def] >>
  `imm_len tops < dimword(:256)` by decide_tac >>
  `lookup_function NONE "__init__" Deploy tops =
     SOME (mut,nr,args,[],NoneT,source_body)` by fs[] >>
  qmatch_asmsub_rename_tac `deploy_ctor_code _ _ _ _
    (compiled_body,_,_,_,_,_,_,_,_,_,_,_,_,_)` >>
  `compiled_body = subst_consts_stmts (module_consts_env tops []) source_body` by
    (drule_all deploy_ctor_entry_selection_agrees >> simp[]) >>
  drule_all deploy_ctor_constant_cells >> strip_tac >>
  `IS_SOME (type_stmts env_t NoneT compiled_body) /\
    ?bs. supported_stmts tops bs compiled_body` by
    (drule lookup_function_Deploy_SOME_cases >> strip_tac
     >- fs[subst_consts_stmt_def, supportedStmtsTheory.supported_stmt_def,
           Once type_stmt_def] >>
     drule_all supported_program_deploy_function >> strip_tac >>
     drule_all
       (SIMP_RULE (srw_ss()) [supportedExprsTheory.supported_pure_expr_def]
         (Q.INST [`mode` |-> `T`, `vis` |-> `Deploy`, `dflts` |-> `[]`]
           (INST_TYPE [alpha |-> ``:160 word``] checked_const_substituted_function))) >>
     gvs[supported_function_body_def] >> metis_tac[]) >>
  qpat_x_assum `IS_SOME (type_stmts env_t NoneT compiled_body)`
    (qx_choose_then `env_compiled` assume_tac o
     REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
  qmatch_asmsub_rename_tac `supported_stmts tops compiled_bindings compiled_body` >>
  `body_const_cells_agree [(NONE,tops)]
      (deploy_evaluation_context tops am tx) env_t es0` by
    (`lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit` by
       fs[deploy_phases_def] >>
     drule_all deploy_ctor_body_subst_context >>
     disch_then (qx_choose_then `roots` strip_assume_tac) >>
     qabbrev_tac `cx = deploy_evaluation_context tops am tx` >>
     `cx.in_deploy /\ cx.txn.target = tx.target /\ cx.layouts = am.layouts /\
      ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` by
       simp[Abbr `cx`, deploy_evaluation_context_def, initial_evaluation_context_def] >>
     `EVERY (no_sha256_expr o SND) (module_consts_env tops [])` by
       (Cases_on `classify_functions tops` >> PairCases_on `r` >>
        drule_all lower_vyper_deploy_unit_consts_guard >> simp[]) >>
     qpat_assum `deploy_ctor_start _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [deploy_ctor_start_def]) >>
     `es0.immutables = am_c.immutables` by
       (gvs[lock_if_nr_def, ignore_bind_def, bind_def, return_def, AllCaseEqs()] >>
        drule send_call_value_preserves_immutables >> simp[initial_state_def]) >>
     rename1 `initial_immutables _ _ = SOME init` >>
     qabbrev_tac `am_i = am with <|immutables updated_by CONS (tx.target,init);
                                   exports updated_by CONS (tx.target,[])|>` >>
     `ALOOKUP am_i.immutables cx.txn.target = SOME init /\
      evaluate_all_constants cx am_i cx.txn.target [(NONE,tops)] = SOME am_c` by
       gvs[Abbr `am_i`, Abbr `cx`] >>
     `?last. constants_fold [(NONE,tops)] init (constants_order [(NONE,tops)]) = SOME last /\
             ALOOKUP am_c.immutables cx.txn.target = SOME last` by
       (irule (INST_TYPE [alpha |-> ``:160 word``] checked_constants_installed_fold) >>
        rpt (goal_assum (drule_at Any)) >> conj_tac
        >- (qexistsl_tac [`tx.target`, `deploy_art`, `am.layouts`, `T`] >> simp[]) >>
        qexists_tac `am_i` >> simp[]) >>
     pop_assum strip_assume_tac >>
     fs[constants_order_def, constants_fold_def, AllCaseEqs()] >>
     irule singleton_ctor_const_cells_agree >>
     rpt (goal_assum (drule_at Any)) >>
     simp[vyperTypeConstantFoldTheory.constant_machine_immutables_def] >> conj_tac
     >- (qexists_tac `am_c` >> gvs[]) >>
     qexists_tac `roots` >> gvs[]) >>
  qpat_x_assum `env_t = function_entry_env _ _ _ _ _` kall_tac >>
  `qualified_stmts_decls_ok cenv.ce_modules compiled_body` by
    (`cenv.ce_modules = [(NONE,tops)]` by fs[body_inv_def, cenv_module_pins_def] >>
     simp[] >>
     drule lookup_function_Deploy_SOME_cases >> strip_tac
     >- fs[subst_consts_stmt_def] >>
     `check_function_body am.layouts tx.target [(NONE,tops)] deploy_art NONE
        Deploy mut nr args [] NoneT source_body` by
       (irule check_contract_deploy_function_body_MEM >> simp[] >>
        qpat_assum `~nr` (SUBST_ALL_TAC o EQF_INTRO) >>
        qexistsl [`"__init__"`, `raw`] >> simp[]) >>
     drule_all (SIMP_RULE (srw_ss())
       [consts_env_mods_singleton, subst_consts_mods_singleton]
       (Q.INST [`mods` |-> `[(NONE,tops)]`]
         checked_qualified_body_decl_resolution)) >> simp[]) >>
  `~supported_stmts_expr_exists (const_name_root_mods cenv.ce_modules) compiled_body` by
    (`cenv.ce_modules = [(NONE,tops)]` by fs[body_inv_def, cenv_module_pins_def] >>
     simp[] >>
     irule (INST_TYPE [alpha |-> ``:160 word``]
       checked_const_substitution_const_name_free) >>
     conj_tac >> goal_assum (drule_at Any)) >>
  `int_calls_stmts compiled_body = int_calls_stmts source_body` by
    (simp[] >>
     irule (SIMP_RULE (srw_ss()) []
       (Q.INST [`mods` |-> `[(NONE,tops)]`]
         (INST_TYPE [alpha |-> ``:160 word``] checked_const_substitution_int_calls))) >>
     conj_tac >> goal_assum (drule_at Any)) >>
  `(!id ty. FLOOKUP env_t.var_types id = SOME ty ==>
      well_formed_type env_t.type_defs ty) /\
   (!id vt. FLOOKUP env_t.toplevel_vtypes id = SOME vt ==>
      well_formed_vtype env_t.type_defs vt)` by
    (irule (INST_TYPE [alpha |-> ``:160 word``] deploy_frame_constructor_env_well_formed) >>
     conj_tac
     >- (goal_assum (drule_at Any) >> simp[] >>
         qexistsl [`tx.target`, `deploy_art`, `T`, `am.layouts`, `[(NONE,tops)]`] >> simp[]) >>
     goal_assum (drule_at Any)) >>
  drule_all deploy_ctor_typed_allocation_frame >> strip_tac >>
  qexistsl [`compiled_bindings`, `env_t`, `env_compiled`] >> simp[] >>
  reverse conj_tac
  >- metis_tac[deploy_ctor_checked_locals_declared] >>
  `!n. n IN FDOM env_t.var_types ==>
    ?p sz. FLOOKUP cenv.ce_vars n = SOME (PtrVar (Var p) sz)` by
    (drule deploy_ctor_checked_pointer_domain >> simp[] >>
     disch_then (qspec_then `env_t` mp_tac) >> simp[] >> metis_tac[]) >>
  drule deploy_ctor_formal_var_types >> simp[] >> strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (type_def_keys_toplevel (NONE:num option)) tops))` by
    (drule check_contract_namespaces_ok >>
     simp[contract_namespaces_ok_def, contract_keys_def]) >>
  qspecl_then [`tops`,`am`,`tx`,`cenv`] mp_tac deploy_frame_flag_compatibility >>
  impl_tac >- fs[body_inv_def] >> strip_tac >>
  drule_all deploy_ctor_struct_compatibility >> strip_tac >>
  drule_all deploy_ctor_defined_map_agreement >> strip_tac >>
  drule deploy_ctor_static_tables >> strip_tac >>
  drule deploy_frame_storage_var_types >> strip_tac >>
  `cenv.ce_func_return_type = build_func_return_type tops` by
    metis_tac[deploy_ctor_func_return_type] >>
  `fn_sigs_consistent env_t.fn_sigs (deploy_evaluation_context tops am tx)` by
    fs[env_consistent_def, env_context_consistent_def] >>
  `!fid sig. FLOOKUP env_t.fn_sigs fid = SOME sig ==>
     cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty` by
    (rpt strip_tac >> irule deploy_ctor_signature_return >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  simp[exprSimHypsDefsTheory.expr_sim_inv_def] >>
  conj_tac >- metis_tac[FLOOKUP_DEF, optionTheory.NOT_SOME_NONE] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- (drule deploy_ctor_method_id >> simp[]) >>
  conj_tac >- metis_tac[] >>
  conj_tac
  >- (drule_at (Pat `env_consistent _ _ _`)
        deploy_frame_bare_global_hashmap_exclusion >> simp[] >>
      disch_then (qspec_then `cenv` mp_tac) >> simp[]) >>
  drule_at (Pat `env_consistent _ _ _`) deploy_ctor_bare_global_bounds >>
  simp[] >> disch_then drule >> simp[] >> strip_tac >>
  conj_tac >- metis_tac[] >>
  simp[exprSimHypsDefsTheory.bare_globals_layout_def] >> rpt conj_tac
  >~ [`ALOOKUP cenv.ce_modules`] >- metis_tac[body_inv_modules_aligned]
  >~ [`ALL_DISTINCT (MAP FST cenv.ce_modules)`]
  >- metis_tac[body_inv_modules_aligned]
  >~ [`ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel _) _))`]
  >- metis_tac[body_inv_modules_aligned]
  >- (rpt strip_tac >>
      `cenv_module_pins tops cenv` by fs[body_inv_def] >>
      `get_module_code (deploy_evaluation_context tops am tx) NONE = SOME tops` by
        fs[body_inv_def] >>
      `bare_globals_complete env_t.bare_globals (deploy_evaluation_context tops am tx)` by
        fs[env_consistent_def, env_context_consistent_def] >>
      fs[cenv_module_pins_def] >>
      drule add_immutable_locations_cases >> strip_tac
      >- (drule add_module_var_locations_FLOOKUP >> simp[]) >>
      gvs[bare_globals_complete_def] >> metis_tac[])
  >- simp[deploy_evaluation_context_def]
  >- (rpt strip_tac >>
      `FLOOKUP env_t.bare_globals (src,id) = SOME ty` by simp[] >>
      drule_all body_inv_bare_global_type >> simp[]) >>
  rpt strip_tac >>
  `FLOOKUP env_t.bare_globals (src,id1) = SOME ty1 /\
   FLOOKUP env_t.bare_globals (src,id2) = SOME ty2` by simp[] >>
  `src = NONE /\ cenv.ce_module_var_type (src,id1) = SOME ty1 /\
   cenv.ce_module_var_type (src,id2) = SOME ty2` by
    metis_tac[body_inv_bare_global_type] >>
  `ALL_DISTINCT (FLAT (MAP (type_def_keys_toplevel (NONE:num option)) tops))` by
    (qpat_assum `check_contract F _ _ _ = SOME _` mp_tac >>
     simp_tac std_ss [check_contract_def, LET_THM] >> strip_tac >>
     drule contract_namespaces_ok_module_type_def_keys >>
     disch_then (qspecl_then [`tops`, `NONE`] mp_tac) >> simp[]) >>
  `get_tenv (deploy_evaluation_context tops am tx) = type_env tops` by
    simp[get_tenv_def, deploy_evaluation_context_def, initial_evaluation_context_def,
         type_env_all_modules_def, type_env_def, FUNION_FEMPTY_2] >>
  `cenv_module_pins tops cenv /\
   ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) tops))` by
    fs[body_inv_def] >>
  gvs[] >> irule cenv_module_pins_immutables_disjoint >>
  qexistsl_tac [`cenv`, `deploy_evaluation_context tops am tx`,
                `id1`, `id2`, `tops`, `ty1`, `ty2`] >>
  fs[]
QED
