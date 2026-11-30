(* Metadata for a linked assignment to an immutable root. *)
Theory bodyFullAssignImmutableFrontier
Ancestors
  bodyFullTargetRoots bodyInvSplit bodyInvCodeProps bodyInvMetadataProps
  bodyCallSupport exprBodyPreProps exprSimHypsDefs immutableRegionTypingProps
  moduleVariableKeyProps supportedDecls supportedProgram supportedTypes
  exprLowering emitHelper vyperSubscriptOverlap vyperTypeSystem finite_map list words
  targetPlaceSim vyperContext vyperAST alist compileEnv venomInst venomState compileVyper
  whitelistCheckerDecls vyperTypeEnv supportedNameRoot
  aggregateEvaluatedLayout bodyCopyReadPhysicalTypeMods bodyFullWordNotSource
  bodyFullBopRestWordSource exprBodyPreTypingProps exprSimHyps allocLimits
  typedMemoryCopy loweringPosts vyperTypeCallGraph vyperTypeInvariants
  vyperTypeContractStaticMaps vyperTypeInitialState vyperTyping vyperInterpreter vyperState
  exprLoweringProps vyperTypeArgFits option
  bodyFullAssignRhsRead gasOutcomeFullBindMods gasOutcomeFullCompose gasExemptCertMods
  fragGasOriginPtr vyperStorageTrace vyperStorageFootprint haltExitProj stmtSimProps sum
  exprSimDefs bodyPtrDefs
Libs
  monadsyntax

Theorem assign_immutable_root_descriptor:
  (contract_inv mods exps ctx cenv cx /\
   module_body_inv mods cenv.ce_module tops cenv cx) /\
  expr_sim_inv_mods mods cenv cx env es /\
  immutable_root cx (TopLevelNameTarget (src,id)) /\
  type_stmt env ret_ty (Assign (BaseTarget (TopLevelNameTarget (src,id))) e) = SOME env' /\
  (IS_SOME (FLOOKUP env.bare_global_assignable (src,id)) ==>
   IS_SOME (FLOOKUP cenv.ce_module_vars (src,id))) ==>
  cx.in_deploy /\ cenv.ce_is_ctor /\ ~cx_const_name_mods mods (src,id) /\
  ?ts ity off. ALOOKUP mods src = SOME ts /\
    supported_immutable_type ts (NONE,id) = SOME ity /\
    type_widens_to env.type_defs (expr_type e) ity /\
    FLOOKUP env.bare_globals (src,id) = SOME ity /\
    cenv.ce_module_var_type (src,id) = SOME ity /\
    FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
    (!tv. evaluate_type (get_tenv cx) ity = SOME tv ==>
          off + type_memory_size tv < dimword (:256)) /\
    (!cfn. compile_get_target_ptr cfn cenv (TopLevelNameTarget (src,id)) =
      comp_return (Lit (n2w off), SOME LocCode, SOME (ValPT ity)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac type_stmt_assign_base_target_value >>
  `IS_SOME (type_place_target env (TopLevelNameTarget (src,id)))` by simp[] >>
  drule_all_then strip_assume_tac typed_immutable_target_root >>
  gvs[target_root_def] >>
  qpat_assum `expr_sim_inv_mods _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def, bare_globals_layout_def]) >>
  `?off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
         !tv. evaluate_type (get_tenv cx) root_ty = SOME tv ==>
              off + type_memory_size tv < dimword (:256)` by
    (qpat_assum `!src id ty. _ /\ (~cx_const_name_mods _ _ \/ _) ==> _`
       (qspecl_then [`src`,`id`,`root_ty`] mp_tac) >>
     impl_tac >- simp[] >>
     disch_then (mp_tac o CONJUNCT2) >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then ACCEPT_TAC) >>
  rename1 `FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off)` >>
  `?bytes. immutable_region_mods mods src id off bytes` by
    (drule_then (mp_tac o CONJUNCT1 o REWRITE_RULE [immutable_section_layout_mods_def])
       contract_inv_immutable_section_layout >>
     disch_then (qspecl_then [`src`,`id`,`off`] mp_tac) >> simp[]) >>
  qpat_assum `immutable_region_mods _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [immutable_region_mods_def]) >>
  rename1 `ALOOKUP mods src = SOME ts` >>
  rename1 `ts = pre ++ VariableDecl vis Immutable id dty slot :: post` >>
  `MEM (VariableDecl vis Immutable id dty slot) ts` by simp[] >>
  `dty = root_ty` by (drule_all immutable_decl_bare_global_mods >> simp[]) >>
  `ty = root_ty` by fs[type_place_target_TopLevelNameTarget] >>
  `ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) ts))` by
    (drule_then (qspecl_then [`src`,`ts`] mp_tac) contract_inv_unqualified_variable_keys >> simp[]) >>
  `supported_variable_decl ts (NONE,id) = SOME (vis,Immutable,dty,slot)` by
    metis_tac[supported_variable_decl_distinct_mem] >>
  `supported_module_headers ts` by
    (qpat_assum `contract_inv _ _ _ _ _` (strip_assume_tac o REWRITE_RULE[contract_inv_def]) >>
     qpat_assum `!src tops. ALOOKUP mods src = SOME tops ==> supported_module_headers tops /\ _`
       (qspecl_then [`src`,`ts`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  `supported_value_type ts dty` by
    (qpat_assum `supported_module_headers ts`
       (strip_assume_tac o REWRITE_RULE[supported_module_headers_def, EVERY_MEM]) >>
     qpat_assum `!x. MEM x ts ==> supported_module_declaration_header ts x`
       (qspec_then `VariableDecl vis Immutable id dty slot` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     simp[NoAsms, supported_module_declaration_header_def, supported_declaration_header_def]) >>
  `cenv.ce_module_var_type (src,id) = SOME root_ty` by
    (qpat_assum `!src id ty. _ ==> cenv.ce_module_var_type _ = _` (drule_then ACCEPT_TAC)) >>
  qexistsl [`ts`,`off`] >>
  qpat_assum `ts = _` (fn th => simp[IgnAsm `ts = _`, GSYM th, supported_immutable_type_def,
       compile_get_target_ptr_def]) >> gvs[]
QED

Theorem assign_post_signature_evaluates[local]:
  functions_well_typed cx /\ env_context_consistent env cx /\
  FLOOKUP env.fn_sigs fid = SOME sg ==>
  ?rv. evaluate_type (get_tenv cx) sg.ret_ty = SOME rv
Proof
  strip_tac >> PairCases_on `fid` >>
  `fn_sigs_consistent env.fn_sigs cx /\ fn_sigs_live env.fn_sigs cx` by
    gvs[env_context_consistent_def] >>
  fs[fn_sigs_consistent_def, fn_sigs_live_def] >>
  qpat_assum `!src fn sg. FLOOKUP _ _ = SOME sg ==> ?ts. _`
     (drule_then strip_assume_tac) >>
  qpat_assum `functions_well_typed cx` (strip_assume_tac o REWRITE_RULE [functions_well_typed_def]) >>
  first_x_assum
    (qspecl_then [`env.fn_sigs`,`env.bare_globals`,`env.bare_global_assignable`,
                  `env.toplevel_vtypes`,`env.flag_members`] mp_tac) >>
  impl_tac
  >- (drule env_context_consistent_static_maps_function_side_condition >>
      strip_tac >> gvs[env_context_consistent_def] >>
      rw[] >> first_x_assum drule_all >> simp[]) >>
  rename1 `lookup_callable_function _ _ ts = SOME (fm,nr,args,dflts,rt,bd)` >>
  disch_then
    (qspecl_then [`fid0`,`fid1`,`ts`,`fm`,`nr`,`args`,`dflts`,`rt`,`bd`] mp_tac) >>
  simp[] >> strip_tac >> goal_assum (drule_at Any)
QED

Theorem assign_post_value_type_mods[local]:
  expr_body_pre_mods mods ce cx env e es ==>
  arg_type_fits (post_value_type ce e) (expr_type e) /\
  ?tv. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME tv
Proof
  strip_tac >> drule expr_body_pre_mods_type_evaluates >> simp[IS_SOME_EXISTS] >> strip_tac >>
  drule_then strip_assume_tac expr_body_pre_mods_runtime_typing >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  Cases_on `?ty fid args drv. e = Call ty (IntCall fid) args drv`
  >- (gvs[] >> rename1 `IntCall fid` >> PairCases_on `fid` >>
      `arg_type_fits (lowered_value_type ce (Call ty (IntCall (fid0,fid1)) args drv)) ty` by
        (drule_all copy_lowered_fits_mods >> simp[expr_type_def]) >>
      fs[Once well_typed_expr_def, expr_type_def] >>
      drule_all expr_sim_inv_mods_return_type >> strip_tac >>
      `env_context_consistent env cx` by
        (drule expr_sim_inv_mods_env >> simp[env_consistent_def]) >>
      drule_all assign_post_signature_evaluates >> strip_tac >>
      fs[lowered_value_type_def] >> simp[lowered_value_type_def] >> rw[]) >>
  `post_value_type ce e = expr_type e` by metis_tac[post_value_type_not_int_call] >> simp[]
QED

Theorem linked_post_memory_size[local]:
  expr_sim_inv_mods mods ce cx env es /\
  evaluate_type (get_tenv cx) ty = SOME rt ==>
  type_memory_bytes ce ty = type_memory_size rt
Proof
  strip_tac >> irule typed_copy_memory_size >> qexists_tac `get_tenv cx` >>
  fs[expr_sim_inv_mods_def] >> metis_tac[]
QED

Theorem body_post_type_allocation_bound_mods:
  expr_body_pre_mods mods ce cx env e es ==>
  !tvt. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME tvt /\
    ~is_word_type (post_value_type ce e) ==>
    type_memory_bytes ce (post_value_type ce e) = type_memory_size tvt /\
    type_memory_size tvt < 2 ** 64
Proof
  strip_tac >> drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then strip_assume_tac assign_post_value_type_mods >>
  drule expr_body_pre_mods_type_evaluates >> simp[IS_SOME_EXISTS] >> strip_tac >>
  strip_tac >> conj_tac
  >- (irule linked_post_memory_size >> metis_tac[]) >>
  `~is_word_type (expr_type e)` by metis_tac[arg_type_fits_word_type] >>
  `type_alloc_ok ce (expr_type e)` by
    (irule alloc_limits_expr_type_alloc_ok >> fs[expr_body_pre_mods_def]) >>
  `type_memory_bytes ce (expr_type e) < 2 ** 64` by fs[type_alloc_ok_def] >>
  `type_memory_bytes ce (expr_type e) = type_memory_size x` by
    (irule linked_post_memory_size >> metis_tac[]) >>
  `type_memory_size tv <= type_memory_size x` by
    metis_tac[cj 1 arg_fits_evaluated_memory_size] >>
  irule arithmeticTheory.LESS_EQ_LESS_TRANS >> qexists_tac `type_memory_size x` >>
  fs[]
QED

Theorem body_post_value_read_typed_mods:
  expr_body_pre_mods mods ce cx env e es ==>
  ?rty. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME rty /\
    !gs tv ee v. eval_expr cx e (es with gas_obs := gs) = (INL tv,ee) /\
      read_result cx tv ee = (INL v,ee) ==> value_has_type rty v
Proof
  strip_tac >> drule_then strip_assume_tac assign_post_value_type_mods >>
  goal_assum (drule_at Any) >> rpt gen_tac >> strip_tac >>
  `bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee)` by simp[bind_def] >>
  Cases_on `is_word_type (expr_type e)`
  >- (drule_all expr_body_pre_mods_word_value >> fs[] >> metis_tac[]) >>
  drule_all copy_read_physical_type_gas_obs_mods >> strip_tac >> gvs[]
QED

Theorem gas_outcome_full_mods_pure_place_prefix:
  ~s.vs_halted /\ es.gas_obs = [] /\
  (!tail. a (es with gas_obs := tail) = (INL (p:place),es with gas_obs := tail)) /\
  storage_trace_frame a /\ (!x. storage_trace_frame (next x)) /\
  gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) mods cx st0
    (next p) (es,s,G,tn) Q R ==>
  gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind a next) (es,s,G,tn) Q R
Proof
  strip_tac >>
  `es with gas_obs := [] = es` by simp[evaluation_state_component_equality] >>
  irule (gas_outcome_full_mods_bind_all
    |> Q.INST [`Q1` |-> `\H res ee G1 tn1 t.
       res = INL p /\ ee = es /\ G1 = G /\ tn1 = tn /\ t = s`]) >>
  rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_place >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_place >> simp[]) >>
  simp[] >> qexists_tac `p` >> reverse conj_tac
  >- (irule gas_outcome_full_mods_pure >>
      reverse conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`G`,`es`,`INL p`,`s`,`tn`] >> simp[cj 1 gas_origin_ptr_path_rules]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> res = INL p /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  impl_tac >- fs[storage_trace_domain_def] >>
  disch_then (map_every SUBST_ALL_TAC o CONJUNCTS) >>
  disj1_tac >> qexists_tac `p` >> simp[NoAsms] >> first_assum ACCEPT_TAC
QED

Theorem assign_rhs_value_abort_post:
  expr_exit (res : value + exception) r /\ halt_exit H cx ee res r /\
  (ctx_has_dalloca ctx ==> !z. r = Halt z ==> allocas_below_fmp z) ==>
  ?exc. res = INR exc /\
    (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) (INR exc) gt r) /\
    halt_exit H cx ee (INR exc : unit + exception) r /\
    (ctx_has_dalloca ctx ==>
      !z. (r = Halt z \/ ?ir. r = IntRet ir z) ==> allocas_below_fmp z)
Proof
  strip_tac >> Cases_on `res` >> fs[expr_exit_def] >>
  fs[stmt_exit_ptr_def,
     INST_TYPE [alpha |-> ``:unit``, beta |-> ``:value``] expr_exit_INR_type,
     INST_TYPE [alpha |-> ``:unit``, beta |-> ``:value``] halt_exit_INR_type] >>
  rpt strip_tac >> fs[expr_exit_def]
QED
