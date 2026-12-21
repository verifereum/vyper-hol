Theory s1PrefixExtend
Ancestors
  s1PrefixPreds s1PrefixDefs s1PrefixAppendSourceChildren s1PrefixCompose
  s1PrefixTarget s1PrefixOfVV s1PrefixImmutableTargetPlace s1PrefixProps
  bodyFullExtendCodeCuts bodyFullExtendSource bodyFullTarget bodyFullTargetDefs
  bodyFullTargetRoots bodyFullPreds bodyFullPredsMods bodyFullShadowBodyInv
  bodyFullIfExpReach bodyInvCodeProps bodySim bodySingletonAllocationGuards
  bodySimAugPlaceLoad bodyMemoryDefs targetPlaceSim targetIndexPreProjection
  bodyPtrPopTargetFragTransport
  tuplePlaceTargetGas bodyExprPreFacts stmtExprAllocationPreProps contractInvContextProps
  exprSimDefs exprSimHypsDefs exprSimSource exprSimHyps exprSimMemorySource
  exprSimAbiDecodeEntryTyping exprBodyPreProps exprLoweringProps exprLowering exprOperandVar
  gasOutcomeFull gasOutcomeFullCompose gasShadow loweringPosts compileEnv compileUnit
  supportedStmtTraverse vyperTypeCallGraph vyperTypeCallStackSoundness vyperTypeEvalProofs
  vyperTypeSystem vyperInterpreter vyperState vyperStorageTrace vyperStorageFootprint
  fragGasOriginPtr alist list pair sum
Libs
  pairLib

val extend_cut_outcome_tac =
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full F _ _ _ _ (eval_target_place cx t) _ targetQ targetR` >>
  `gas_outcome_full F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    tops cx st0 (eval_target_place cx t) (es,s0,G0,tn0)
    (\H res ee G tn u. targetQ H res ee G tn u /\
      (!fn i z. frag_reachable ctx func u fn i z ==> dalloca_fmp_headroom i z)) targetR` by
    (irule gas_outcome_full_post_path >>
     qpat_assum `gas_outcome_full F _ _ _ _ _ _ targetQ targetR` (irule_at Any) >>
     simp[] >> rpt strip_tac >> drule_all_then ACCEPT_TAC gas_origin_ptr_path_dalloca_fmp_headroom);

fun extend_project_outcome_tac shape_tac =
  irule gas_outcome_full_post_source >>
  qpat_assum `gas_outcome_full F _ _ _ _ _ _ (\H res ee G tn u. _ /\ _) targetR`
    (irule_at Any) >>
  simp[Abbr `cutQ`, Abbr `targetR`, Abbr `targetQ`] >>
  conj_tac
  >- (qx_genl_tac [`H`,`res`,`ee`,`G`,`tn`,`v`] >> strip_tac >>
      `?dst loc. r = (dst,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap))))` by shape_tac >>
      `return_buf_frame d cenv sp v` by
        (irule return_buf_frame_frame >> qexistsl_tac [`cenv`,`s0`,`sa`] >>
         fs[ci_mono_def,target_post_def,imm_target_post_def]) >>
      fs[target_post_def,imm_target_post_def] >> first_assum ACCEPT_TAC)
  >> rpt gen_tac >> Cases_on `res` >> simp[expr_exit_def];

Theorem body_extend_case_prefix:
  !cx t e.
  (!s'' p t'.
       eval_target_place cx t s'' = (INL p,t') ==> body_expr_full_ok cx e) /\
  (!s'' p t'.
       eval_target_place cx t s'' = (INL p,t') ==> body_expr_prefix_ok cx e) /\
  body_base_target_full_ok cx t /\
  body_base_target_prefix_ok cx t ==>
  body_stmt_prefix_ok cx (Extend t e)
Proof
  rpt gen_tac >> strip_tac >>
  simp[body_stmt_prefix_ok_def, stmt_frag_prefix_def] >>
  rpt gen_tac >> strip_tac >>
  qx_genl_tac [`st0`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`s0`,`G0`,`tn0`,`ce`] >>
  disch_tac >>
  qpat_assum `stmt_frag_full_pre _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [stmt_frag_full_pre_def]) >>
  drule_all_then (CONJUNCTS_THEN2 SUBST_ALL_TAC
    (qx_choosel_then [`r`,`ancestors`,`sp`,`shadow_sp`] strip_assume_tac))
    extend_paired_code_cuts >>
  drule_then (qx_choosel_then [`elem`,`cap`,`src_ty`,`src_cap`] strip_assume_tac)
    extend_typing_target >>
  drule_then assume_tac body_inv_contract >>
  drule_then strip_assume_tac body_inv_main_code >>
  drule_then (assume_tac o CONJUNCT1) body_inv_module_locations >>
  drule_then assume_tac contract_inv_cenv_modules >>
  `cenv.ce_modules = [(NONE,cx_tops cx)]` by fs[] >>
  drule_then assume_tac contract_inv_singleton_source_modules >>
  drule body_inv_unit_immutable_layout >> simp[] >> strip_tac >>
  `module_body_inv [(NONE,tops)] cenv.ce_module tops cenv cx` by
    (simp[] >> drule_then ACCEPT_TAC body_inv_module) >>
  `expr_sim_inv_mods [(NONE,tops)] cenv cx env es` by fs[expr_sim_inv_split_def] >>
  `~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Extend t e)` by
    drule_all_then (ACCEPT_TAC o CONJUNCT1) legacy_stmt_allocation_guards >>
  `target_indices_pre_mods [(NONE,tops)] cenv cx env t` by
    (match_mp_tac (Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`,
       `ctx` |-> `ctx`, `bindings` |-> `bindings`, `e` |-> `e`,
       `env'` |-> `env'`, `es` |-> `es`, `ret_ty` |-> `ret_ty`]
       extend_main_target_indices_pre) >>
     simp[main_module_def, alistTheory.ALOOKUP_def]) >>
  `target_indices_pre cenv cx env t` by
    (drule_all target_indices_pre_mods_singleton >>
     disch_then (qspecl_then [`env`,`t`] (fn th => simp[GSYM th]))) >>
  `call_evaluation_safe cx (int_calls_target t)` by
    (qpat_assum `call_evaluation_safe cx (int_calls_stmt (Extend t e))`
      (ACCEPT_TAC o MATCH_MP call_evaluation_safe_append_left o
       PURE_REWRITE_RULE [int_calls_stmt_def])) >>
  `gas_admissible (eval_target_place cx t) target_place_res_ok es` by
    (match_mp_tac (Q.INST [`env` |-> `env`, `ty` |-> `ArrayT elem (Dynamic cap)`]
       tuple_place_target_gas_admissible) >>
     fs[well_typed_target_def, expr_sim_inv_mods_def]) >>
  `(!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x)` by
    fs[ret_pc_ok_def] >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    metis_tac[body_inv_no_phi] >>
  qabbrev_tac `cutQ = \H (res : place + exception) ee Gm tm u.
    (?dst loc. r = (dst,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap))))) /\
    stmt_state_rel H ctx func cenv cx ee u /\ storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx ee Gm tm u /\
    u.vs_current_bb = sp.cs_current_bb /\ u.vs_inst_idx = LENGTH sp.cs_current_insts /\
    alloca_history func u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
    ghost_sites_placed ctx Gm u /\
    return_buf_frame d cenv sp u /\ ~u.vs_halted /\ ee.gas_obs = [] /\
    (!fn i z. frag_reachable ctx func u fn i z ==> dalloca_fmp_headroom i z)` >>
  `gas_outcome_full F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     tops cx st0 (eval_target_place cx t) (es,s0,G0,tn0) cutQ
     (\H res ee gt r. ISR res) /\
   gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cx st0 (eval_target_place cx t) (es,s0,G0,tn0)` by suspend "target" >>
  rewrite_tac[gas_prefix_full_extend_children] >>
  irule gas_prefix_full_bind >>
  qpat_assum `gas_outcome_full F _ _ _ _ _ _ cutQ _` (irule_at Any) >>
  BETA_TAC >> simp[evaluate_storage_trace_frame, evaluate_requests_outcomes_frame] >>
  qx_genl_tac [`marks`,`p`,`mid`,`Gm`,`tm`,`u`] >> strip_tac >>
  suspend "rhs"
QED

Resume body_extend_case_prefix[target]:
  Cases_on `immutable_root cx t` >- suspend "immutable" >>
  suspend "ordinary"
QED

Resume body_extend_case_prefix[ordinary]:
  `target_pre cenv cx env t es` by simp[target_pre_def] >>
  `gas_admissible (eval_base_place cx t) target_res_ok es` by
    (irule get_place_base_admissible >> simp[GSYM eval_target_place_as_bind]) >>
  conj_tac
  >- suspend "ordinary_full" >>
  `gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cx st0 (eval_base_place cx t) (es,s0,G0,tn0)` by
    (irule body_target_sim_prefix >> asm_simp_tac bool_ss [] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`cenv`,`d`,`env`,`r`,`sa`,`sp`,`shadow_func`,`shadow_sa`,`shadow_sp`,
                   `tops`,`Type (ArrayT elem (Dynamic cap))`] >>
     asm_simp_tac bool_ss [] >> rpt conj_tac >> asm_rewrite_tac[] >>
     rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  `!ee. SND (eval_target_place cx t ee) = SND (eval_base_place cx t ee)` by
    simp[eval_target_place_as_bind, get_place_bind_state] >>
  drule gas_prefix_full_state_cong >> simp[]
QED

Resume body_extend_case_prefix[ordinary_full]:
  `target_place_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx env t es` by
    (irule body_target_place_sim_full >>
     qexistsl_tac [`[]`,`[(NONE,tops)]`,`tops`] >>
     simp[body_base_target_full_ok_mods_singleton, target_pre_mods_singleton,
          GSYM shadow_body_inv_split_def]) >>
  qpat_x_assum `target_place_sim_full _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [target_place_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`ArrayT elem (Dynamic cap)`,`sa`,`sp`,
    `shadow_sa`,`shadow_sp`,`r`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (asm_simp_tac bool_ss [] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  simp[GSYM gas_outcome_full_singleton_def] >> disch_tac >>
  extend_cut_outcome_tac >>
  extend_project_outcome_tac
    (PairCases_on `r` >> Cases_on `p` >>
     fs[target_post_def, value_type_place_def, place_ptr_rel_def] >> metis_tac[])
QED

Resume body_extend_case_prefix[immutable]:
  `IS_SOME (type_place_target env t)` by simp[] >>
  drule_all typed_immutable_target_root >>
  disch_then (qx_choosel_then [`src`,`id`,`root_ty`] strip_assume_tac) >>
  `src = NONE /\ IS_SOME (FLOOKUP cenv.ce_module_vars (src,id))` by
    (fs[expr_sim_inv_split_def] >> metis_tac[optionTheory.NOT_NONE_SOME, optionTheory.IS_SOME_EXISTS]) >>
  qpat_x_assum `src = NONE` SUBST_ALL_TAC >>
  `~cx_const_name cx (NONE,id)` by simp[cx_const_name_split_def] >>
  conj_tac >- suspend "immutable_full" >>
  `?tv. evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME tv` by
    (`well_formed_vtype env.type_defs (Type (ArrayT elem (Dynamic cap)))` by
       (match_mp_tac (Q.SPECL [`t`,`env`,`cx`,`es`,`Type (ArrayT elem (Dynamic cap))`]
          type_place_target_well_formed_vtype_stmt) >> simp[] >>
        drule_then ACCEPT_TAC expr_sim_inv_mods_env) >>
     `env.type_defs = get_tenv cx` by drule_then ACCEPT_TAC abi_decode_inv_type_env >>
     fs[well_formed_vtype_def, well_formed_type_def, optionTheory.IS_SOME_EXISTS]) >>
  irule immutable_target_place_prefix >> simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`cenv`,`d`,`env`,`r`,`sa`,`sp`,`shadow_func`,`shadow_sa`,`shadow_sp`,
                `tops`,`tv`,`ArrayT elem (Dynamic cap)`] >>
  simp[well_typed_target_def] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume body_extend_case_prefix[immutable_full]:
  `imm_target_place_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx env t es` by
    (irule body_imm_target_place_sim_full >>
     simp[] >> qexistsl_tac [`[]`,`[(NONE,tops)]`,`tops`] >>
     fs[body_base_target_full_ok_mods_singleton, shadow_body_inv_split_def] >>
     metis_tac[target_indices_pre_mods_index]) >>
  qpat_x_assum `imm_target_place_sim_full _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [imm_target_place_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`ArrayT elem (Dynamic cap)`,`sa`,`sp`,
    `shadow_sa`,`shadow_sp`,`r`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (asm_simp_tac bool_ss [] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  simp[GSYM gas_outcome_full_singleton_def] >> disch_tac >>
  extend_cut_outcome_tac >>
  extend_project_outcome_tac
    (PairCases_on `r` >> fs[imm_target_post_def])
QED

Resume body_extend_case_prefix[rhs]:
  qunabbrev_tac `cutQ` >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  `eval_target_place cx t (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL p,mid)` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       (drule_then (strip_assume_tac o BETA_RULE)) >>
     `mid with gas_obs := [] = mid` by simp[evaluation_state_component_equality] >>
     qpat_assum `mid with gas_obs := [] = mid` (fn clear =>
       qpat_assum `!tail. eval_target_place cx t _ = (INL p,mid with gas_obs := tail)`
         (qspec_then `[]` (ACCEPT_TAC o PURE_REWRITE_RULE [APPEND_NIL,clear])))) >>
  `body_expr_prefix_ok cx e` by
    (qpat_assum `!ss pp tt. eval_target_place cx t ss = (INL pp,tt) ==> body_expr_prefix_ok cx e`
       (drule_then ACCEPT_TAC)) >>
  `expr_sim_inv cenv cx env mid` by
    (irule aug_place_target_inv >>
     goal_assum (drule_at (Pat `eval_target_place _ _ _ = _`)) >> simp[]) >>
  `body_const_cells_agree [(NONE,tops)] cx env mid` by
    (irule body_const_cells_agree_target >>
     goal_assum (drule_at (Pat `eval_target_place _ _ _ = _`)) >> simp[]) >>
  `expr_body_pre cenv cx env e mid` by
    (match_mp_tac (Q.INST [`tops` |-> `tops`, `ctx` |-> `ctx`, `s` |-> `Extend t e`]
       body_inv_stmt_expr_pre_singleton) >>
     simp[supported_stmt_expr_exists_def] >> strip_tac >>
     mp_tac (Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`,
       `ctx` |-> `ctx`, `target` |-> `t`, `env'` |-> `env'`,
       `bindings` |-> `bindings`, `ret_ty` |-> `ret_ty`, `env` |-> `env`, `e` |-> `e`]
       extend_main_rhs_pre) >> simp[main_module_def, alistTheory.ALOOKUP_def]) >>
  `arg_type_fits (lowered_value_type cenv e) (ArrayT src_ty (Dynamic src_cap))` by
    (drule_then mp_tac expr_body_pre_lowered_fits >> simp[]) >>
  `?src_elem n. lowered_value_type cenv e = ArrayT src_elem (Dynamic n)` by
    (Cases_on `lowered_value_type cenv e` >> gvs[arg_type_fits_def] >>
     rename1 `arg_type_fits (ArrayT _ bound) _` >> Cases_on `bound` >>
     gvs[arg_type_fits_def]) >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (drule_then (strip_assume_tac o BETA_RULE)) >>
  suspend "rhs_entry"
QED

Resume body_extend_case_prefix[rhs_entry]:
  qpat_assum `!dst loc elem cap src_ty src_bound. _ ==> _`
    (qspecl_then [`dst`,`loc`,`elem`,`cap`,`src_elem`,`Dynamic n`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choosel_then [`vv`,`sm`,`shadow_sm`,`sr`] strip_assume_tac) >>
  `expr_vv_sim_full_pre (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx
      (expr_type e) e mid (st0,sp,sm,shadow_sp,shadow_sm,vv,u,Gm,tm)` by
    suspend "rhs_pre" >>
  `expr_vv_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx
      (expr_type e) e mid` by
    (qpat_x_assum `body_expr_prefix_ok cx e`
       (strip_assume_tac o ONCE_REWRITE_RULE [body_expr_prefix_ok_def]) >>
     first_x_assum (drule_at (Pat `expr_body_pre _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `body_inv _ _ _ _`)) >> simp[]) >>
  qpat_x_assum `expr_vv_sim_prefix _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [expr_vv_sim_prefix_def]) >>
  disch_then (drule_then ACCEPT_TAC)
QED

Resume body_extend_case_prefix[rhs_pre]:
  `local_ptrs_reserved cenv sp` by
    (irule local_ptrs_reserved_next_var >> goal_assum (drule_at Any) >> fs[ci_mono_def]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sp x` by
    metis_tac[compiler_ci_mono_not_fresh] >>
  `gas_admissible (eval_expr cx e) expr_vv_res_ok mid` by
    (irule forced_expr_admissible_raw >> irule expr_body_pre_gas_admissible >>
     goal_assum (drule_at Any)) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid u /\
    storage_well_formed_on cx mid (FST H) /\ ghost_inv_at (DF H) lo d cenv cx mid Gm tm u` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       (qspec_then `H` (drule_then (strip_assume_tac o BETA_RULE))) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[expr_vv_sim_full_pre_def] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise body_extend_case_prefix
