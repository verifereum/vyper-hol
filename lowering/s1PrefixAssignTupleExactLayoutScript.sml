(* Join the tuple RHS prefix to the staged exact-layout stores. *)
Theory s1PrefixAssignTupleExactLayout
Ancestors
  s1PrefixAssignTupleExactLayoutCursor s1PrefixAssignTupleExactReplay
  s1PrefixDefs s1PrefixPreds s1PrefixCompose s1PrefixProps bodyFullAssignTuple
  loweringPosts bodyPtrDefs
  bodyFullPreds bodyFullTargetDefs bodyFullSimProjection bodyFullTupleTargetProjection
  bodySimFull bodySimStmtFacts bodyFullOfVV[qualified]
  exprSimSource exprSimDefs exprSimExtract32Post stmtSimAssignTuple
  tupleTargetStoreProps stmtSimForRounds vyperStatePreservation
  vyperStorageTrace vyperStorageFootprint vyperState vyperInterpreter
  bodyTupleExactStoreCursor list bodySim supportedStmtTraverse
  bodyGhostSiteFragment fragGasOriginPtr fragExec stateRelProj compileEnv
  externalEntryShape[qualified] loweringShapeDefs

Theorem tuple_assign_exact_owned_rhs_prefix:
  !cx gs e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!s'' tv t s'3' v t'.
       eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
       body_tuple_target_full_ok cx (TupleTarget gs) v) /\
    (!s'' tv t s'3' v t'.
       eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
       body_tuple_target_prefix_ok cx (TupleTarget gs) v) /\
    body_expr_full_ok cx e /\
    body_expr_prefix_ok cx e /\
    body_inv tops ctx cenv cx /\
    shadow_body_inv tops ctx shadow_ctx /\
    supported_stmt tops bindings (Assign (TupleTarget gs) e) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (Assign (TupleTarget gs) e) ==>
       occurs_abi_decode_target target tops) /\
    body_const_cells_agree [(NONE,tops)] cx env es /\
    expr_sim_inv cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (Assign (TupleTarget gs) e) = SOME env' /\
    ~supported_stmt_expr_exists (const_name_root cx) (Assign (TupleTarget gs) e) /\
    stmt_exprs_ok cenv (Assign (TupleTarget gs) e) /\
    call_evaluation_safe cx (int_calls_stmt (Assign (TupleTarget gs) e)) /\
    frame_ret_ok_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    well_typed_atarget env (TupleTarget gs) (lowered_value_type cenv e) /\
    lowered_value_type cenv e = expr_type e /\
    ~(?ids. gs = MAP (BaseTarget o NameTarget) ids /\ ids <> [] /\
            EVERY (\id. ?ty. FLOOKUP env.var_types id = SOME ty) ids) ==>
    stmt_frag_prefix (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (Assign (TupleTarget gs) e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Assign (TupleTarget gs) e)))
      (eval_stmt cx (Assign (TupleTarget gs) e)) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `well_typed_atarget env (TupleTarget gs) (expr_type e)` by fs[] >>
  drule_all tuple_targets_exact_typing >>
  disch_then (qx_choose_then `tys` (map_every assume_tac o CONJUNCTS)) >>
  `LIST_REL (\g ty. well_typed_atarget env g ty) gs tys` by
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> first_assum ACCEPT_TAC) >>
  qpat_assum `body_inv _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [body_inv_split_def]) >>
  `cenv.ce_module = NONE /\ cenv.ce_modules = [(NONE,tops)]` by
    fs[cenv_module_pins_def] >>
  `~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
     (Assign (TupleTarget gs) e)` by
    (drule_then assume_tac bodySingletonAllocationGuardsTheory.expr_sim_inv_unallocated_root_const >>
     metis_tac[cj 1 loweringShapeSourceTheory.supported_stmt_expr_exists_mono]) >>
  drule_then strip_assume_tac bodyInvCodePropsTheory.body_inv_main_code >>
  `expr_sim_inv_mods [(NONE,tops)] cenv cx env es` by
    fs[exprSimHypsDefsTheory.expr_sim_inv_split_def] >>
  `expr_body_pre_mods [(NONE,tops)] cenv cx env e es` by
    (mp_tac (Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`,
                     `ctx` |-> `ctx`, `bindings` |-> `bindings`, `gs` |-> `gs`,
                     `ret_ty` |-> `ret_ty`, `env'` |-> `env'`]
       tuple_assignment_rhs_pre) >> simp[]) >>
  `expr_body_pre cenv cx env e es` by
    (irule (Q.INST [`tops` |-> `tops`, `ctx` |-> `ctx`,
                     `s` |-> `Assign (TupleTarget gs) e`]
       stmtExprAllocationPrePropsTheory.body_inv_stmt_expr_pre_singleton) >>
     simp[supported_stmt_expr_exists_def, supported_assignment_exists_def] >>
     conj_tac >- (qexists_tac `gs` >> first_assum ACCEPT_TAC) >>
     qexistsl_tac [`ctx`,`tops`] >> simp[]) >>
  drule_then assume_tac expr_body_pre_gas_admissible >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (TupleT tys) e es` by metis_tac[body_expr_full_ok_simulations] >>
  `lowered_value_type cenv e = TupleT tys` by simp[] >>
  drule_all_then strip_assume_tac tuple_exact_rhs_unwrap_ready >>
  `expr_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (TupleT tys) e es` by metis_tac[cj 1 body_expr_prefix_ok_def] >>
  qpat_x_assum `cx_tops cx = tops` kall_tac >>
  rw[stmt_frag_prefix_def,stmt_frag_full_pre_def] >>
  drule_all tuple_assign_exact_rhs_parts >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 SUBST_ALL_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (qx_choosel_then [`vv`,`sc`,`op`,`su`,`shadow_su`,`staged`,`sl`,`elems`,`ss`,`shadow_ss`]
        (map_every assume_tac o CONJUNCTS)))))) >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x`
    by fs[ret_pc_ok_def] >>
  qpat_x_assum `expr_sim_prefix _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE[expr_sim_prefix_def,expr_sim_full_pre_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`su`,`shadow_sa`,`shadow_su`,`op`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  drule_at (Pat `expr_vv_sim_full _ _ _ _ _ _ _`)
    bodyFullOfVVTheory.expr_sim_full_of_vv_with_unwrap_owner >>
  disch_then (qspec_then `rty`
    (qspecl_then [`st0`,`sa`,`su`,`shadow_sa`,`shadow_su`,`op`,`s0`,`G0`,`tn0`] mp_tac)) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  simp[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >> strip_tac >>
  rewrite_tac[eval_assign_tuple_action] >>
  qpat_assum `gas_outcome_full F _ _ _ _ _ _ _ _`
    (mp_then Any irule gas_prefix_full_bind_replay) >>
  simp[storage_trace_frame_bind_all,evaluate_storage_trace_frame,
       storage_trace_frame_read_result,requests_outcomes_frame_bind_all,
       evaluate_requests_outcomes_frame,requests_outcomes_frame_read_result] >>
  (reverse conj_tac >- (rpt strip_tac >> rename1 `expr_exit result _` >>
    Cases_on `result` >> fs[expr_exit_def])) >>
  map_every qx_gen_tac [`marks`,`source_v`,`mid`,`G1`,`tn1`,`t`] >> strip_tac >>
  suspend "stores"
QED

Resume tuple_assign_exact_owned_rhs_prefix[stores]:
  `?tvs vs u Gu tu.
     source_v = ArrayV (TupleV vs) /\
     evaluate_type (get_tenv cx) (TupleT tys) = SOME (TupleTV tvs) /\
     values_have_types tvs vs /\ val_wf (TupleTV tvs) (ArrayV (TupleV vs)) /\
     tuple_exact_prefix_inv (cenv,cx,env,tops,bindings)
       (DF,lo,d,ctx,func,shadow_func,st0) (sa,sb,shadow_sb) (es,s0,G0,tn0)
       (gs,tys,tvs,vs) gs vs (mid with gas_obs := []) u Gu tu /\
     (!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       (t,G1,tn1) [] (OK u,Gu,tu))` by
    (irule tuple_exact_prefix_cursor_init >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     qexistsl_tac [`e`,`elems`,`marks`,`op`,`shadow_ss`,`sl`,`ss`,`staged`,`su`,`vv`] >>
     `cs_extends sa su` by metis_tac[compileEnvTheory.cs_extends_trans] >>
     simp[] >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     simp[extract32_expr_post_end_gas_obs] >>
     qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >>
     `ghost_inv_at (DF H) lo d cenv cx (mid with gas_obs := []) G1 tn1 t` by
       (qpat_assum `ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t` mp_tac >>
        simp[NoAsms,ghost_inv_at_def] >> strip_tac >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `post_value_type cenv e = TupleT tys` by metis_tac[post_value_type_lowered] >>
     `(mid with gas_obs := []).scopes = mid.scopes` by simp[] >>
     `vv_location vv <> SOME LocMemory ==>
        expr_val_own cenv cx (TupleT tys) sa su mid source_v op t` by
       (qpat_assum `post_value_type cenv e = TupleT tys` (fn ty_eq =>
          qpat_assum `_ ==> expr_val_own cenv cx (post_value_type cenv e) sa su mid source_v op t`
            (mp_tac o PURE_REWRITE_RULE [ty_eq])) >>
        simp[compileEnvTheory.is_word_type_def, compileEnvTheory.is_bytestring_type_def]) >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     conj_tac >-
      (disch_then (fn guard =>
         qpat_assum `vv_location vv <> SOME LocMemory ==>
           expr_val_own cenv cx (TupleT tys) sa su mid source_v op t`
           (fn own => mp_tac (MP own (CONJUNCT1 guard)))) >>
       simp[expr_val_own_def]) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `source_v = ArrayV (TupleV vs)` SUBST_ALL_TAC >>
  `assign_tuple_targets cx (TupleTarget gs) (ArrayV (TupleV vs)) =
     assign_tuple_target_list cx gs vs` by simp[Once evaluate_def] >>
  `?tv er. eval_expr cx e (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
       (INL tv,er) /\
     read_result cx tv er = (INL (ArrayV (TupleV vs)),mid with gas_obs := [])` by
    (qpat_assum `!tail. bind (eval_expr cx e) _ _ = _`
       (qspec_then `[]` (mp_tac o MATCH_MP bind_split)) >> simp[]) >>
  `body_tuple_targets_full_ok cx gs vs /\ body_tuple_targets_prefix_ok cx gs vs` by
    (conj_tac
     >- (qpat_assum `!a b c d e f. _ ==> body_tuple_target_full_ok _ _ _`
           (drule_all_then mp_tac) >> simp[Once body_tuple_target_full_ok_def]) >>
     qpat_assum `!a b c d e f. _ ==> body_tuple_target_prefix_ok _ _ _`
       (drule_all_then mp_tac) >> simp[Once body_tuple_target_prefix_ok_def]) >>
  `gas_admissible (assign_tuple_target_list cx gs vs) (stmt_res_ok lctx) mid` by
    (qpat_assum `gas_admissible (eval_stmt cx _) _ es`
       (assume_tac o REWRITE_RULE[eval_assign_tuple_action]) >>
     drule_all gas_admissible_bind_tail >> simp[]) >>
  qhdtm_x_assum `tuple_exact_prefix_inv`
    (CONJUNCTS_THEN2 assume_tac
       (qx_choosel_then [`tys1`,`tvs1`,`ops1`,`k`,`p`,`cur`,`shadow_cur`] strip_assume_tac) o
     PURE_REWRITE_RULE[tuple_exact_prefix_inv_def]) >>
  suspend "store_placement"
QED

Resume tuple_assign_exact_owned_rhs_prefix[store_placement]:
  qhdtm_assum `tuple_exact_store_cursor`
    (map_every assume_tac o CONJUNCTS o
     PURE_REWRITE_RULE[tuple_exact_store_cursor_def,tuple_exact_cursor_common_def]) >>
  drule_all_then assume_tac tuple_assignment_no_param >>
  `cs_extends cur sb` by
    (mp_tac (Q.SPECL [`cenv`,`tys1`,`gs`,`ops1`,`cur`]
       (cj 5 externalEntryShapeTheory.stmt_list_helpers_labels)) >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sa cur) /\
   EVERY (\i. i.inst_opcode <> PARAM) (added_insts cur sb)` by
    (conj_tac
     >- (mp_tac (Q.INST [`a` |-> `sa`, `b` |-> `sa`, `c` |-> `cur`, `d` |-> `sb`]
           tuple_code_interval_no_param) >> simp[cs_extends_refl]) >>
     mp_tac (Q.INST [`a` |-> `sa`, `b` |-> `cur`, `c` |-> `sb`, `d` |-> `sb`]
       tuple_code_interval_no_param) >> simp[cs_extends_refl]) >>
  `fn_has_code sa cur func` by metis_tac[fn_has_code_split] >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  `storage_trace_domain cx st0 es.storage_trace` by
    (`storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
       simp[storage_trace_frame_bind_all,evaluate_storage_trace_frame,
            storage_trace_frame_read_result] >>
     qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _`
       (qspec_then `[]` assume_tac) >>
     drule_all storage_trace_frame_prefix >> simp[] >> strip_tac >>
     metis_tac[storage_trace_domain_prefix]) >>
  `alloca_inv s0` by
    (qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon es.storage_trace` mp_tac) >>
     impl_tac >- simp[GSYM storage_trace_domain_def] >>
     disch_then (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stmt_state_rel_local_ptrs_alloca o CONJUNCT1)) >>
  `gas_origin_ptr_path F (DF (storage_trace_horizon mid.storage_trace),lo,
       gas_explicit_sites ctx shadow_ctx,ctx,func,PG) (s0,G0,tn0) marks (OK u,Gu,tu)` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
       gas_origin_ptr_path _ _ (s0,G0,tn0) marks (OK t,G1,tn1) /\ _`
       (drule_then (fn rhs => qspecl_then [`t`,`G1`,`tn1`,`[]`,`OK u`,`Gu`,`tu`] mp_tac
          (MATCH_MP gas_origin_ptr_path_append (CONJUNCT1 rhs)))) >>
     simp[]) >>
  `ghost_sites_placed ctx Gu u` by
    (drule_then assume_tac bodySimTheory.body_inv_contract >>
     qpat_assum `gas_origin_ptr_path _ _ (s0,G0,tn0) marks (OK u,Gu,tu)` (fn path =>
       qpat_assum `contract_inv _ _ ctx cenv cx` (fn inv =>
         qpat_assum `cs_extends sa cur`
           (mp_then (Pat `cs_extends _ _`) mp_tac (MATCH_MP (MATCH_MP
             (REWRITE_RULE[GSYM AND_IMP_INTRO] ghost_sites_placed_compiled_fragment)
             path) inv)))) >>
     asm_rewrite_tac[]) >>
  `gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cx st0
      (assign_tuple_target_list cx gs vs) (mid with gas_obs := [],u,Gu,tu)` by
    (qhdtm_assum `tuple_exact_store_cursor`
       (mp_then Any irule tuple_assign_exact_residual_store_prefix) >>
     simp[] >>
     qexists_tac `stmt_res_ok lctx` >> first_assum ACCEPT_TAC) >>
  (* Staging precedes the stores but consumes no marks. *)
  `gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cx st0
      (assign_tuple_target_list cx gs vs) (mid with gas_obs := [],t,G1,tn1)`
    suffices_by simp[gas_prefix_full_def] >>
  qpat_assum `gas_prefix_full _ _ _ (assign_tuple_target_list cx gs vs) _`
    (mp_then Any irule gas_prefix_full_zero_prefix_guarded) >>
  simp[evaluate_storage_trace_frame]
QED

Finalise tuple_assign_exact_owned_rhs_prefix
