Theory bodyFullForIteratorHeld
Ancestors
  compileUnit
  vyperSubscriptOverlap[qualified]
  contractInvContextProps
  bodyFullForArrayBranch forNestedArrayCapture[qualified,ignore_grammar]
  vyperTypeContract[qualified,ignore_grammar]
  forCapturedArraySnapshot forSelectedImmutableLayout forSelectedImmutableLinkedLayout
  forImmutableIteratorRoot bodyFullAssignAttrStorageSource[qualified]
  forCapturedStorageContinue[qualified,ignore_grammar]
  forImmutableBodyProjection[qualified,ignore_grammar]
  vyperTypeConstantFold[qualified,ignore_grammar]
  bodyFullPostsMods[qualified] bodyFullPredsMods[qualified] bodyFullShadowBodyInv[qualified] bodyInvSplit[qualified] exprSimHypsDefs[qualified]


(* TEMPORARILY CHEATED - abstract-call admission, round 09: bypassed to count breaks
Proof
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?tgt src name ts. loop_iterator_place _ = _ /\ _`
    (qx_choosel_then [`tgt`,`src`,`name`,`ts`] (map_every assume_tac o CONJUNCTS)) >>
  `IS_SOME (find_var_decl_by_name name ts)` by
    (qpat_x_assum `(?tr ty slot. _ /\ _) \/ _` strip_assume_tac >> simp[]) >>
  irule for_array_expr_cut_frag_full >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`bindings`,`env`,`env'`,`exps`,`mods`,`tops`] >> asm_rewrite_tac[] >>
  map_every qx_gen_tac [`st0`,`sa`,`sb`,`sha`,`shb`,`s0`,`G0`,`tn0`,`vv`,
    `se`,`she`,`bd`,`tyv`,`marks`,`rv`,`em`,`G`,`tn`,`u`] >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `obs = gas_explicit marks s0.vs_gas_readings` >>
  `valid_horizon cx st0 (storage_trace_horizon em.storage_trace) em.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> for_array_expr_endpoint _ _ _ _ _ _ _ _ _ _ _ _`
    (drule_then (map_every assume_tac o CONJUNCTS o
       REWRITE_RULE [bodyFullForExprCutTheory.for_array_expr_endpoint_def])) >>
  `em with gas_obs := [] = em` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  `eval_expr cx e (es with gas_obs := obs) = (INL rv,em)` by
    (qpat_assum `em with gas_obs := [] = em` (fn eq =>
       qpat_assum `!tail. eval_expr cx e _ = _` (qspec_then `[]` mp_tac) >>
       simp[NoAsms,eq])) >>
  `expr_body_pre_mods mods cenv cx env e (es with gas_obs := obs)` by
    (qpat_assum `expr_body_pre_mods mods cenv cx env e es` mp_tac >>
     simp_tac (srw_ss()) [exprSimHypsDefsTheory.expr_body_pre_mods_def,
                         exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]) >>
  drule_at_then (Pat `eval_expr cx e _ = _`) drule_all
    forNestedArrayCaptureTheory.nested_storage_array_capture_mods >>
  disch_then (DISJ_CASES_THEN2 (qx_choose_then `av` assume_tac)
    (qx_choosel_then [`tr`,`slot`] assume_tac))
  >- suspend "snapshot" >> suspend "storage"
QED
*)
Theorem compile_for_storage_subplace_array_frag_full:
  !cx id typ e n body DF lo d PG tops bindings ctx shadow_ctx func
   shadow_func cenv env env' ret_ty lctx RetQ es.
    (!tenv s'' tyv t s'3' vs t' s'4' x t''.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' =
       (INL tyv,t) /\ eval_iterator cx (Array e) s'3' = (INL vs,t') /\
       check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" s'4' =
       (INL x,t'') ==>
       body_for_full_ok_mods mods exps cx tyv id body vs) /\
    (!tenv s'' tyv t.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' =
       (INL tyv,t) ==>
       body_iterator_full_ok_mods mods exps cx (Array e)) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\ supported_stmt (main_module mods) bindings (For id typ (Array e) n body) /\
    (!target. supported_stmt_expr_exists
       (expr_abi_decode_target_root target) (For id typ (Array e) n body) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    stmt_loop_calls_ok mods (For id typ (Array e) n body) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (For id typ (Array e) n body) = SOME env' /\
    ~supported_expr_exists (const_name_root_mods mods) e /\
    stmt_exprs_ok cenv (For id typ (Array e) n body) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (For id typ (Array e) n body) /\
    (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
                (vyperSubscriptOverlap$accesses_stmt (For id typ (Array e) n body)) /\
           IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
           IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
    call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n body)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    ~(?ty nid. e = TopLevelName ty nid) /\
    (?tgt src name ts. loop_iterator_place e = SOME tgt /\
       target_root tgt = TopLevelNameTarget (src,name) /\
       ALOOKUP mods src = SOME ts /\
       ((?tr ty slot.
           find_var_decl_by_name name ts = SOME (StorageVarDecl tr ty,name) /\
           lookup_var_slot_from_layout cx tr src name = SOME slot) \/
        (?tr kt vt slot.
           find_var_decl_by_name name ts = SOME (HashMapVarDecl tr kt vt,name) /\
           lookup_var_slot_from_layout cx tr src name = SOME slot))) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (For id typ (Array e) n body))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n body)))
      (eval_stmt cx (For id typ (Array e) n body)) es
Proof
  cheat
QED

(* TEMPORARILY CHEATED - abstract-call admission, round 09: bypassed to count breaks
Resume compile_for_storage_subplace_array_frag_full[snapshot]:
  `post_value_type cenv e = ArrayT typ bd` by
    (`post_value_type cenv e = expr_type e` suffices_by simp[] >>
     irule loweringPostsTheory.post_value_type_not_int_call >> rpt strip_tac >>
     gvs[vyperTypeContractTheory.loop_iterator_place_def]) >>
  irule for_array_snapshot_continue_full >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `obs` >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (disj1_tac >> qexists `av` >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`bd`,`bindings`,`env`,`env'`,`exps`,`mods`,`ret_ty`,`se`,`sha`,`shadow_func`,
            `shb`,`she`,`tops`,`typ`,`vv`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- simp[] >> conj_tac >-
    (rewrite_tac[bodyFullForArrayRoundTheory.for_nonslot_code_frame_def] >>
     qpat_assum `!v. rv = Value v /\ _ ==> _` (qspec_then `ArrayV av` mp_tac) >>
     Cases_on `vv` >> simp[contextTheory.vv_location_def,
        compileEnvTheory.is_word_type_def,compileEnvTheory.is_bytestring_type_def]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
*)

(* TEMPORARILY CHEATED - abstract-call admission, round 09: bypassed to count breaks
Resume compile_for_storage_subplace_array_frag_full[storage]:
  qpat_x_assum `rv = PlaceR _` SUBST_ALL_TAC >>
  drule_then (fn th => pure_once_rewrite_tac[th])
    bodyInvCodePropsTheory.contract_inv_cenv_modules >>
  irule forCapturedStorageContinueTheory.for_captured_storage_continue_full_mods >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qexists `obs` >> first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qexistsl [`se`,`vv`] >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     disj2_tac >> qexistsl [`tgt`,`(src,name)`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `exps` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`bindings`,`env`,`env'`,`ret_ty`,`sha`,`shadow_func`,`shb`,`tops`,`typ`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
*)

(* TEMPORARILY CHEATED - abstract-call admission, round 09: bypassed to count breaks
Finalise compile_for_storage_subplace_array_frag_full
*)

(* A code-backed iterator needs only the selected array, not a frame for its root. *)
Theorem selected_array_code_frame:
  !body. ALOOKUP cx.sources cx.txn.target = SOME mods /\
  loop_iterator_place e = SOME tgt /\
  vyperTypeSystem$place_access tgt [] = (TopLevelNameTarget (src,name),attrs) /\
  vyperTypeSystem$iterator_unmodified (Array e) body /\
  stmt_loop_calls_ok mods (For id typ (Array e) n body) /\
  path = MAP AttrSubscript attrs ++ tail /\
  lookup_immutable cx em src name = SOME (rt,old) /\
  evaluate_subscripts rt old (MAP AttrSubscript attrs) = INL (ArrayV pav) /\
  evaluate_subscripts rt old path = INL (ArrayV av) /\
  expr_sim_inv_mods mods c cx env em /\ ~cx_const_name_mods mods (src,name) /\
  runtime_place_typed cx em (ImmutablePlace src name path) (ArrayTV tyv bd) /\
  evaluate_type (get_tenv cx) (ArrayT typ bd) = SOME (ArrayTV tyv bd) /\
  post_value_type c e = ArrayT typ bd ==>
  !a. read_result cx (PlaceR (ImmutablePlace src name path)) em = (INL (ArrayV a),em) ==>
  for_nonslot_code_frame mods c cx env ctx func id e body
    (case vv_location vv of NONE => LocMemory | SOME l => l)
    (PlaceR (ImmutablePlace src name path)) vv a em u
Proof
  gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  gen_tac >> disch_tac >>
  `read_result cx (PlaceR (ImmutablePlace src name path)) em = (INL (ArrayV av),em)` by
    drule_all_then ACCEPT_TAC immutable_lookup_read_path >>
  `a = av` by fs[] >> pop_assum SUBST_ALL_TAC >>
  rewrite_tac[bodyFullForArrayRoundTheory.for_nonslot_code_frame_def] >> disch_tac >>
  `vv_location vv = SOME LocCode` by (Cases_on `vv_location vv` >> gvs[]) >>
  qexistsl [`src`,`name`,`path`] >> simp[NoAsms] >>
  map_every qx_gen_tac [`es`,`eb`,`obs`,`raw`,`ef`,`ep`,`dtv`,`v`,`H`,`z`,`bw`] >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `read_result _ _ es = _`
    (mp_then Any
       (qx_choosel_then [`imms`,`tv`,`root`] strip_assume_tac o CONJUNCT2)
       vyperTypeConstantFoldTheory.constant_immutable_read_inv) >>
  `lookup_immutable cx (eb with gas_obs := obs) src name = SOME (tv,root)` by
    (`eb.immutables = es.immutables` by
       gvs[vyperStateTheory.push_scope_with_var_def,vyperStateTheory.return_def] >>
     simp[immutable_lookup_cell]) >>
  drule_at_then (Pat `eval_stmts _ _ _ = _`)
    (drule_all_then (qx_choose_then `new_root` strip_assume_tac))
    forImmutableBodyProjectionTheory.for_selected_immutable_array_body_observation_mods >>
  `lookup_immutable cx ep src name = SOME (tv,new_root)` by
    fs[immutable_lookup_cell] >>
  conj_tac >- drule_all_then ACCEPT_TAC immutable_lookup_read_path >>
  simp[] >>
  irule selected_immutable_value_holds_mods >>
  goal_assum (drule_at (Pat `vv_place_ptr _ _ _ _ _ _`)) >>
  qexistsl [`env`,`mods`,`tv`,`new_root`,`ArrayTV tyv bd`] >> simp[]
QED

(* TEMPORARILY CHEATED - abstract-call admission, round 10: bypassed to count breaks
Proof
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?tgt src name ts. _` (qx_choosel_then [`tgt`,`src`,`name`,`ts`] strip_assume_tac) >>
  drule_all_then assume_tac immutable_iterator_decl_supported >>
  drule_all_then assume_tac iterator_root_not_constant >>
  irule for_array_expr_cut_frag_full >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`bindings`,`env`,`env'`,`exps`,`mods`,`tops`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`st0`,`sa`,`sb`,`sha`,`shb`,`s0`,`G0`,`tn0`,`vv`,
    `se`,`she`,`bd`,`tyv`,`marks`,`rv`,`em`,`G`,`tn`,`u`] >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `valid_horizon cx st0 (storage_trace_horizon em.storage_trace) em.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> for_array_expr_endpoint _ _ _ _ _ _ _ _ _ _ _ _`
    (drule_then (map_every assume_tac o CONJUNCTS o
       REWRITE_RULE [bodyFullForExprCutTheory.for_array_expr_endpoint_def])) >>
  `em with gas_obs := [] = em` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  qabbrev_tac `obs = gas_explicit marks s0.vs_gas_readings` >>
  `eval_expr cx e (es with gas_obs := obs) = (INL rv,em)` by
    (qpat_assum `em with gas_obs := [] = em` (fn eq =>
       qpat_assum `!tail. eval_expr cx e _ = _` (qspec_then `[]` mp_tac) >>
       simp[NoAsms,eq])) >>
  `expr_body_pre_mods mods cenv cx env e (es with gas_obs := obs)` by
    fs[exprSimHypsDefsTheory.expr_body_pre_mods_def] >>
  Q.SUBGOAL_THEN `(?av. rv = Value (ArrayV av)) \/
   (?path attrs tail rt root av pav.
      rv = PlaceR (ImmutablePlace src name path) /\
      runtime_place_typed cx em (ImmutablePlace src name path) (ArrayTV tyv bd) /\
      vyperTypeSystem$place_access tgt [] = (TopLevelNameTarget (src,name),attrs) /\
      path = MAP AttrSubscript attrs ++ tail /\
      lookup_immutable cx em src name = SOME (rt,root) /\
      evaluate_subscripts rt root (MAP AttrSubscript attrs) = INL (ArrayV pav) /\
      evaluate_subscripts rt root path = INL (ArrayV av))` (mk_asm "capture")
  >- (drule_at_then (Pat `eval_expr _ _ _ = _`) drule_all
        forNestedArrayCaptureTheory.nested_array_capture_cases_mods >>
      disch_then (qx_choose_then `elem`
        (CONJUNCTS_THEN2 assume_tac (qspec_then `ts` mp_tac))) >>
      simp[] >> disch_then (mp_tac o CONJUNCT2) >> fs[]) >>
  Q.SUBGOAL_THEN
    `(?av. rv = Value (ArrayV av)) \/ (?src name path. rv = PlaceR (ImmutablePlace src name path))`
    assume_tac
  >- (asm "capture" strip_assume_tac >> simp[] >> disj2_tac >> metis_tac[]) >>
  `post_value_type cenv e = ArrayT typ bd` by metis_tac[iterator_place_post_type] >>
  `!av. read_result cx rv em = (INL (ArrayV av),em) ==>
     for_nonslot_code_frame mods cenv cx env ctx func id e body'
       (case vv_location vv of NONE => LocMemory | SOME l => l) rv vv av em u` by
    (asm_x "capture"
       (DISJ_CASES_THEN2 (qx_choose_then `captured` assume_tac)
          (qx_choosel_then [`path`,`attrs`,`rest`,`rt`,`root`,`av0`,`pav`] strip_assume_tac))
     >- (rpt strip_tac >>
         rewrite_tac[bodyFullForArrayRoundTheory.for_nonslot_code_frame_def] >>
         qpat_assum `!v. rv = Value v /\ _ ==> _` (qspec_then `ArrayV captured` mp_tac) >>
         Cases_on `vv` >> simp[contextTheory.vv_location_def,
           compileEnvTheory.is_word_type_def,compileEnvTheory.is_bytestring_type_def]) >>
     suspend "frame") >>
  irule for_array_snapshot_continue_full >>
  suspend "snapshot"
QED
*)
Theorem compile_for_immutable_subplace_array_frag_full:
  !cx id typ e n body DF lo d PG tops bindings ctx shadow_ctx func
   shadow_func cenv env env' ret_ty lctx RetQ es.
    (!tenv s'' tyv t s'3' vs t' s'4' x t''.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' =
       (INL tyv,t) /\ eval_iterator cx (Array e) s'3' = (INL vs,t') /\
       check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" s'4' =
       (INL x,t'') ==>
       body_for_full_ok_mods mods exps cx tyv id body vs) /\
    (!tenv s'' tyv t.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' =
       (INL tyv,t) ==>
       body_iterator_full_ok_mods mods exps cx (Array e)) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\ supported_stmt (main_module mods) bindings (For id typ (Array e) n body) /\
    (!target. supported_stmt_expr_exists
       (expr_abi_decode_target_root target) (For id typ (Array e) n body) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    stmt_loop_calls_ok mods (For id typ (Array e) n body) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (For id typ (Array e) n body) = SOME env' /\
    ~supported_expr_exists (const_name_root_mods mods) e /\
    stmt_exprs_ok cenv (For id typ (Array e) n body) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (For id typ (Array e) n body) /\
    (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
                (vyperSubscriptOverlap$accesses_stmt (For id typ (Array e) n body)) /\
           IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
           IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
    call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n body)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    ~(?ty nid. e = TopLevelName ty nid) /\
    (?tgt src name ts. loop_iterator_place e = SOME tgt /\
       target_root tgt = TopLevelNameTarget (src,name) /\
       ALOOKUP mods src = SOME ts /\ is_immutable_decl name ts) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (For id typ (Array e) n body))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n body)))
      (eval_stmt cx (For id typ (Array e) n body)) es
Proof
  cheat
QED

(* TEMPORARILY CHEATED - abstract-call admission, round 10: bypassed to count breaks
Resume compile_for_immutable_subplace_array_frag_full[frame]:
  `expr_sim_inv_mods mods cenv cx env em` by
    (irule bodySimStmtFactsTheory.expr_body_pre_eval_result_mods >>
     qpat_assum `eval_expr cx e (es with gas_obs := obs) = _` (irule_at Any) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `evaluate_type (get_tenv cx) (ArrayT typ bd) = SOME (ArrayTV tyv bd)` by
    (drule_at_then (Pat `eval_expr _ _ _ = _`) drule_all
       bodyFullAssignAttrStorageSourceTheory.assign_attr_rhs_typed_mods >>
     simp[] >> strip_tac >>
     qpat_assum `evaluate_type (get_tenv cx) (ArrayT typ bd) = SOME _`
       (strip_assume_tac o MATCH_MP vyperTypeValuesTheory.evaluate_type_ArrayT_cases) >>
     fs[]) >>
  `ALOOKUP cx.sources cx.txn.target = SOME mods` by fs[bodyInvSplitTheory.contract_inv_def] >>
  drule_then strip_assume_tac bodyFullForFactsTheory.type_stmt_for_projection >>
  qpat_x_assum `rv = PlaceR _` SUBST_ALL_TAC >>
  gen_tac >> disch_tac >> drule_all_then MATCH_ACCEPT_TAC selected_array_code_frame
QED
*)

(* TEMPORARILY CHEATED - abstract-call admission, round 10: bypassed to count breaks
Resume compile_for_immutable_subplace_array_frag_full[snapshot]:
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qexists `obs` >> first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _ /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`bd`,`bindings`,`env`,`env'`,`exps`,`mods`,`ret_ty`,`se`,`sha`,
            `shadow_func`,`shb`,`she`,`tops`,`typ`,`vv`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- simp[] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
*)

(* TEMPORARILY CHEATED - abstract-call admission, round 10: bypassed to count breaks
Finalise compile_for_immutable_subplace_array_frag_full
*)
