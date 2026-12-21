Theory bodyFullForIteratorHeld
Ancestors
  compileUnit
  vyperSubscriptOverlap[qualified] vyperTypeContract[qualified,ignore_grammar]
  contractInvContextProps forStorageGuardAgreement forIterCondition
  bodyFullForArrayPreparedCut bodyFullForNonslotIteratorSource
  bodyFullForHeldArrayCapture bodyFullForHeldStorageTurn bodyFullForHeldCopyFrame
  forCapturedArraySnapshot bodyFullForFacts bodyFullForArrayRound
  forSelectedImmutableLinkedLayout forImmutableIteratorRoot
  forImmutableBodyProjection[qualified,ignore_grammar]
  vyperTypeConstantFold[qualified,ignore_grammar]
  bodyFullPostsMods[qualified] bodyFullPredsMods[qualified] bodyFullShadowBodyInv[qualified]
  bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  exprSimSubscriptArrayOrigin[qualified] bodySimModsProps[qualified]

Theorem held_array_value_not_code[local]:
  (contract_inv mods exps ctx c cx /\
   module_body_inv mods c.ce_module tops c cx) /\
  well_typed_iterator env typ (Array e) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  eval_expr cx e es = (INL (Value v),ee) ==>
  vv_location vv <> SOME LocCode
Proof
  strip_tac >>
  `!obj idx. copies_subscript_base c obj idx = subscript_reads_base cx obj idx` by
    (rpt gen_tac >> drule_all_then MATCH_ACCEPT_TAC bodySimModsPropsTheory.body_inv_copies_subscript_base_mods) >>
  drule_then assume_tac exprSimSubscriptArrayOriginTheory.write_free_code_expr_not_value >>
  fs[vyperTypeSystemTheory.well_typed_iterator_def] >>
  qpat_assum `!e ty sa s v t. _ ==> eval_expr _ _ _ <> _`
    (qspecl_then [`e`,`expr_type e`,`sa`,`es`,`v`,`ee`] mp_tac) >>
  simp[]
QED

Theorem compile_for_storage_subplace_array_frag_full:
  !cx id typ e n body DF lo d PG tops bindings ctx shadow_ctx func
   shadow_func cenv env env' ret_ty lctx RetQ es.
    (!tenv s'' tyv t s'3' lsrc vs t' s'4' x t''.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' =
       (INL tyv,t) /\ eval_iterator cx (Array e) s'3' = (INL (lsrc,vs),t') /\
       check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" s'4' =
       (INL x,t'') ==>
       body_for_full_ok_mods F mods exps cx tyv id body vs) /\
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
    frame_ret_ok_full_mods F mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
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
    stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (bodyPtrDefs$stmts_accesses cenv.ce_modules [For id typ (Array e) n body]) (stmt_env cenv lctx ret_ty (For id typ (Array e) n body))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n body)))
      (eval_stmt cx (For id typ (Array e) n body)) es
Proof
  ntac 5 gen_tac >> qx_gen_tac `loop_body` >> rpt gen_tac >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?tgt src name ts. loop_iterator_place _ = _ /\ _`
    (qx_choosel_then [`tgt`,`src`,`name`,`ts`] (map_every assume_tac o CONJUNCTS)) >>
  `IS_SOME (find_var_decl_by_name name ts)` by
    (qpat_x_assum `(?tr ty slot. _ /\ _) \/ _` strip_assume_tac >> simp[]) >>
  drule_all_then assume_tac nonslot_iterator_expr_pre_main_mods >>
  irule for_array_prepared_expr_cut_frag_full >>
  qexistsl [`env`,`env'`,`exps`,`mods`,`tops`] >>
  reverse conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`st0`,`sa`,`sb`,`sha`,`shb`,`s0`,`G0`,`tn0`,`vv`,
    `se`,`she`,`sty`,`bd`,`tyv`,`marks`,`rv`,`em`,`G`,`tn`,`u`] >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `obs = gas_explicit marks s0.vs_gas_readings` >>
  drule_all_then strip_assume_tac for_held_array_reached_eval >>
  drule_all_then strip_assume_tac for_held_array_source_type >>
  `!v. rv = Value v ==> vv_location vv <> SOME LocCode` by
    (gen_tac >> disch_tac >>
     qpat_x_assum `rv = Value v` SUBST_ALL_TAC >>
     drule_then (assume_tac o cj 3) type_stmt_for_projection >>
     drule_all_then MATCH_ACCEPT_TAC held_array_value_not_code) >>
  `bound_length bd <= n` by simp[] >>
  `!H. valid_horizon cx st0 H es.storage_trace ==> storage_well_formed_on cx es (FST H)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _ /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2))) >>
  mp_tac (Q.INST [`c` |-> `cenv`, `Gu` |-> `G`, `tu` |-> `tn`]
    (SPEC_ALL for_held_storage_turn_kept)) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `rv = PlaceR _` SUBST_ALL_TAC >>
     drule_then (fn guard =>
       qpat_assum `!vs. _ ==> body_for_full_ok_mods F _ _ _ _ _ _ _ /\ _`
         (mp_tac o REWRITE_RULE [guard]) >>
       simp[]) for_storage_guard_agrees) >>
  disch_then (DISJ_CASES_THEN2 (qx_choose_then `av` assume_tac)
    (qx_choosel_then [`tr`,`slot`] strip_assume_tac))
  >- suspend "snapshot" >>
  qpat_x_assum `rv = PlaceR _` SUBST_ALL_TAC >>
  drule_then (fn guard => rewrite_tac[guard]) for_storage_guard_agrees >>
  first_assum ACCEPT_TAC
QED

Resume compile_for_storage_subplace_array_frag_full[snapshot]:
  `post_value_type cenv e = ArrayT sty bd` by (drule iterator_place_post_type >> simp[]) >>
  `storage_dynarray_source rv = NONE` by fs[vyperInterpreterTheory.storage_dynarray_source_def] >>
  qpat_assum `storage_dynarray_source rv = NONE` (fn th =>
    qpat_assum `!vs. _ ==> body_for_full_ok_mods F _ _ _ _ _ _ _ /\ _`
      (assume_tac o SIMP_RULE (srw_ss()) [th]) >>
    simp[NoAsms,th]) >>
  `!av. read_result cx rv em = (INL (ArrayV av),em) ==>
     for_nonslot_code_frame mods cenv cx env ctx func id e loop_body
       (case vv_location vv of NONE => LocMemory | SOME l => l) rv vv av em u` by
    (rpt strip_tac >>
     qpat_assum `!v. rv = Value v ==> _` (drule_then assume_tac) >>
     drule_all_then MATCH_ACCEPT_TAC held_copied_array_code_frame) >>
  `!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> stmt_state_rel H _ _ _ _ _ _ /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  mp_tac (Q.INST [`c` |-> `cenv`,`Gu` |-> `G`,`tu` |-> `tn`]
    (SPEC_ALL for_array_snapshot_continue_full_kept)) >>
  (impl_tac >-
    ((rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC))
     >~ [`(?av. rv = Value (ArrayV av)) \/ _`] >-
       (disj1_tac >> qexists `av` >> first_assum ACCEPT_TAC))) >>
  disch_then ACCEPT_TAC
QED

Finalise compile_for_storage_subplace_array_frag_full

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
  evaluate_type (get_tenv cx) (ArrayT sty bd) = SOME (ArrayTV tyv bd) /\
  post_value_type c e = ArrayT sty bd ==>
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
  `?off. FLOOKUP c.ce_module_vars (src,name) = SOME (ImmutableLoc off)` by
    (Cases_on `vv` >> gvs[contextTheory.vv_location_def, loweringPostsTheory.vv_place_ptr_def]) >>
  `?ty. FLOOKUP env.bare_globals (src,name) = SOME ty` by
    (fs[exprSimHypsDefsTheory.expr_sim_inv_mods_def,
        exprSimHypsDefsTheory.bare_globals_layout_def] >> metis_tac[]) >>
  `immutable_place mods tgt` by
    (drule_all_then strip_assume_tac for_nonconstant_bare_global_immutable >>
     simp[vyperTypeContractTheory.immutable_place_def]) >>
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
  irule selected_immutable_value_holds_mods_kept >>
  goal_assum (drule_at (Pat `vv_place_ptr _ _ _ _ _ _`)) >>
  qexistsl [`env`,`mods`,`tv`,`new_root`,`ArrayTV tyv bd`] >> simp[]
QED

Theorem compile_for_immutable_subplace_array_frag_full:
  !cx id typ e n body DF lo d PG tops bindings ctx shadow_ctx func
   shadow_func cenv env env' ret_ty lctx RetQ es.
    (!tenv s'' tyv t s'3' lsrc vs t' s'4' x t''.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' =
       (INL tyv,t) /\ eval_iterator cx (Array e) s'3' = (INL (lsrc,vs),t') /\
       check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" s'4' =
       (INL x,t'') ==>
       body_for_full_ok_mods F mods exps cx tyv id body vs) /\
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
    frame_ret_ok_full_mods F mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    ~(?ty nid. e = TopLevelName ty nid) /\
    (?tgt src name ts. loop_iterator_place e = SOME tgt /\
       target_root tgt = TopLevelNameTarget (src,name) /\
       ALOOKUP mods src = SOME ts /\ is_immutable_decl name ts) ==>
    stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (bodyPtrDefs$stmts_accesses cenv.ce_modules [For id typ (Array e) n body]) (stmt_env cenv lctx ret_ty (For id typ (Array e) n body))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n body)))
      (eval_stmt cx (For id typ (Array e) n body)) es
Proof
  ntac 5 gen_tac >> qx_gen_tac `loop_body` >> rpt gen_tac >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?tgt src name ts. loop_iterator_place _ = _ /\ _`
    (qx_choosel_then [`tgt`,`src`,`name`,`ts`] (map_every assume_tac o CONJUNCTS)) >>
  drule_all_then assume_tac nonslot_iterator_expr_pre_main_mods >>
  irule for_array_prepared_expr_cut_frag_full >>
  qexistsl [`env`,`env'`,`exps`,`mods`,`tops`] >>
  reverse conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`st0`,`sa`,`sb`,`sha`,`shb`,`s0`,`G0`,`tn0`,`vv`,
    `se`,`she`,`sty`,`bd`,`tyv`,`marks`,`rv`,`em`,`G`,`tn`,`u`] >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `obs = gas_explicit marks s0.vs_gas_readings` >>
  drule_all_then strip_assume_tac for_held_array_reached_eval >>
  drule_all_then strip_assume_tac for_held_array_source_type >>
  `!v. rv = Value v ==> vv_location vv <> SOME LocCode` by
    (gen_tac >> disch_tac >>
     qpat_x_assum `rv = Value v` SUBST_ALL_TAC >>
     drule_then (assume_tac o cj 3) type_stmt_for_projection >>
     drule_all_then MATCH_ACCEPT_TAC held_array_value_not_code) >>
  `bound_length bd <= n` by simp[] >>
  `post_value_type cenv e = ArrayT sty bd` by (drule iterator_place_post_type >> simp[]) >>
  drule_at_then (Pat `eval_expr cx e _ = _`) drule_all (Q.INST [`typ` |-> `sty`, `tyv` |-> `stv`] for_held_immutable_capture) >>
  disch_then (mk_asm "capture") >>
  Q.SUBGOAL_THEN
    `(?av. rv = Value (ArrayV av)) \/ (?src name path. rv = PlaceR (ImmutablePlace src name path))`
    assume_tac
  >- (asm "capture" strip_assume_tac >> simp[] >> disj2_tac >> goal_assum ACCEPT_TAC) >>
  `!av. read_result cx rv em = (INL (ArrayV av),em) ==>
     for_nonslot_code_frame mods cenv cx env ctx func id e loop_body
       (case vv_location vv of NONE => LocMemory | SOME l => l) rv vv av em u` by
    (asm_x "capture"
       (DISJ_CASES_THEN2 (qx_choose_then `captured` assume_tac)
          (qx_choosel_then [`path`,`attrs`,`rest`,`rt`,`root`,`av0`,`pav`]
            (map_every assume_tac o CONJUNCTS)))
     >- (rpt strip_tac >>
         qpat_assum `!v. rv = Value v ==> _` (drule_then assume_tac) >>
         drule_all_then MATCH_ACCEPT_TAC held_copied_array_code_frame) >>
     `ALOOKUP cx.sources cx.txn.target = SOME mods` by fs[bodyInvSplitTheory.contract_inv_def] >>
     drule_then strip_assume_tac type_stmt_for_projection >>
     qpat_x_assum `rv = PlaceR _` SUBST_ALL_TAC >>
     gen_tac >> disch_tac >> drule_all_then MATCH_ACCEPT_TAC
       (Q.INST [`tyv` |-> `stv`] selected_array_code_frame)) >>
  `storage_dynarray_source rv = NONE` by
    (qpat_assum `(?av. rv = Value (ArrayV av)) \/ _` strip_assume_tac >>
     gvs[vyperInterpreterTheory.storage_dynarray_source_def]) >>
  qpat_assum `storage_dynarray_source rv = NONE` (fn th =>
    qpat_assum `!vs. _ ==> body_for_full_ok_mods F _ _ _ _ _ _ _ /\ _`
      (assume_tac o SIMP_RULE (srw_ss()) [th]) >>
    simp[NoAsms,th]) >>
  `!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> stmt_state_rel H _ _ _ _ _ _ /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  mp_tac (Q.INST [`c` |-> `cenv`,`Gu` |-> `G`,`tu` |-> `tn`]
    (SPEC_ALL for_array_snapshot_continue_full_kept)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

Finalise compile_for_immutable_subplace_array_frag_full
