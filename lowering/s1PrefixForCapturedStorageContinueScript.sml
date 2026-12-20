(* Request-prefix continuation of a captured storage-array For. *)
Theory s1PrefixForCapturedStorageContinue
Ancestors
  forCapturedStorageContinue forCapturedStorageStagesMods forIterCondition
  loweringPosts bodyFullForExprCut ptrDiscipline
  s1PrefixForCapturedStorageRound s1PrefixForRounds
  s1PrefixForStorage s1PrefixForHandlers s1PrefixPreds s1PrefixCompose
  s1PrefixFrame s1PrefixDefs stmtSimForRounds vyperInterpreter vyperState vyperStorageTrace
  bodyFullForFacts[qualified] bodyInvCodeProps[qualified] exprSimHypsDefs[qualified]

val _ = Parse.hide "body";

Theorem gas_prefix_full_captured_storage_round[local]:
  ~s.vs_halted /\
  (!gs. for_index_in_bounds cx cur (LENGTH rs) (es with gas_obs := gs) =
    (INL more,es with gas_obs := gs)) /\
  (more ==>
    gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0
      (do v <- read_result cx a; push_scope_with_var id tyv v;
          finally (try (do eval_stmts cx stmts; return F od) handle_loop_exception) pop_scope od)
      (es,s,G,tn)) ==>
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0
    (eval_for_round cx tyv id stmts cur a rs) (es,s,G,tn)
Proof
  Cases_on `more` >> simp[] >> strip_tac
  >- (qpat_assum `!gs. for_index_in_bounds _ _ _ _ = _` (fn guard =>
        simp[NoAsms,gas_prefix_full_def,eval_for_round_def,bind_def,ignore_bind_def,guard]) >>
      qpat_assum `gas_prefix_full _ _ _ _ _` mp_tac >>
      simp[NoAsms,gas_prefix_full_def,bind_def,ignore_bind_def]) >>
  irule gas_prefix_full_no_outcome >> simp[eval_for_round_storage_trace_frame] >>
  qpat_assum `!gs. for_index_in_bounds _ _ _ _ = _` (fn guard =>
    simp[NoAsms,eval_for_round_def,bind_def,guard,return_def,listTheory.DROP_LENGTH_NIL])
QED

Theorem for_captured_storage_continue_prefix:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n loop_body))
    sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  body_inv tops ctx c cx /\ shadow_body_inv tops ctx shadow_ctx /\
  supported_stmt tops bindings (For id typ (Array e) n loop_body) /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> occurs_abi_decode_target target tops) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  frame_ret_ok_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ c ret_ty /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  ghost_sites_placed ctx Gu u /\
  (!H. dead_lo_ok H (DF H) lo c cx) /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  ce_locals_declared c env /\ locals_alloc_ok c env /\ expr_body_pre c cx env e es /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_type e = ArrayT sty bd /\ bound_length bd <= n /\
  evaluate_type (get_tenv cx) sty = SOME stv /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL (PlaceR (StoragePlace tr slot (ArrayTV stv bd))),em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H (PlaceR (StoragePlace tr slot (ArrayTV stv bd))) em Gu tu u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     storage_well_formed_on cx es (FST H)) /\
  alloca_frame c es sa s0 c em u /\
  ((?w. vv_operand vv = Lit w) \/
   (?tgt nid. loop_iterator_place e = SOME tgt /\ target_root tgt = TopLevelNameTarget nid /\
             ~(?ty i. e = TopLevelName ty i))) /\
  (!vs cur. cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr slot (ArrayTV stv bd)),LENGTH vs)
     else NONE) /\
    (!tail. array_iterator_results cx (expr_type e)
                  (PlaceR (StoragePlace tr slot (ArrayTV stv bd))) (em with gas_obs := tail) =
                  (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) ==>
    body_for_full_ok cx tyv id loop_body vs /\ body_for_prefix_ok cx tyv id loop_body vs /\
    gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em) ==>
  gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cx st0
    (bind (array_iterator_results cx (expr_type e) (PlaceR (StoragePlace tr slot (ArrayTV stv bd))))
      (\items. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH items)) "For too long")
                         (eval_for cx tyv id loop_body
                           (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
                              SOME (PlaceR (StoragePlace tr slot (ArrayTV stv bd)),LENGTH items)
                            else NONE) items)))
    (em,u,Gu,tu)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`Extra` |->
    `\a rs ei s G tn. body_stmts_prefix_ok cx loop_body ==>
      gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cx st0
        (do v <- read_result cx a; push_scope_with_var id tyv v;
            finally (try (do eval_stmts cx loop_body; return F od) handle_loop_exception) pop_scope od)
        (ei,s,G,tn)`]
    for_captured_storage_continue_rounds_cut_singleton)) >>
  pure_rewrite_tac[boolTheory.FORALL_SIMP, boolTheory.IMP_CLAUSES, boolTheory.AND_CLAUSES] >>
  (impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[] >>
     suspend "round_prefix")) >>
  disch_then (qx_choosel_then [`vs`,`cur`,`z`,`G`,`tn`,`Inv`,`Done`]
    (map_every assume_tac o CONJUNCTS)) >>
  `gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cx st0
       (eval_for cx tyv id loop_body cur vs) (em,u,Gu,tu)` suffices_by
    (qpat_assum `!tail. array_iterator_results _ _ _ _ = _` (fn replay =>
       qpat_assum `check _ _ = return ()` (fn checked =>
       qpat_assum `cur = _` (fn mode =>
         simp[NoAsms,gas_prefix_full_def,bind_def,ignore_bind_def,replay,checked,return_def,mode])))) >>
  `body_for_prefix_ok cx tyv id loop_body vs` by
    (qpat_assum `!vs cur. _ ==> body_for_full_ok _ _ _ _ _ /\ _`
       (qspecl_then [`vs`,`cur`] mp_tac) >> simp[return_def]) >>
  Cases_on `vs` >-
    (simp[Once evaluate_def] >> irule gas_prefix_full_no_outcome >>
     simp[storage_trace_frame_return,return_def]) >>
  rename1 `body_for_prefix_ok cx tyv id loop_body (a::rs)` >>
  reverse (Cases_on `body_stmts_prefix_ok cx loop_body`) >-
    (irule gas_prefix_full_no_outcome >>
     simp[cj 4 evaluate_storage_trace_frame] >>
     drule for_captured_storage_round_guard >>
     disch_then (qspecl_then [`LENGTH rs`,`em`,`cx`] strip_assume_tac) >>
     Cases_on `more` >>
     qpat_assum `!gs. for_index_in_bounds _ _ _ _ = _` (fn guard =>
       simp[NoAsms,eval_for_cons_guarded_round,eval_for_round_def,bind_def,guard,return_def,
            listTheory.DROP_LENGTH_NIL]) >>
     rpt gen_tac >>
     Cases_on `read_result cx a (em with gas_obs := gobs)` >>
     rename1 `_ = (rr,er)` >>
     `er = em with gas_obs := gobs` by metis_tac[read_result_state] >>
     Cases_on `rr` >- (fs[body_for_prefix_ok_def] >> metis_tac[]) >>
     strip_tac >> gvs[bind_def,return_def]) >>
  irule gas_prefix_full_zero_prefix_guarded >>
  simp[NoAsms,cj 4 evaluate_storage_trace_frame] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`G`,`z`,`tn`] >>
  conj_tac >-
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H em.storage_trace ==> _ /\ Inv _ _ _ _ _ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  irule eval_for_rounds_prefix_guarded >>
  conj_tac >-
    (qexists_tac `\rs b. if b then return () else eval_for cx tyv id loop_body cur rs` >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Done`,`Inv`,
    `\H ex ee gt r. for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r`,
    `stmt_res_ok lctx`,
    `\a rs. eval_for_round cx tyv id loop_body cur a rs`,
    `cx_tops cx`] >>
  BETA_TAC >>
  conj_tac >- suspend "rounds" >>
  conj_tac >- simp[] >>
  conj_tac >-
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H em.storage_trace ==> _ /\ Inv _ _ _ _ _ _`
       (drule_then (ACCEPT_TAC o CONJUNCT2))) >>
  first_assum ACCEPT_TAC
QED

(* Match the round contract against the actual captured head. *)
Resume for_captured_storage_continue_prefix[round_prefix]:
  rpt gen_tac >> strip_tac >> disch_tac >>
  qpat_assum `expr_body_pre c cx env e es`
    (strip_assume_tac o REWRITE_RULE [exprSimHypsDefsTheory.expr_body_pre_split_def]) >>
  drule_all_then strip_assume_tac bodyFullForFactsTheory.singleton_for_allocation_guards >>
  `bc.ce_module_vars = c.ce_module_vars` by
    (qpat_assum `body_inv tops ctx c cx`
       (assume_tac o CONJUNCT2 o MATCH_MP bodyInvCodePropsTheory.body_inv_module_locations) >>
     qpat_assum `body_inv tops ctx bc cx`
       (mp_tac o CONJUNCT2 o MATCH_MP bodyInvCodePropsTheory.body_inv_module_locations) >>
     disch_then SUBST1_TAC >> first_assum (ACCEPT_TAC o SYM)) >>
  drule_all_then strip_assume_tac bodyFullForFactsTheory.for_body_allocation_guards >>
  `cx_tops cx = tops` by
    (drule_then strip_assume_tac bodyInvExecutionPropsTheory.body_inv_main_support >>
     simp[gasContextTheory.cx_tops_def]) >>
  `body_for_prefix_ok cx tyv id loop_body (a::rs)` by simp[body_for_prefix_ok_def] >>
  qpat_x_assum `cx_tops cx = tops` (SUBST_ALL_TAC o SYM) >>
  irule for_captured_storage_round_from_head_prefix >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[] >>
  TRY (qexists_tac `bindings` >> first_assum ACCEPT_TAC >> NO_TAC) >>
  qpat_assum `gas_outcome_full F _ _ _ _ _ _ _ _`
    (irule_at (Pat `gas_outcome_full F _ _ _ _ _ _ _ _`)) >>
  qpat_assum `stmts_env _ _ _ (MAP gas_shadow_stmt loop_body) shadow_sb0 = _`
    (irule_at (Pat `stmts_env _ _ _ (MAP gas_shadow_stmt _) _ = _`)) >>
  qpat_assum `type_stmts _ _ loop_body = _`
    (irule_at (Pat `type_stmts _ _ _ = _`)) >>
  qpat_assum `fn_has_code sb0 sb1 func` (irule_at (Pat `fn_has_code sb0 _ func`)) >>
  qpat_assum `gas_admissible (eval_for cx tyv id loop_body cur (a::rs)) _ ei`
    (irule_at (Pat `gas_admissible _ _ _`)) >>
  qpat_assum `gas_shadow_function func shadow_func` (irule_at (Pat `gas_shadow_function _ _`)) >>
  simp[]
QED

Resume for_captured_storage_continue_prefix[rounds]:
  map_every qx_gen_tac [`elem`,`rest`,`ei`,`t0`,`G0'`,`tn0'`] >> strip_tac >>
  reverse (Cases_on `storage_trace_domain cx st0 ei.storage_trace`) >-
    (conj_tac >-
       (irule gasOutcomeFullComposeTheory.gas_outcome_full_initial_domain >>
        simp[eval_for_round_storage_trace_frame]) >>
     irule s1PrefixInvalidTraceDomainTheory.gas_prefix_full_invalid_trace_domain >>
     simp[eval_for_round_storage_trace_frame]) >>
  drule for_captured_storage_round_guard >>
  disch_then (qspecl_then [`LENGTH rest`,`ei`,`cx`] strip_assume_tac) >>
  reverse conj_tac
  >- (irule gas_prefix_full_captured_storage_round >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexists_tac `more` >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      disch_then (SUBST_ALL_TAC o EQT_INTRO) >>
      qpat_assum `!a rs ei s G tn. _ ==> gas_outcome_full F _ _ _ _ _ _ _ _ /\ _`
        (qspecl_then [`elem`,`rest`,`ei`,`t0`,`G0'`,`tn0'`] mp_tac) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]) >>
  rewrite_tac[gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  irule for_captured_storage_guarded_round >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `more` >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (disch_then (SUBST_ALL_TAC o EQT_INTRO) >>
     qpat_assum `!a rs ei s G tn. _ ==> gas_outcome_full F _ _ _ _ _ _ _ _ /\ _`
       (qspecl_then [`elem`,`rest`,`ei`,`t0`,`G0'`,`tn0'`] mp_tac) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     simp[NoAsms,gasOutcomeFullTheory.gas_outcome_full_singleton_def,ignore_bind_def]) >>
  disch_then (SUBST_ALL_TAC o EQF_INTRO) >>
  qpat_assum `!gs. for_index_in_bounds _ _ _ _ = _`
    (qspec_then `ei.gas_obs` mp_tac) >>
  simp[NoAsms,evaluation_state_component_equality] >> disch_tac >>
  Q.SUBGOAL_THEN `elem::rest = [] \/ FST (for_index_in_bounds cx cur
    (PRE (LENGTH (elem::rest))) ei) = INL F` ASSUME_TAC
  >- (qpat_assum `for_index_in_bounds cx cur (LENGTH rest) ei = _`
       (fn th => simp[NoAsms,th])) >>
  qpat_assum `!rs ei s G tn. _ ==> ?t G1 tn1. _`
    (qspecl_then [`elem::rest`,`ei`,`t0`,`G0'`,`tn0'`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >> qexistsl [`t`,`G1`,`tn1`] >> gen_tac >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _ /\ Done H _ _ _ _`
    (drule_then strip_assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `~t.vs_halted` by
    (qpat_assum `!H ee GG tt t. Done H ee GG tt t ==> _` (drule_then mp_tac) >>
     simp[NoAsms,for_array_loop_post_def] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Finalise for_captured_storage_continue_prefix
