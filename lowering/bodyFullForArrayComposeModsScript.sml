(* Linked outcomes for the iterator cut and for iteration over its results. *)
Theory bodyFullForArrayComposeMods
Ancestors
  gasOutcomeFullBindMods gasOutcomeInitialDomainMods gasOutcomeFullCompose
  gasOutcomeFullMods gasExemptCertMods gasContext gasSummary gasStorage
  stmtSimForRounds stmtSimDefs stmtSimProps haltExitProj
  vyperInterpreter vyperState vyperValueOperation vyperStorageTrace
  vyperStorageFootprint vyperTyping vyperValue vyperAST fragGasOriginPtr
  context list arithmetic bodyPtrDefs gasExplicitSites exprSimDefs

val _ = Parse.hide "body";

Theorem eval_for_rounds_full_mods:
  (!a. round a =
    (do v <- read_result cx a;
        push_scope_with_var nm tyv v;
        finally (try (do eval_stmts cx body; return F od)
                     handle_loop_exception) pop_scope od)) /\
  (!a rs es s G tn.
    ~s.vs_halted /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
         Inv H (a::rs) es G tn s) /\
    gas_admissible (eval_for cx tyv nm body (a::rs)) ok es ==>
    gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) mods cx st0
      (round a) (es,s,G,tn)
      (\H res ee G1 tn1 t.
        ee.gas_obs = [] /\ ~t.vs_halted /\
        ?b. res = INL b /\
          (b ==> Done H ee G1 tn1 t) /\
          (~b ==> Inv H rs ee G1 tn1 t))
      (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r)) /\
  (!es s G tn.
    ~s.vs_halted /\ storage_trace_domain cx st0 es.storage_trace /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
         Inv H [] es G tn s) /\
    gas_admissible (eval_for cx tyv nm body []) ok es ==>
    ?t G1 tn1. !H. valid_horizon cx st0 H es.storage_trace ==>
      gas_origin_ptr_path (DF H,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK t,G1,tn1) /\
      Done H (es with gas_obs := []) G1 tn1 t) ==>
  !rs es s G tn.
    ~s.vs_halted /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
         Inv H rs es G tn s) /\
    gas_admissible (eval_for cx tyv nm body rs) ok es ==>
    gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) mods cx st0
      (eval_for cx tyv nm body rs) (es,s,G,tn)
      (\H res ee G1 tn1 t. res = INL () /\ Done H ee G1 tn1 t)
      (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r)
Proof
  strip_tac >> Induct_on `rs` >> rpt gen_tac >> strip_tac >>
  irule gas_outcome_full_mods_initial_domain >>
  simp[evaluate_storage_trace_frame] >> strip_tac
  >- (qpat_x_assum `!es s G tn. _` (drule_all_then strip_assume_tac) >>
      irule gas_outcome_full_mods_pure >> (reverse conj_tac >- first_assum ACCEPT_TAC) >>
      qexistsl_tac [`G1`, `es`, `INL ()`, `t`, `tn1`] >>
      simp[Once evaluate_def, return_def]) >>
  qabbrev_tac `next = \b. if b then return () else eval_for cx tyv nm body rs` >>
  `eval_for cx tyv nm body (h::rs) = bind (round h) next` by
    (rewrite_tac[eval_for_cons_round] >> BINOP_TAC >- simp[] >> simp[Abbr `next`]) >>
  pop_assum (fn th => assume_tac th >> rewrite_tac[th]) >>
  irule gas_outcome_full_mods_bind_all >>
  BETA_TAC >>
  conj_tac >- simp[Abbr `next`,storage_trace_frame_cond,
    storage_trace_frame_return,evaluate_storage_trace_frame] >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >> irule gas_exempt_cert_mods_bind_bool >>
     goal_assum (drule_at (Pat `gas_marked_exec _ _ _ _ _ _ _ _`)) >> simp[]) >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >> irule gas_exempt_cert_mods_error_bool >> simp[]) >>
  conj_tac >-
    (simp[] >> irule storage_trace_frame_bind_all >>
     simp[evaluate_storage_trace_frame, storage_trace_frame_ignore_bind,
       storage_trace_frame_state_updates, storage_trace_frame_finally,
       storage_trace_frame_pop_scope, storage_trace_frame_try,
       storage_trace_frame_return, storage_trace_frame_loop_handler,
       storage_trace_frame_read_result]) >>
  qexists_tac `\H res ee G1 tn1 t.
    ee.gas_obs = [] /\ ~t.vs_halted /\
    ?b. res = INL b /\ (b ==> Done H ee G1 tn1 t) /\
        (~b ==> Inv H rs ee G1 tn1 t)` >> BETA_TAC >>
  reverse conj_tac >-
    (qpat_x_assum `!a rs es s G tn. _` (drule_all_then mp_tac) >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
    mid.storage_trace` by fs[storage_trace_domain_def] >>
  `mid.gas_obs = [] /\ ~t.vs_halted /\ ?b. res = INL b` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> _`
       (drule_then strip_assume_tac) >> simp[]) >>
  qpat_x_assum `res = INL b` SUBST_ALL_TAC >>
  disj1_tac >> qexists_tac `b` >> simp[] >>
  `gas_admissible (next b) ok mid` by
    (qpat_assum `eval_for _ _ _ _ _ = bind _ _` (fn eq =>
       qpat_assum `gas_admissible (eval_for _ _ _ _ _) _ _`
         (assume_tac o ONCE_REWRITE_RULE [eq])) >>
     drule_all gas_admissible_bind_tail >> simp[]) >>
  Cases_on `b`
  >- (simp[Abbr `next`] >> irule gas_outcome_full_mods_pure >>
      (reverse conj_tac >- first_assum ACCEPT_TAC) >>
      qexistsl_tac [`G1`, `mid`, `INL ()`, `t`, `tn1`] >>
      simp[return_def, gas_origin_ptr_path_rules] >>
      gen_tac >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
         (qspec_then `H` mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      `mid with gas_obs := [] = mid` by simp[evaluation_state_component_equality] >>
      simp[NoAsms] >> metis_tac[]) >>
  fs[Abbr `next`] >>
  qpat_assum `!es s G tn. _ ==> gas_outcome_full_mods _ _ _ _ _ _ _ _` irule >>
  simp[]
QED

(* Replay the loop only at the reached iterator endpoint. Both the iterator
   and its continuation can exempt failures in any linked module. *)
Theorem for_nonslot_array_prefix_continue_full_mods:
  evaluate_type (get_tenv cx) typ = SOME tyv /\ bound_length bd <= n /\
  gas_admissible (eval_stmt cx (For id typ (Array e) n loop_body)) (stmt_res_ok lctx) es /\
  gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    mods cx st0 (eval_iterator cx (Array e)) (es,s,G,tn) P
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !t. r = Halt t ==> allocas_below_fmp t)) /\
  (!H res em Gu tu u. P H res em Gu tu u ==>
    ?vs xs et av. res = INL vs /\ vs = MAP Value xs /\
      value_has_type (ArrayTV et bd) (ArrayV av) /\
      extract_elements (ArrayTV et bd) (ArrayV av) = SOME xs) /\
  (!marks vs em Gu tu u.
    (!tail. eval_iterator cx (Array e)
       (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
       (INL vs,em with gas_obs := tail)) /\
    storage_trace_domain cx st0 em.storage_trace /\
    (!H. valid_horizon cx st0 H em.storage_trace ==> P H (INL vs) em Gu tu u) /\
    (!H. valid_horizon cx st0 H em.storage_trace ==>
      gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (s,G,tn) marks (OK u,Gu,tu)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) /\
    gas_admissible (eval_for cx tyv id loop_body vs) (stmt_res_ok lctx) em ==>
    gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      mods cx st0 (eval_for cx tyv id loop_body vs) (em,u,Gu,tu) Q
      (\H res ee gt r.
        (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
        halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==>
          !t. (r = Halt t \/ ?ir. r = IntRet ir t) ==> allocas_below_fmp t))) ==>
  gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    mods cx st0 (eval_stmt cx (For id typ (Array e) n loop_body)) (es,s,G,tn) Q
    (\H res ee gt r.
      (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
      halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==>
        !t. (r = Halt t \/ ?ir. r = IntRet ir t) ==> allocas_below_fmp t))
Proof
  strip_tac >>
  `eval_stmt cx (For id typ (Array e) n loop_body) =
    bind (eval_iterator cx (Array e))
      (\vs. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long")
        (eval_for cx tyv id loop_body vs))` by
    simp[Once evaluate_def, lift_option_type_def, bind_return] >>
  pop_assum SUBST_ALL_TAC >>
  irule gas_outcome_full_mods_bind_all_path >> BETA_TAC >>
  conj_tac >-
    (gen_tac >> irule storage_trace_frame_ignore_bind >>
     simp[storage_trace_frame_checks, cj 4 evaluate_storage_trace_frame]) >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >> irule gas_exempt_cert_mods_bind_results >>
     goal_assum (drule_at (Pat `gas_marked_exec _ _ _ _ _ _ _ _`)) >> simp[]) >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >> irule gas_exempt_cert_mods_error_results >> simp[]) >>
  conj_tac >- simp[cj 3 evaluate_storage_trace_frame] >>
  qexists_tac `P` >> BETA_TAC >>
  reverse conj_tac >-
    (irule gas_outcome_full_mods_post_mono >>
     qpat_assum `gas_outcome_full_mods _ _ _ _ (eval_iterator _ _) _ _ _` (irule_at Any) >>
     simp[NoAsms] >> rpt gen_tac >> Cases_on `res` >> simp[expr_exit_INL] >>
     strip_tac >> conj_tac
     >- (simp[stmt_exit_ptr_def] >> metis_tac[stmtSimPropsTheory.expr_exit_INR_type]) >>
     conj_tac >- metis_tac[halt_exit_INR_type] >>
     rpt strip_tac >> gvs[] >> fs[expr_exit_def]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `storage_trace_domain cx st0 em.storage_trace` >>
  `valid_horizon cx st0 (storage_trace_horizon em.storage_trace) em.storage_trace` by
    fs[storage_trace_domain_def] >>
  `P (storage_trace_horizon em.storage_trace) res em G1 tn1 t` by
    (first_x_assum irule >> simp[]) >>
  qpat_assum `!H res em Gu tu u. P H res em Gu tu u ==> _` drule >>
  strip_tac >> qpat_x_assum `res = INL vs` SUBST_ALL_TAC >>
  disj1_tac >> qexists_tac `vs` >> conj_tac >- REFL_TAC >>
  `LENGTH vs <= n` by
    (Cases_on `bd` >> Cases_on `av` >>
     gvs[value_has_type_inv, extract_elements_def, array_elements_def,
         bound_length_def]) >>
  qpat_x_assum `vs = MAP Value xs` kall_tac >>
  `check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return ()` by
    simp[FUN_EQ_THM, compatible_bound_def, check_def, assert_def, return_def] >>
  `gas_admissible (eval_for cx tyv id loop_body vs) (stmt_res_ok lctx) em` by
    (drule_all gas_admissible_bind_tail >>
     simp[ignore_bind_def, bind_return]) >>
  simp[ignore_bind_def, bind_return] >>
  first_x_assum irule >> conj_tac >- (qexists_tac `marks` >> simp[]) >>
  simp[return_def]
QED
