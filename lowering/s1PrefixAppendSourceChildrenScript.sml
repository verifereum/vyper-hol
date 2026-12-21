(* Compose the request-bearing stages of source Append evaluation. *)
Theory s1PrefixAppendSourceChildren
Ancestors
  s1PrefixCompose s1PrefixProps vyperInterpreter vyperState vyperStorageTrace
  guardMutationTrace vyperEvalFrame[qualified] list sum
  vyperSubscriptOverlap

Theorem gas_prefix_full_trace_cong[local]:
  (!st. (SND (source st)).storage_trace = (SND (source' st)).storage_trace) ==>
  (gas_prefix_full P cx st0 source (es,s,G,tn) <=>
   gas_prefix_full P cx st0 source' (es,s,G,tn))
Proof
  strip_tac >>
  PairCases_on `P` >> PURE_REWRITE_TAC[s1PrefixDefsTheory.gas_prefix_full_def] >>
  AP_TERM_TAC >> ABS_TAC >> AP_TERM_TAC >>
  eq_tac >> rpt strip_tac >>
  qpat_assum `!tail res ee obs_pre rq outcome sfx H. _ ==> request_site _ _ _ _ _ _ _`
    (qspec_then `tail` irule) >>
  metis_tac[pairTheory.PAIR, pairTheory.SND]
QED

Triviality array_mutation_child_trace:
  (!p v st. (SND (mutate p v st)).storage_trace = st.storage_trace) ==>
  (SND (bind (eval_target_reference cx target) (\(pv,ancestors).
    bind (get_place pv) (\p. bind (eval_expr cx e) (\tv.
      bind (read_result cx tv) (\v.
        ignore_bind (if target_argument_rechecks cx target e then
          recheck_target_indices cx ancestors else return ()) (mutate p v))))) es)).storage_trace =
  (SND (bind (eval_target_place cx target)
    (\p. bind (eval_expr cx e) (read_result cx)) es)).storage_trace
Proof
  strip_tac >> simp[eval_target_place_eq, eval_base_place_def, bind_def] >>
  Cases_on `eval_target_reference cx target es` >>
  rename1 `eval_target_reference cx target es = (ref_res,ref_st)` >>
  Cases_on `ref_res` >> simp[bind_def, return_def] >>
  rename1 `eval_target_reference cx target es = (INL captured,ref_st)` >>
  PairCases_on `captured` >> simp[bind_def, return_def] >>
  Cases_on `get_place captured0 ref_st` >>
  rename1 `get_place captured0 ref_st = (place_res,place_st)` >>
  Cases_on `place_res` >> simp[bind_def] >>
  Cases_on `eval_expr cx e place_st` >>
  rename1 `eval_expr cx e place_st = (rhs_res,rhs_st)` >>
  Cases_on `rhs_res` >> simp[bind_def] >>
  rename1 `eval_expr cx e place_st = (INL raw,rhs_st)` >>
  Cases_on `read_result cx raw rhs_st` >>
  rename1 `read_result cx raw rhs_st = (read_res,read_st)` >>
  Cases_on `read_res` >> simp[bind_def] >>
  rename1 `read_result cx raw rhs_st = (INL v,read_st)` >>
  qabbrev_tac `recheck =
    if target_argument_rechecks cx target e then recheck_target_indices cx captured1
    else return ()` >>
  Cases_on `recheck read_st` >>
  rename1 `recheck read_st = (recheck_res,recheck_st)` >>
  `SND (recheck read_st) = read_st` by
    (simp[NoAsms, Abbr `recheck`] >> IF_CASES_TAC >>
     simp[return_def, vyperEvalFrameTheory.recheck_target_indices_state]) >>
  Cases_on `recheck_res` >> gvs[ignore_bind_def, bind_def] >>
  rename1 `get_place captured0 ref_st = (INL p,place_st)` >>
  Cases_on `append_place cx p v read_st` >>
  drule append_place_trace_unchanged >> simp[]
QED

Theorem append_source_children_trace[local]:
  (SND (eval_stmt cx (Append target e) es)).storage_trace =
  (SND (bind (eval_target_place cx target)
    (\p. bind (eval_expr cx e) (read_result cx)) es)).storage_trace
Proof
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [evaluate_def])) >>
  irule array_mutation_child_trace >>
  rpt gen_tac >> Cases_on `append_place cx p v st` >>
  drule append_place_trace_unchanged >> simp[]
QED

Theorem append_source_children_prefix:
  gas_outcome_full F (DF,lo,explicit,ctx,func,PG) tops cx st0
    (eval_target_place cx target) (es,s,G,tn)
    QT (\H res ee gt r. ?exc. res = INR exc /\ RT H (INR exc) ee gt r) /\
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0
    (eval_target_place cx target) (es,s,G,tn) /\
  (!marks p mid G1 tn1 t.
     (!tail. eval_target_place cx target
        (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
        (INL p,mid with gas_obs := tail)) /\
     storage_trace_domain cx st0 mid.storage_trace /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==> QT H (INL p) mid G1 tn1 t) ==>
     gas_outcome_full F (DF,lo,explicit,ctx,func,PG) tops cx st0
       (vyperState$bind (eval_expr cx e) (read_result cx)) (mid,t,G1,tn1)
       QV (\H res ee gt r. ?exc. res = INR exc /\ RV H (INR exc) ee gt r) /\
     gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0
       (vyperState$bind (eval_expr cx e) (read_result cx)) (mid,t,G1,tn1)) /\
  (!H v ee G2 tn2 u. QV H (INL v) ee G2 tn2 u ==> ~u.vs_halted) ==>
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0
    (eval_stmt cx (Append target e)) (es,s,G,tn)
Proof
  strip_tac >>
  `!st. (SND (eval_stmt cx (Append target e) st)).storage_trace =
        (SND (bind (eval_target_place cx target)
          (\p. bind (eval_expr cx e) (read_result cx)) st)).storage_trace` by
    simp[append_source_children_trace] >>
  drule_then (fn th => PURE_REWRITE_TAC [th]) gas_prefix_full_trace_cong >>
  qpat_assum `gas_outcome_full F _ _ _ _ _ _ _ _`
    (mp_then Any irule gas_prefix_full_bind) >> BETA_TAC >>
  simp[evaluate_storage_trace_frame, evaluate_requests_outcomes_frame,
       storage_trace_frame_bind_all, storage_trace_frame_read_result] >>
  reverse conj_tac >- (rpt strip_tac >> gvs[sumTheory.ISR]) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!marks p mid G1 tn1 t. _ ==> _ /\ _`
    (qspecl_then [`marks`,`v`,`mid`,`G1`,`tn1`,`t`] mp_tac) >>
  simp[]
QED

Theorem gas_prefix_full_extend_children:
  gas_prefix_full P cx st0 (eval_stmt cx (Extend target e)) (es,s,G,tn) <=>
  gas_prefix_full P cx st0
    (bind (eval_target_place cx target) (\p. eval_expr cx e)) (es,s,G,tn)
Proof
  irule gas_prefix_full_trace_cong >> gen_tac >>
  `(SND (eval_stmt cx (Extend target e) st)).storage_trace =
   (SND (bind (eval_target_place cx target)
      (\p. bind (eval_expr cx e) (read_result cx)) st)).storage_trace` by
    (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [evaluate_def])) >>
     irule array_mutation_child_trace >>
     qx_genl_tac [`p`,`v`,`before_finish`] >>
     Cases_on `extend_array_place cx p v before_finish` >>
     drule extend_array_place_trace_unchanged >> simp[]) >>
  simp[bind_def] >> Cases_on `eval_target_place cx target st` >>
  rename1 `eval_target_place cx target st = (res,mid)` >>
  Cases_on `res` >> simp[bind_def] >>
  Cases_on `eval_expr cx e mid` >> rename1 `eval_expr cx e mid = (res,after_rhs)` >>
  Cases_on `res` >> simp[bind_def] >>
  rename1 `eval_expr cx e mid = (INL raw,after_rhs)` >>
  Cases_on `read_result cx raw after_rhs` >> drule read_result_state >> simp[]
QED

Theorem eval_target_place_success_reference:
  eval_target_place cx target es = (INL p,mid) ==>
  ?pv ancestors st.
    eval_target_reference cx target es = (INL (pv,ancestors),st) /\
    get_place pv st = (INL p,mid)
Proof
  simp[eval_target_place_eq, eval_base_place_def] >>
  Cases_on `eval_target_reference cx target es` >>
  rename1 `eval_target_reference cx target es = (res,st)` >>
  Cases_on `res` >> simp[bind_def, return_def] >>
  rename1 `eval_target_reference cx target es = (INL captured,st)` >>
  Cases_on `captured` >> simp[bind_def, return_def]
QED
