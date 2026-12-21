(* The linked Range route sequences the two forced evaluations before
   transferring control to the checked counter setup. *)
Theory bodyForRangeRouteMods
Ancestors
  bodyFullPredsMods bodySimDeclCases
  gasOutcomeFullBindMods gasExemptCertMods gasOutcomeFull gasOutcomeFullMods gasExemptCert
  gasShadow gasShadowCompileBase gasShadowCompileStmtHelpers bodyFullShared stmtSimForRange stmtLoweringMono
  exprLoweringProps fragExec compileEnv exprBopSimProps loweringPosts bodyFullPostsMods
  vyperStorageTrace vyperStorageFootprint vyperInterpreter vyperState
  list integer

val _ = Parse.hide "body";

Theorem range_endpoint_bind_mods[local]:
  gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn)
    (\H res ee G1 tn1 t. ?v. res = INL v /\ P H v ee G1 tn1 t)
    (\H res ee gt r. ?ex. res = INR ex /\ R H (INR ex) ee gt r) /\
  (!v. storage_trace_frame (next v)) /\
  (!marks v mid G1 tn1 t.
    (!tail. bind (eval_expr cx e) (read_result cx)
      (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
      (INL v, mid with gas_obs := tail)) /\
    storage_trace_domain cx st0 mid.storage_trace /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==> P H v mid G1 tn1 t) ==>
    gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0
      (next v) (mid,t,G1,tn1) Q R) ==>
  gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (bind (eval_expr cx e) (read_result cx)) next) (es,s,G,tn) Q R
Proof
  strip_tac >> irule gas_outcome_full_mods_bind_all >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      qexistsl_tac [`mid`,`t`,`v`] >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind (eval_expr _ _) _)`]
  >- (irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_read_result])
  >~ [`!v. storage_trace_frame (next v)`] >- first_assum ACCEPT_TAC >>
  qexists_tac `\H res ee G1 tn1 t. ?v. res = INL v /\ P H v ee G1 tn1 t` >>
  BETA_TAC >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace`
    by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (drule_then strip_assume_tac) >>
  gvs[] >> qpat_assum `!marks v mid G1 tn1 t. _` irule >> simp[] >>
  goal_assum (drule_at Any)
QED

Theorem eval_stmt_range_bind_mods:
  evaluate_type (get_tenv cx) typ = SOME tyv ==>
  eval_stmt cx (For id typ (Range e1 e2) bound body) =
  do v1 <- bind (eval_expr cx e1) (read_result cx);
     v2 <- bind (eval_expr cx e2) (read_result cx);
     rl <- lift_sum (get_range_limits v1 v2);
     check (compatible_bound (Dynamic bound) (SND rl)) "For too long";
     eval_for cx tyv id body NONE
       (GENLIST (\j. Value (IntV (FST rl + &j))) (SND rl))
  od
Proof
  strip_tac >> pure_once_rewrite_tac[Once evaluate_def] >>
  simp[LET_THM, lift_option_type_def] >>
  pure_once_rewrite_tac[Once evaluate_def] >>
  simp[LET_THM, bind_assoc, bind_return, LENGTH_GENLIST, pairTheory.UNCURRY]
QED

Theorem range_full_endpoints_mods:
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (eval_expr cx e1) (read_result cx)) (es,s,G,tn)
    (\H res ee G1 tn1 t1. ?v. res = INL v /\ P1 H v ee G1 tn1 t1)
    (\H res ee gt r. ?ex. res = INR ex /\ R H (INR ex) ee gt r) /\
  (!marks1 v1 mid1 G1 tn1 t1.
    (!tail. bind (eval_expr cx e1) (read_result cx)
      (es with gas_obs := gas_explicit marks1 s.vs_gas_readings ++ tail) =
      (INL v1, mid1 with gas_obs := tail)) /\
    storage_trace_domain cx st0 mid1.storage_trace /\
    (!H. valid_horizon cx st0 H mid1.storage_trace ==> P1 H v1 mid1 G1 tn1 t1) ==>
    gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0
      (bind (eval_expr cx e2) (read_result cx)) (mid1,t1,G1,tn1)
      (\H res ee G2 tn2 t2. ?v. res = INL v /\ P2 v1 mid1 G1 tn1 t1 H v ee G2 tn2 t2)
      (\H res ee gt r. ?ex. res = INR ex /\ R H (INR ex) ee gt r) /\
    (!marks2 v2 mid2 G2 tn2 t2.
      (!tail. bind (eval_expr cx e2) (read_result cx)
        (mid1 with gas_obs := gas_explicit marks2 t1.vs_gas_readings ++ tail) =
        (INL v2, mid2 with gas_obs := tail)) /\
      storage_trace_domain cx st0 mid2.storage_trace /\
      (!H. valid_horizon cx st0 H mid2.storage_trace ==>
           P2 v1 mid1 G1 tn1 t1 H v2 mid2 G2 tn2 t2) ==>
      gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0
        (do rl <- lift_sum (get_range_limits v1 v2);
            check (compatible_bound (Dynamic bound) (SND rl)) "For too long";
            eval_for cx tyv id body NONE
              (GENLIST (\j. Value (IntV (FST rl + &j))) (SND rl)) od)
        (mid2,t2,G2,tn2) Q R)) ==>
  gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_stmt cx (For id typ (Range e1 e2) bound body)) (es,s,G,tn) Q R
Proof
  strip_tac >> drule eval_stmt_range_bind_mods >>
  disch_then (pure_once_rewrite_tac o single) >>
  qmatch_goalsub_abbrev_tac `bind (bind (eval_expr cx e1) _) next1` >>
  irule range_endpoint_bind_mods >>
  qpat_assum `gas_outcome_full_mods retaint _ _ _ _ _ _ _ _` (irule_at Any) >>
  conj_tac
  >- (simp[Abbr `next1`] >> gen_tac >> irule storage_trace_frame_bind_all
      >> reverse conj_tac
      >- (irule storage_trace_frame_bind_all >>
          simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
      gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_lifts] >> gen_tac >> BETA_TAC >>
      irule storage_trace_frame_ignore_bind >>
      simp[storage_trace_frame_checks, evaluate_storage_trace_frame]) >>
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  qpat_assum `!marks1 v1 mid1 G1 tn1 t1. _` (drule_all_then strip_assume_tac) >>
  simp[Abbr `next1`] >>
  qmatch_goalsub_abbrev_tac `bind (bind (eval_expr cx e2) _) next2` >>
  irule range_endpoint_bind_mods >>
  qpat_assum `gas_outcome_full_mods retaint _ _ _ _ (bind (eval_expr cx e2) _) _ _ _`
    (irule_at Any) >>
  conj_tac
  >- (simp[Abbr `next2`] >> gen_tac >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_lifts] >> gen_tac >> BETA_TAC >>
      irule storage_trace_frame_ignore_bind >>
      simp[storage_trace_frame_checks, evaluate_storage_trace_frame]) >>
  simp[Abbr `next2`] >> rpt gen_tac >> strip_tac >>
  qpat_assum `!marks2 v2 mid2 G2 tn2 t2. _` (drule_all_then (ACCEPT_TAC o BETA_RULE))
QED
