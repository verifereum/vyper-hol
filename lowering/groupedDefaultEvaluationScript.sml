(* Compose the counted initializer runs in the order of source defaults. *)
Theory groupedDefaultEvaluation
Ancestors linkedDefaultEvaluation[qualified]
  gasOutcomeFullCompose gasExemptCert exprSimWordArgs
  vyperInterpreter vyperStorageFootprint vyperStorageTrace vyperState sum pair list

Theorem grouped_default_exprs_cons_outcome:
  gas_outcome_full F (DF,lo,explicit,ctx,fn,PG) tops cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn)
    (\H res ee G' tn' t. ?v. res = INL v /\ P H v ee G' tn' t)
    (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r) /\
  (!marks v mid G1 tn1 t.
     (!tail. bind (eval_expr cx e) (read_result cx)
       (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
       (INL v,mid with gas_obs := tail)) /\
     storage_trace_domain cx st0 mid.storage_trace /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==>
       P H v mid G1 tn1 t /\
       gas_origin_ptr_path F (DF H,lo,explicit,ctx,fn,PG)
         (s,G,tn) marks (OK t,G1,tn1)) ==>
     gas_outcome_full F (DF,lo,explicit,ctx,fn,PG) tops cx st0
       (eval_exprs cx xs) (mid,t,G1,tn1)
       (\H res ee G' tn' u. ?vs. res = INL vs /\ Q H (v::vs) ee G' tn' u)
       (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r)) ==>
  gas_outcome_full F (DF,lo,explicit,ctx,fn,PG) tops cx st0
    (eval_exprs cx (e::xs)) (es,s,G,tn)
    (\H res ee G' tn' t. ?vs. res = INL vs /\ Q H vs ee G' tn' t)
    (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r)
Proof
  rewrite_tac[gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  MATCH_ACCEPT_TAC linkedDefaultEvaluationTheory.grouped_default_exprs_cons_outcome_mods
QED
