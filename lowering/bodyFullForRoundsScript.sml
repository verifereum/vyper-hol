(* Joint loop induction over the remaining source iterator results. *)
Theory bodyFullForRounds
Ancestors bodyFullForArrayComposeMods[qualified]
  gasOutcomeFullCompose gasOutcomeFull fragGasOriginPtr stmtSimForRounds
  vyperInterpreter vyperState vyperStorageTrace vyperStorageFootprint
  gasContext gasSummary gasEvents gasExemptCert gasStorage list

val _ = Parse.hide "body";

Theorem eval_for_rounds_full:
  (!a. round a =
    (do v <- read_result cx a;
        push_scope_with_var nm tyv v;
        finally (try (do eval_stmts cx body; return F od)
                     handle_loop_exception) pop_scope od)) /\
  (!rs b. next rs b =
    if b then return () else eval_for cx tyv nm body rs) /\
  (!a rs es s G tn.
    ~s.vs_halted /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
         Inv H (a::rs) es G tn s) /\
    gas_admissible (eval_for cx tyv nm body (a::rs)) ok es ==>
    gas_outcome_full (DF,lo,explicit,ctx,func,PG) tops cx st0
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
      Done H (es with gas_obs := []) G1 tn1 t) /\
  (!a rs es s marks err ee leaf stop_state.
    gas_exempt_cert T tops (ctx,func)
      (ignore_bind (round a) (return ()))
      (es,s) marks (err,ee) (leaf,stop_state) ==>
    gas_exempt_cert T tops (ctx,func)
      (bind (round a) (\b. ignore_bind (next rs b) (return ())))
      (es,s) marks (err,ee) (leaf,stop_state)) /\
  (!a rs es s left b mid t right err ee leaf stop_state.
    gas_marked_exec T (ctx,func) (round a) (es,s)
      left (INL b) mid (OK t) /\
    gas_exempt_cert T tops (ctx,func)
      (ignore_bind (next rs b) (return ()))
      (mid with gas_obs := [],t) right (err,ee) (leaf,stop_state) ==>
    gas_exempt_cert T tops (ctx,func)
      (bind (round a) (\b. ignore_bind (next rs b) (return ())))
      (es,s) (left ++ right) (err,ee) (leaf,stop_state)) ==>
  !rs es s G tn.
    ~s.vs_halted /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
         Inv H rs es G tn s) /\
    gas_admissible (eval_for cx tyv nm body rs) ok es ==>
    gas_outcome_full (DF,lo,explicit,ctx,func,PG) tops cx st0
      (eval_for cx tyv nm body rs) (es,s,G,tn)
      (\H res ee G1 tn1 t. res = INL () /\ Done H ee G1 tn1 t)
      (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r)
Proof
  rewrite_tac[gas_outcome_full_singleton_def] >> strip_tac >>
  mp_tac (Q.INST [`mods` |-> `[(NONE,tops)]`]
    (SPEC_ALL bodyFullForArrayComposeModsTheory.eval_for_rounds_full_mods)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED
