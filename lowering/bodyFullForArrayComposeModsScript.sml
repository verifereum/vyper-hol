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

Theorem eval_for_rounds_full_mods_guarded:
  (!a rs. step_round a rs = eval_for_round cx tyv nm body cur a rs) /\
  (!a rs es s G tn.
    ~s.vs_halted /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
         Inv H (a::rs) es G tn s) /\
    gas_admissible (eval_for cx tyv nm body cur (a::rs)) ok es ==>
    gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0
      (step_round a rs) (es,s,G,tn)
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
    gas_admissible (eval_for cx tyv nm body cur []) ok es ==>
    ?t G1 tn1. !H. valid_horizon cx st0 H es.storage_trace ==>
      gas_origin_ptr_path retaint (DF H,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK t,G1,tn1) /\
      Done H (es with gas_obs := []) G1 tn1 t) ==>
  !rs es s G tn.
    ~s.vs_halted /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
         Inv H rs es G tn s) /\
    gas_admissible (eval_for cx tyv nm body cur rs) ok es ==>
    gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0
      (eval_for cx tyv nm body cur rs) (es,s,G,tn)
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
  qabbrev_tac `next = \b. if b then return () else eval_for cx tyv nm body cur rs` >>
  `eval_for cx tyv nm body cur (h::rs) = bind (step_round h rs) next` by
    (rewrite_tac[eval_for_cons_guarded_round] >> BINOP_TAC >- simp[] >> simp[Abbr `next`]) >>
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
  conj_tac >- simp[eval_for_round_storage_trace_frame] >>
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
    (qpat_assum `eval_for _ _ _ _ _ _ = bind _ _` (fn eq =>
       qpat_assum `gas_admissible (eval_for _ _ _ _ _ _) _ _`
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
  qpat_assum `!es s G tn. _ ==> gas_outcome_full_mods retaint _ _ _ _ _ _ _ _` irule >>
  simp[]
QED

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
    gas_admissible (eval_for cx tyv nm body NONE (a::rs)) ok es ==>
    gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0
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
    gas_admissible (eval_for cx tyv nm body NONE []) ok es ==>
    ?t G1 tn1. !H. valid_horizon cx st0 H es.storage_trace ==>
      gas_origin_ptr_path retaint (DF H,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK t,G1,tn1) /\
      Done H (es with gas_obs := []) G1 tn1 t) ==>
  !rs es s G tn.
    ~s.vs_halted /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
         Inv H rs es G tn s) /\
    gas_admissible (eval_for cx tyv nm body NONE rs) ok es ==>
    gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0
      (eval_for cx tyv nm body NONE rs) (es,s,G,tn)
      (\H res ee G1 tn1 t. res = INL () /\ Done H ee G1 tn1 t)
      (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r)
Proof
  mp_tac (Q.INST [`cur` |-> `NONE`, `step_round` |-> `λa rs. round a`]
    eval_for_rounds_full_mods_guarded) >> simp[]
QED
