Theory vyperCallOutcomeStorage
Ancestors
  list pair option sum vyperState vyperCallOutcome vyperCallOutcomeProps vyperCallOutcomeBranches
  vyperCallOutcomeFrame vyperEvalOutcomeSuffix vyperTypeStoragePreservation
  vyperStorageBackend vyperStorageReadSoundness vyperStorageLayoutSafety
  vyperAST vyperInterpreter vyperTypeCallOutcome vyperABI vyperTypeSystem extCallOracle
Libs monadsyntax

(* ===== Suffix transport, including guard failures ===== *)
Theorem oracle_storage_ok_suffix:
  oracle_storage_ok cx st /\ outcome_suffix st.outcomes st'.outcomes ==>
  oracle_storage_ok cx st'
Proof
  simp[oracle_storage_ok_payload] >> rpt strip_tac >>
  drule_all outcome_suffix_EVERY >> simp[]
QED

Theorem eval_oracle_storage_preserved_mutual:
  (!cx s st res st'. oracle_storage_ok cx st /\ eval_stmt cx s st = (res,st') ==> oracle_storage_ok cx st') /\
  (!cx ss st res st'. oracle_storage_ok cx st /\ eval_stmts cx ss st = (res,st') ==> oracle_storage_ok cx st') /\
  (!cx it st res st'. oracle_storage_ok cx st /\ eval_iterator cx it st = (res,st') ==> oracle_storage_ok cx st') /\
  (!cx tyv id body cur vs st res st'. oracle_storage_ok cx st /\ eval_for cx tyv id body cur vs st = (res,st') ==> oracle_storage_ok cx st') /\
  (!cx e st res st'. oracle_storage_ok cx st /\ eval_expr cx e st = (res,st') ==> oracle_storage_ok cx st') /\
  (!cx es st res st'. oracle_storage_ok cx st /\ eval_exprs cx es st = (res,st') ==> oracle_storage_ok cx st') /\
  (!cx bt st res st'. oracle_storage_ok cx st /\ eval_base_place cx bt st = (res,st') ==> oracle_storage_ok cx st') /\
  (!cx tgt st res st'. oracle_storage_ok cx st /\ eval_target_place cx tgt st = (res,st') ==> oracle_storage_ok cx st') /\
  (!cx g v st res st'. oracle_storage_ok cx st /\ assign_tuple_targets cx g v st = (res,st') ==> oracle_storage_ok cx st') /\
  (!cx gs vs st res st'. oracle_storage_ok cx st /\ assign_tuple_target_list cx gs vs st = (res,st') ==> oracle_storage_ok cx st')
Proof
  rpt conj_tac >> rpt strip_tac >> imp_res_tac eval_outcome_suffix_mutual >>
  drule_all oracle_storage_ok_suffix >> simp[]
QED

Theorem take_request_outcome_outcome_suffix:
  take_request_outcome rq st = (res,st') ==>
  outcome_suffix st.outcomes st'.outcomes
Proof
  rpt strip_tac >> Cases_on `st.outcomes`
  >- (gvs[take_request_outcome_NONE] >> simp[]) >>
  drule_all take_request_outcome_suffix >> strip_tac >>
  simp[outcome_suffix_def] >> qexists_tac `prefix` >> simp[]
QED

Theorem take_call_outcome_outcome_suffix:
  take_call_outcome gas_cap target calldata value_opt st = (res,st') ==>
  outcome_suffix st.outcomes st'.outcomes
Proof
  PURE_REWRITE_TAC [take_call_outcome_def] >>
  MATCH_ACCEPT_TAC take_request_outcome_outcome_suffix
QED

Theorem take_delegate_outcome_outcome_suffix:
  take_delegate_outcome gas_cap target calldata value_opt st = (res,st') ==>
  outcome_suffix st.outcomes st'.outcomes
Proof
  PURE_REWRITE_TAC [take_delegate_outcome_def] >>
  MATCH_ACCEPT_TAC take_request_outcome_outcome_suffix
QED

Theorem take_request_outcome_storage_suffix:
  contract_storage_well_formed cx st /\ oracle_storage_ok cx st /\
  take_request_outcome rq st = (res,st') ==>
  contract_storage_well_formed cx st' /\ oracle_storage_ok cx st' /\
  outcome_suffix st.outcomes st'.outcomes
Proof
  rpt strip_tac >> drule take_request_outcome_frame >>
  simp[evaluation_state_component_equality] >> strip_tac >>
  imp_res_tac take_request_outcome_outcome_suffix >>
  imp_res_tac oracle_storage_ok_suffix >> simp[] >>
  irule contract_storage_well_formed_backends_frame >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem take_call_outcome_storage_suffix:
  contract_storage_well_formed cx st /\ oracle_storage_ok cx st /\
  take_call_outcome gas_cap target calldata value_opt st = (res,st') ==>
  contract_storage_well_formed cx st' /\ oracle_storage_ok cx st' /\
  outcome_suffix st.outcomes st'.outcomes
Proof
  PURE_REWRITE_TAC [take_call_outcome_def] >>
  MATCH_ACCEPT_TAC take_request_outcome_storage_suffix
QED

Theorem take_delegate_outcome_storage_suffix:
  contract_storage_well_formed cx st /\ oracle_storage_ok cx st /\
  take_delegate_outcome gas_cap target calldata value_opt st = (res,st') ==>
  contract_storage_well_formed cx st' /\ oracle_storage_ok cx st' /\
  outcome_suffix st.outcomes st'.outcomes
Proof
  PURE_REWRITE_TAC [take_delegate_outcome_def] >>
  MATCH_ACCEPT_TAC take_request_outcome_storage_suffix
QED

(* Recorded success uses T6.2; computed success uses the request snapshots.
   Neither argument asserts that the runtime balance/code guard checks storage. *)
Theorem take_request_success_storage_payload:
  contract_storage_well_formed cx st /\ oracle_storage_ok cx st /\
  st.outcomes = SOME os /\
  rq.cr_accounts = st.accounts /\ rq.cr_tStorage = st.tStorage /\
  take_outcome rq os = (co,rest) /\
  co.co_success ==>
  contract_storage_well_formed cx
    (st with <|accounts := co.co_accounts; tStorage := co.co_tStorage|>)
Proof
  rpt strip_tac >>
  Cases_on `computed_precompile rq`
  >- (drule computed_precompile_state >> disch_then (qspec_then `os` mp_tac) >>
      simp[] >> strip_tac >>
      irule contract_storage_well_formed_backends_frame >>
      qexists_tac `st` >> gvs[]) >>
  Cases_on `os` >> gvs[take_outcome_def] >> fs[oracle_storage_ok_def]
QED

Theorem take_outcome_success_storage_payload:
  contract_storage_well_formed cx st /\ oracle_storage_ok cx st /\
  st.outcomes = SOME os /\
  take_outcome (call_outcome_request target calldata value_opt st) os = (co,rest) /\
  co.co_success ==>
  contract_storage_well_formed cx
    (st with <|accounts := co.co_accounts; tStorage := co.co_tStorage|>)
Proof
  rpt strip_tac >>
  drule_at (Pat `take_outcome _ _ = _`) take_request_success_storage_payload >>
  simp[call_outcome_request_def]
QED

(* Atomic take plus raw adoption, tied to the real request snapshot. *)
Theorem take_adopt_request_outcome_storage_suffix:
  contract_storage_well_formed cx st /\ oracle_storage_ok cx st /\
  take_request_outcome rq0 st = (INL (rq,co),st1) /\
  adopt_call_outcome rq co st1 = (INL (),st2) /\
  rq0.cr_accounts = st.accounts /\ rq0.cr_tStorage = st.tStorage /\
  (rq0.cr_kind = MessageCall \/ rq0.cr_kind = DelegateMessageCall) ==>
  contract_storage_well_formed cx st2 /\ oracle_storage_ok cx st2 /\
  outcome_suffix st.outcomes st2.outcomes
Proof
  rpt strip_tac >> drule_all take_request_outcome_storage_suffix >> strip_tac >>
  drule take_request_outcome_success >> strip_tac >>
  `co.co_success ==> contract_storage_well_formed cx
     (st with <|accounts := co.co_accounts; tStorage := co.co_tStorage|>)` by
    (strip_tac >> gvs[] >> drule_all take_request_success_storage_payload >> simp[]) >>
  Cases_on `rq.cr_static` >> Cases_on `co.co_success` >>
  gvs[adopt_call_outcome_equation] >>
  FIRST [
    irule contract_storage_well_formed_backends_frame >>
    qexists_tac `st with <|accounts := co.co_accounts; tStorage := co.co_tStorage|>` >>
    simp[] >> NO_TAC,
    irule oracle_storage_ok_suffix >> qexists_tac `st` >> simp[]]
QED

Theorem take_adopt_call_outcome_storage_suffix:
  contract_storage_well_formed cx st /\ oracle_storage_ok cx st /\
  take_call_outcome gas_cap target calldata value_opt st = (INL (rq,co),st1) /\
  adopt_call_outcome rq co st1 = (INL (),st2) ==>
  contract_storage_well_formed cx st2 /\ oracle_storage_ok cx st2 /\
  outcome_suffix st.outcomes st2.outcomes
Proof
  rw[take_call_outcome_def] >>
  drule_at (Pat `take_request_outcome _ _ = _`)
    take_adopt_request_outcome_storage_suffix >>
  disch_then (qspecl_then [`st2`, `cx`] mp_tac) >> simp[call_outcome_request_def]
QED

Theorem take_adopt_delegate_outcome_storage_suffix:
  contract_storage_well_formed cx st /\ oracle_storage_ok cx st /\
  take_delegate_outcome gas_cap target calldata value_opt st = (INL (rq,co),st1) /\
  adopt_call_outcome rq co st1 = (INL (),st2) ==>
  contract_storage_well_formed cx st2 /\ oracle_storage_ok cx st2 /\
  outcome_suffix st.outcomes st2.outcomes
Proof
  rw[take_delegate_outcome_def] >>
  drule_at (Pat `take_request_outcome _ _ = _`)
    take_adopt_request_outcome_storage_suffix >>
  disch_then (qspecl_then [`st2`, `cx`] mp_tac) >> simp[delegate_outcome_request_def, call_outcome_request_def]
QED

(* No-adoption needs no payload assumption: even arbitrary bad storage/code
   is ignored for static/failed outcomes. take still consumes atomically. *)
Theorem take_adopt_call_outcome_no_adoption_storage:
  contract_storage_well_formed cx st /\
  take_call_outcome gas_cap target calldata value_opt st = (INL (rq,co),st1) /\
  (rq.cr_static \/ ~co.co_success) /\
  adopt_call_outcome rq co st1 = (INL (),st2) ==>
  contract_storage_well_formed cx st2 /\ outcome_suffix st.outcomes st2.outcomes
Proof
  rpt gen_tac >> strip_tac >>
  drule take_call_outcome_outcome_suffix >> strip_tac >>
  drule take_call_outcome_success >> strip_tac >>
  `rq.cr_kind = MessageCall` by gvs[call_outcome_request_def] >>
  `adopt_call_outcome rq co st1 = (INL (),st1)` by
    (irule adopt_call_outcome_static_failed >> simp[]) >>
  gvs[] >> drule take_call_outcome_frame >> strip_tac >>
  irule contract_storage_well_formed_backends_frame >>
  qexists_tac `st` >> gvs[evaluation_state_component_equality]
QED

(* Creation adopts the payload even on failure (the creator nonce survives). *)
Theorem take_create_outcome_outcome_suffix:
  take_create_outcome kind value code st = (res,st') ==>
  outcome_suffix st.outcomes st'.outcomes
Proof
  rpt strip_tac >> Cases_on `st.outcomes`
  >- (gvs[take_create_outcome_NONE] >> simp[]) >>
  drule_all take_create_outcome_suffix >> strip_tac >>
  simp[outcome_suffix_def] >> qexists_tac `prefix` >> simp[]
QED

Theorem take_create_outcome_storage_suffix:
  contract_storage_well_formed cx st /\ oracle_storage_ok cx st /\
  take_create_outcome kind value code st = (res,st') ==>
  contract_storage_well_formed cx st' /\ oracle_storage_ok cx st' /\
  outcome_suffix st.outcomes st'.outcomes
Proof
  rpt strip_tac >> drule take_create_outcome_frame >>
  simp[evaluation_state_component_equality] >> strip_tac >>
  imp_res_tac take_create_outcome_outcome_suffix >>
  imp_res_tac oracle_storage_ok_suffix >> simp[] >>
  irule contract_storage_well_formed_backends_frame >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem take_create_outcome_storage_payload:
  contract_storage_well_formed cx st /\ oracle_storage_ok cx st /\
  take_create_outcome kind value code st = (INL (rq,co),st1) ==>
  contract_storage_well_formed cx
    (st with <|accounts := co.co_accounts; tStorage := co.co_tStorage|>)
Proof
  rpt strip_tac >> drule take_create_outcome_success >> strip_tac >>
  Cases_on `os` >>
  gvs[take_outcome_def, oracle_storage_ok_def] >>
  gvs[create_outcome_request_def, failed_outcome_def] >>
  irule contract_storage_well_formed_backends_frame >>
  qexists_tac `st` >> simp[]
QED

Theorem take_adopt_create_outcome_storage_suffix:
  kind <> MessageCall /\ kind <> DelegateMessageCall /\
  contract_storage_well_formed cx st /\ oracle_storage_ok cx st /\
  take_create_outcome kind value code st = (INL (rq,co),st1) /\
  adopt_call_outcome rq co st1 = (INL (),st2) ==>
  contract_storage_well_formed cx st2 /\ oracle_storage_ok cx st2 /\
  outcome_suffix st.outcomes st2.outcomes
Proof
  rpt strip_tac >> drule_all take_create_outcome_storage_suffix >> strip_tac >>
  drule_all take_create_outcome_storage_payload >> strip_tac >>
  drule take_create_outcome_success >> strip_tac >>
  gvs[adopt_create_outcome_equation] >>
  FIRST [
    irule contract_storage_well_formed_backends_frame >>
    qexists_tac `st with <|accounts := co.co_accounts; tStorage := co.co_tStorage|>` >>
    simp[] >> NO_TAC,
    irule oracle_storage_ok_suffix >> qexists_tac `st` >> simp[]]
QED
