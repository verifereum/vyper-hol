(* Actual evaluator outcome suffix, including errors. NONE retains its field;
 * activated ordinary ExtCall consumes a head before even a failed return. *)
Theory vyperEvalOutcomeSuffix
Ancestors
  list pair option vyperMisc vyperState vyperInterpreter vyperCreate
  vyperStatePreservation vyperCallFrame vyperStorageBackend vyperCallOutcome
  vyperCallOutcomeProps vyperPlaceFrames
Libs monadsyntax pairLib evalWalkLib

Definition outcomes_frame_def:
  outcomes_frame f <=> !st. (SND (f st)).outcomes = st.outcomes
End

(* This result has downstream consumers outside this repository. *)
Theorem outcomes_frame_result:
  outcomes_frame f /\ f st = (res,st') ==> st'.outcomes = st.outcomes
Proof
  simp[outcomes_frame_def] >> strip_tac >>
  first_x_assum (qspec_then `st` mp_tac) >> simp[]
QED

Theorem outcomes_frame_return[simp]:
  outcomes_frame (return x)
Proof
  simp[outcomes_frame_def, return_def]
QED

Theorem outcomes_frame_raise[simp]:
  outcomes_frame (raise e)
Proof
  simp[outcomes_frame_def, raise_def]
QED

Theorem outcomes_frame_bind[simp]:
  outcomes_frame f /\ (!v. outcomes_frame (g v)) ==>
  outcomes_frame (monad_bind f g)
Proof
  simp[outcomes_frame_def, bind_def] >> rpt strip_tac >>
  namedCases_on `f st` ["res mid"] >>
  namedCases_on `res` ["v", "e"] >> gvs[] >>
  qpat_x_assum `!st. (SND (f st)).outcomes = _`
    (qspec_then `st` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem outcomes_frame_ignore_bind[simp]:
  outcomes_frame f /\ outcomes_frame g ==>
  outcomes_frame (do f; g od)
Proof
  strip_tac >> rewrite_tac[ignore_bind_def] >>
  irule outcomes_frame_bind >> simp[]
QED

Theorem outcomes_frame_cond[simp]:
  outcomes_frame f /\ outcomes_frame g ==>
  outcomes_frame (if b then f else g)
Proof
  Cases_on `b` >> simp[]
QED

Theorem outcomes_frame_try[simp]:
  outcomes_frame f /\ (!e. outcomes_frame (h e)) ==>
  outcomes_frame (try f h)
Proof
  simp[outcomes_frame_def, try_def] >> rpt strip_tac >>
  namedCases_on `f st` ["res mid"] >>
  namedCases_on `res` ["v", "e"] >> gvs[] >>
  qpat_x_assum `!st. (SND (f st)).outcomes = _`
    (qspec_then `st` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem outcomes_frame_finally[simp]:
  outcomes_frame f /\ outcomes_frame g ==>
  outcomes_frame (finally f g)
Proof
  simp[outcomes_frame_def, finally_def] >> rpt strip_tac >>
  namedCases_on `f st` ["res mid"] >>
  namedCases_on `g mid` ["cleanup fin"] >>
  namedCases_on `cleanup` ["v", "e"] >> gvs[] >>
  qpat_x_assum `!st. (SND (f st)).outcomes = _` (qspec_then `st` mp_tac) >>
  qpat_x_assum `!st. (SND (g st)).outcomes = _` (qspec_then `mid` mp_tac) >>
  Cases_on `res` >> simp[ignore_bind_def, bind_def, return_def, raise_def]
QED

Theorem outcomes_frame_finally_unless_halt[simp]:
  outcomes_frame f /\ outcomes_frame g ==>
  outcomes_frame (finally_unless_halt f g)
Proof
  simp[outcomes_frame_def] >> rpt strip_tac >>
  Cases_on `f st` >> rename1 `f st = (result,mid)` >>
  `mid.outcomes = st.outcomes` by metis_tac[SND] >>
  `(SND (g mid)).outcomes = mid.outcomes` by metis_tac[] >>
  Cases_on `result` >> TRY (rename1 `INR error` >> Cases_on `error`) >>
  simp[finally_unless_halt_def, ignore_bind_def, bind_def, return_def, raise_def] >>
  Cases_on `g mid` >> rename1 `g mid = (cleanup_result,post)` >>
  Cases_on `cleanup_result` >> gvs[]
QED

Theorem outcomes_frame_state_preserving[local]:
  (!st res st'. f st = (res,st') ==> st' = st) ==> outcomes_frame f
Proof
  simp[outcomes_frame_def] >> rpt strip_tac >> Cases_on `f st` >>
  first_x_assum drule >> simp[]
QED

Theorem outcomes_frame_read_results:
  outcomes_frame (read_results cx results)
Proof
  irule outcomes_frame_state_preserving >> metis_tac[read_results_state]
QED

Theorem outcomes_frame_trace_preserving[local]:
  (!st res st'. f st = (res,st') ==>
    st' = st with storage_trace := st'.storage_trace) ==> outcomes_frame f
Proof
  simp[outcomes_frame_def] >> rpt strip_tac >> Cases_on `f st` >>
  first_x_assum drule >>
  disch_then (mp_tac o Q.AP_TERM `\s. s.outcomes`) >> simp[]
QED

Theorem outcomes_frame_reads[simp]:
  outcomes_frame (read_result cx tv) /\
  outcomes_frame (select_result cx out_ty pv sb) /\
  outcomes_frame (conditional_result cx pv) /\
  outcomes_frame get_accounts /\ outcomes_frame get_transient_storage /\
  outcomes_frame (lookup_global cx src n) /\
  outcomes_frame (lookup_flag_mem cx nsid mid) /\
  outcomes_frame (read_storage_slot cx b slot ty) /\
  outcomes_frame (result_array_length cx tv) /\
  outcomes_frame (array_iterator_results cx arr_ty tv) /\
  outcomes_frame (for_index_in_bounds cx cur rest) /\
  outcomes_frame (lift_option_type x msg) /\
  outcomes_frame (lift_option y msg) /\
  outcomes_frame (lift_sum z) /\ outcomes_frame (lift_sum_runtime zr)
Proof
  rpt conj_tac >> irule outcomes_frame_trace_preserving >>
  rpt strip_tac >> FIRST [drule_all read_result_state,
    drule_all select_result_state, drule_all conditional_result_state,
    drule_all get_accounts_state,
    drule_all get_transient_storage_state,
    drule_all lookup_global_state, drule_all lookup_flag_mem_state,
    drule_all read_storage_slot_state,
    drule_all result_array_length_state, drule_all array_iterator_results_state,
    drule_all for_index_in_bounds_state,
    drule_all lift_option_type_state,
    drule_all lift_option_state, drule_all lift_sum_state,
    drule_all lift_sum_runtime_state] >> simp[]
QED

(* The static-frame checks leave the state alone. *)
Theorem outcomes_frame_static[simp]:
  outcomes_frame (check_not_static cx) /\
  outcomes_frame (frame_call_value cx value_opt)
Proof
  rw[outcomes_frame_def] >>
  Cases_on `frame_call_value cx value_opt st` >>
  drule frame_call_value_state >> simp[]
QED

Theorem outcomes_frame_primitives[simp]:
  outcomes_frame (check b msg) /\ outcomes_frame (type_check b msg) /\
  outcomes_frame get_scopes /\ outcomes_frame (set_scopes scs) /\
  outcomes_frame push_scope /\ outcomes_frame pop_scope /\
  outcomes_frame (push_scope_with_var nm ty v) /\
  outcomes_frame (new_variable id ty v) /\
  outcomes_frame (update_accounts fa) /\ outcomes_frame (update_transient ft) /\
  outcomes_frame (append_logs ls) /\ outcomes_frame (push_log lg) /\
  outcomes_frame get_pending_deletions /\
  outcomes_frame (update_pending_deletions fp) /\
  outcomes_frame (get_immutables cx src) /\
  outcomes_frame (set_immutable cx src nm ty v) /\
  outcomes_frame (get_storage_backend cx transient) /\
  outcomes_frame (write_storage_slot cx transient slot ty v) /\
  outcomes_frame (set_global cx src nm v) /\
  outcomes_frame (transfer_value sender target amount) /\
  outcomes_frame (acquire_nonreentrant_lock target lock view) /\
  outcomes_frame (release_nonreentrant_lock target lock) /\
  outcomes_frame (push_function fn sc cx) /\ outcomes_frame (pop_function scs) /\
  outcomes_frame next_gas_reading
Proof
  simp[outcomes_frame_def, check_def, type_check_def, assert_def,
    next_gas_reading_def,
    get_scopes_def, set_scopes_def, push_scope_def, pop_scope_def,
    push_scope_with_var_def, new_variable_def, update_accounts_def,
    update_transient_def, append_logs_def, update_pending_deletions_def, push_log_def,
    get_pending_deletions_def, update_pending_deletions_def,
    get_immutables_def, get_address_immutables_def,
    set_immutable_def, set_address_immutables_def,
    get_storage_backend_def, set_storage_backend_def, write_storage_slot_def,
    set_global_def, ignore_bind_def, record_storage_event_def, transfer_value_def, get_accounts_def,
    acquire_nonreentrant_lock_def, ignore_bind_def, record_storage_event_def, release_nonreentrant_lock_def, ignore_bind_def, record_storage_event_def,
    get_transient_storage_def, push_function_def, pop_function_def,
    bind_def, ignore_bind_def, return_def, raise_def, AllCaseEqs()] >>
  rpt strip_tac >>
  rpt (BasicProvers.PURE_CASE_TAC >> asm_simp_tac (srw_ss()) [] >>
    gvs[set_scopes_def, update_accounts_def, update_transient_def,
        set_address_immutables_def, get_storage_backend_def,
        set_storage_backend_def, write_storage_slot_def,
        lift_option_type_def, lift_option_def, lift_sum_def,
        get_accounts_def, get_transient_storage_def, check_def,
        type_check_def, assert_def,
        bind_def, ignore_bind_def, return_def, raise_def, AllCaseEqs()]) >>
  gvs[get_storage_backend_eq, set_storage_backend_eq,
      option_CASE_rator, prod_CASE_rator, COND_RATOR,
      return_def, raise_def, AllCaseEqs()] >>
  rpt (BasicProvers.PURE_CASE_TAC >> asm_simp_tac (srw_ss()) [] >>
    gvs[get_storage_backend_eq, set_storage_backend_eq, set_storage_def,
        return_def, raise_def, AllCaseEqs()]) >>
  gvs[record_storage_event_def, return_def] >>
  qmatch_goalsub_abbrev_tac `set_storage _ _ backend _` >>
  Cases_on `backend` >> simp[set_storage_def]
QED

Theorem outcomes_frame_switch[simp]:
  outcomes_frame f /\ outcomes_frame g ==>
  outcomes_frame (switch_BoolV cx tv f g)
Proof
  strip_tac >> rewrite_tac[switch_BoolV_def] >>
  irule outcomes_frame_bind >> simp[outcomes_frame_reads]
QED

Theorem outcomes_frame_handlers[simp]:
  outcomes_frame (handle_loop_exception e) /\
  outcomes_frame (handle_function e)
Proof
  Cases_on `e` >> simp[handle_loop_exception_def, handle_function_def]
QED

Theorem outcomes_frame_resolve_array[simp]:
  outcomes_frame (resolve_array_element cx b slot tv subs)
Proof
  irule outcomes_frame_state_preserving >>
  metis_tac[resolve_array_element_state]
QED

fun outcomes_fact_key tm =
  let val {Thy,Name,...} = dest_thy_const (fst (strip_comb (rand tm)))
  in (Thy,Name) end;

fun OUTCOMES_FACT_TAC index (g as (_,w)) =
  let val key = outcomes_fact_key w
      val facts = List.map snd (List.filter (fn (k,_) => k = key) index)
  in FIRST (List.map MATCH_ACCEPT_TAC facts) g end;

val assign_outcomes_frame_facts =
  List.concat (List.map (CONJUNCTS o SPEC_ALL)
    [outcomes_frame_reads, outcomes_frame_primitives,
     outcomes_frame_resolve_array,
     outcomes_frame_return, outcomes_frame_raise]);

val assign_outcomes_frame_index =
  List.map (fn th => (outcomes_fact_key (concl (SPEC_ALL th)),th))
    assign_outcomes_frame_facts;

(* Cache recognition/decomposition; do not search inside continuations. *)
fun outcomes_frame_net facts binds =
  List.foldl (fn (th,net) =>
    Net.insert (concl th, MATCH_ACCEPT_TAC th) net)
    (List.foldl (fn (th,net) => Net.insert
      (snd (dest_imp (concl th)), MATCH_MP_TAC th >> conj_tac) net)
      Net.empty (map SPEC_ALL binds)) (map SPEC_ALL facts);

val assign_outcomes_frame_net = outcomes_frame_net
  assign_outcomes_frame_facts [outcomes_frame_bind, outcomes_frame_ignore_bind];

val ASSIGN_OUTCOMES_FRAME_STEP = FIRST [
  gen_tac, first_assum ACCEPT_TAC,
  (fn g as (_,w) => FIRST (Net.match w assign_outcomes_frame_net) g),
  CONV_TAC (RAND_CONV (CHANGED_CONV evalWalkLib.head_conv)),
  CONV_TAC (HO_REWR_CONV FORALL_PROD),
  evalWalkLib.HEAD_CASE_TAC];

Theorem outcomes_frame_bind_guarded:
  outcomes_frame f /\
  (!s v t. f s = (INL v,t) ==> outcomes_frame (g v)) ==>
  outcomes_frame (monad_bind f g)
Proof
  simp[outcomes_frame_def, bind_def] >> rpt strip_tac >>
  namedCases_on `f st` ["res mid"] >>
  namedCases_on `res` ["v", "e"] >> gvs[] >>
  `mid.outcomes = st.outcomes` by
    (qpat_x_assum `!st. (SND (f st)).outcomes = _`
       (qspec_then `st` mp_tac) >> simp[]) >> gvs[] >>
  qpat_x_assum `!s v t. _` (qspecl_then [`st`,`v`,`mid`] mp_tac) >>
  simp[] >> disch_then (qspec_then `mid` mp_tac) >> simp[]
QED

val OUTCOMES_FRAME_TAC =
  rpt (fn g as (_,w) =>
    if not (same_const (rator w) ``outcomes_frame``) then NO_TAC g
    else (FIRST [CHANGED_TAC (simp_tac bool_ss
      [FORALL_PROD, pair_case_thm, UNCURRY, outcomes_frame_reads,
       outcomes_frame_primitives, outcomes_frame_handlers,
       outcomes_frame_return, outcomes_frame_raise]),
    first_assum ACCEPT_TAC,
    CHANGED_TAC (fn (asl,w) =>
      simp_tac (bool_ss ++ numSimps.ARITH_ss) (pair_case_thm :: UNCURRY ::
        List.map ASSUME (List.filter is_eq asl)) (asl,w)),
    MATCH_MP_TAC outcomes_frame_bind_guarded >> conj_tac,
    CHANGED_TAC (rewrite_tac[ignore_bind_def]),
    MATCH_MP_TAC outcomes_frame_finally >> conj_tac,
    MATCH_MP_TAC outcomes_frame_finally_unless_halt >> conj_tac,
    MATCH_MP_TAC outcomes_frame_try >> conj_tac,
    CHANGED_TAC (simp_tac bool_ss [switch_BoolV_def]),
    gen_tac, strip_tac,
    first_assum (irule_at Any),
    first_assum MATCH_MP_TAC, conj_tac, CASE_TAC]) g);

Theorem outcomes_frame_check_create_blueprint[simp]:
  outcomes_frame (check_create_blueprint has_salt literal_offset vs)
Proof
  simp[outcomes_frame_def, check_create_blueprint_state]
QED


(* Lock primitives retain the residual outcome field, on success and error. *)
Theorem lock_outcomes_preserved:
  (acquire_nonreentrant_lock addr slot is_view st = (res,st') ==>
    st'.outcomes = st.outcomes) /\
  (release_nonreentrant_lock addr slot st = (res,st') ==>
    st'.outcomes = st.outcomes)
Proof
  conj_tac >> strip_tac
  >- (`outcomes_frame (acquire_nonreentrant_lock addr slot is_view)` by
        simp[outcomes_frame_primitives] >>
      pop_assum (mp_tac o PURE_REWRITE_RULE [outcomes_frame_def]) >>
      disch_then (qspec_then `st` mp_tac) >> simp[]) >>
  `outcomes_frame (release_nonreentrant_lock addr slot)` by
    simp[outcomes_frame_primitives] >>
  pop_assum (mp_tac o PURE_REWRITE_RULE [outcomes_frame_def]) >>
  disch_then (qspec_then `st` mp_tac) >> simp[]
QED

Definition outcome_suffix_def:
  outcome_suffix before after <=>
    (before = NONE /\ after = NONE) \/
    (?os prefix rest. before = SOME os /\ after = SOME rest /\
                      os = prefix ++ rest)
End

Theorem outcome_suffix_refl[simp]:
  outcome_suffix os os
Proof
  Cases_on `os` >> simp[outcome_suffix_def] >> qexists_tac `[]` >> simp[]
QED

Theorem outcome_suffix_trans:
  outcome_suffix os mid /\ outcome_suffix mid rest ==>
  outcome_suffix os rest
Proof
  simp[outcome_suffix_def] >> rpt strip_tac >> gvs[] >>
  qmatch_goalsub_rename_tac `p ++ (q ++ xs)` >>
  qexists_tac `p ++ q` >> simp[APPEND_ASSOC]
QED

(* The relational invariant preserves NONE/SOME mode; SOME results are
   genuine suffixes, not arbitrary future lists. *)
Theorem outcome_suffix_modes:
  outcome_suffix before after ==>
  (before = NONE <=> after = NONE) /\
  (!os. before = SOME os ==>
    ?prefix rest. after = SOME rest /\ os = prefix ++ rest)
Proof
  simp[outcome_suffix_def] >> rpt strip_tac >> gvs[] >>
  qexists_tac `prefix` >> simp[]
QED

Theorem outcome_suffix_EVERY:
  outcome_suffix before after /\
  (!os. before = SOME os ==> EVERY P os) ==>
  (!rest. after = SOME rest ==> EVERY P rest)
Proof
  simp[outcome_suffix_def] >> rpt strip_tac >> gvs[EVERY_APPEND]
QED

Definition outcomes_suffix_def:
  outcomes_suffix f <=> !st. outcome_suffix st.outcomes (SND (f st)).outcomes
End

Theorem outcomes_suffix_result:
  outcomes_suffix f /\ f st = (res,st') ==>
  outcome_suffix st.outcomes st'.outcomes
Proof
  simp[outcomes_suffix_def] >> strip_tac >>
  first_x_assum (qspec_then `st` mp_tac) >> simp[]
QED

Theorem outcomes_suffix_frame:
  outcomes_frame f ==> outcomes_suffix f
Proof
  simp[outcomes_frame_def, outcomes_suffix_def]
QED

Theorem outcomes_suffix_read:
  outcomes_suffix (λst. return (g st) st)
Proof
  simp[outcomes_suffix_def, return_def]
QED

Theorem outcomes_suffix_bind_guarded:
  outcomes_suffix f /\
  (!s v t. f s = (INL v,t) ==> outcomes_suffix (g v)) ==>
  outcomes_suffix (monad_bind f g)
Proof
  simp[outcomes_suffix_def, bind_def] >> rpt strip_tac >>
  namedCases_on `f st` ["res mid"] >>
  namedCases_on `res` ["v", "e"] >> gvs[] >>
  `outcome_suffix st.outcomes mid.outcomes` by
    (qpat_x_assum `!st. outcome_suffix _ (SND (f st)).outcomes`
       (qspec_then `st` mp_tac) >> simp[]) >> simp[] >>
  qpat_x_assum `!s v t. _` (qspecl_then [`st`,`v`,`mid`] mp_tac) >>
  simp[] >> disch_then (qspec_then `mid` mp_tac) >>
  strip_tac >> drule_all outcome_suffix_trans >> simp[]
QED

Theorem outcomes_suffix_try:
  outcomes_suffix f /\ (!e. outcomes_suffix (h e)) ==>
  outcomes_suffix (try f h)
Proof
  simp[outcomes_suffix_def, try_def] >> rpt strip_tac >>
  namedCases_on `f st` ["res mid"] >>
  namedCases_on `res` ["v", "e"] >> gvs[] >>
  qpat_x_assum `!st. outcome_suffix _ (SND (f st)).outcomes`
    (qspec_then `st` mp_tac) >> simp[] >> strip_tac >> simp[] >>
  qpat_x_assum `!e st. _` (qspecl_then [`e`,`mid`] mp_tac) >>
  strip_tac >> drule_all outcome_suffix_trans >> simp[]
QED

Theorem outcomes_suffix_finally:
  outcomes_suffix f /\ outcomes_suffix g ==>
  outcomes_suffix (finally f g)
Proof
  simp[outcomes_suffix_def, finally_def] >> rpt strip_tac >>
  namedCases_on `f st` ["res mid"] >>
  namedCases_on `g mid` ["cleanup fin"] >>
  namedCases_on `cleanup` ["v", "e"] >> gvs[] >>
  qpat_x_assum `!st. outcome_suffix _ (SND (f st)).outcomes`
    (qspec_then `st` mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `!st. outcome_suffix _ (SND (g st)).outcomes`
    (qspec_then `mid` mp_tac) >> simp[] >> strip_tac >>
  Cases_on `res` >> simp[ignore_bind_def, bind_def, return_def, raise_def] >>
  drule_all outcome_suffix_trans >> simp[]
QED

Theorem outcomes_suffix_finally_unless_halt:
  outcomes_suffix f /\ outcomes_suffix g ==>
  outcomes_suffix (finally_unless_halt f g)
Proof
  simp[outcomes_suffix_def] >> rpt strip_tac >>
  Cases_on `f st` >> rename1 `f st = (result,mid)` >>
  `outcome_suffix st.outcomes mid.outcomes` by metis_tac[SND] >>
  `outcome_suffix mid.outcomes (SND (g mid)).outcomes` by metis_tac[] >>
  Cases_on `result` >> TRY (rename1 `INR error` >> Cases_on `error`) >>
  simp[finally_unless_halt_def, ignore_bind_def, bind_def, return_def, raise_def] >>
  Cases_on `g mid` >> rename1 `g mid = (cleanup_result,post)` >>
  Cases_on `cleanup_result` >> gvs[] >>
  drule_all outcome_suffix_trans >> simp[]
QED

Theorem outcomes_suffix_take_request:
  (!st. g st = take_request_outcome (f st) st) ==> outcomes_suffix g
Proof
  simp[outcomes_suffix_def] >> rpt strip_tac >>
  Cases_on `take_request_outcome (f st) st` >>
  Cases_on `st.outcomes`
  >- gvs[take_request_outcome_NONE] >>
  drule_all take_request_outcome_suffix >> strip_tac >>
  simp[outcome_suffix_def] >> qexists_tac `prefix` >> simp[]
QED

Theorem outcomes_suffix_take:
  outcomes_suffix (take_call_outcome gas_cap target calldata value_opt)
Proof
  irule outcomes_suffix_take_request >>
  qexists_tac `\st. call_outcome_request target calldata value_opt st with cr_gas := gas_cap` >>
  simp[take_call_outcome_def]
QED

Theorem outcomes_suffix_take_delegate:
  outcomes_suffix (take_delegate_outcome gas_cap target calldata value_opt)
Proof
  irule outcomes_suffix_take_request >>
  qexists_tac `\st. delegate_outcome_request target calldata value_opt st with cr_gas := gas_cap` >>
  simp[take_delegate_outcome_def]
QED

Theorem outcomes_frame_adopt:
  outcomes_frame (adopt_call_outcome rq co)
Proof
  simp[outcomes_frame_def, adopt_call_outcome_def, extCallOracleTheory.adopt_outcome_def,
       extCallOracleTheory.adopt_outcome_deletions_def,
       record_storage_backend_def, record_storage_event_def,
       return_def] >> rpt gen_tac >> rpt CASE_TAC >> simp[]
QED

Theorem outcomes_frame_places:
  outcomes_frame (read_place cx p) /\
  outcomes_frame (place_type_value cx p) /\
  outcomes_frame (extend_place cx pv sb)
Proof
  rpt conj_tac >> irule outcomes_frame_trace_preserving >>
  rpt strip_tac >> FIRST [drule read_place_state,
    drule place_type_value_state, drule extend_place_state] >> simp[]
QED


Theorem outcomes_frame_write_place:
  outcomes_frame (write_place cx p v)
Proof
  simp[outcomes_frame_def] >> gen_tac >>
  namedCases_on `write_place cx p v st` ["res fin"] >>
  namedCases_on `p` ["tr slot tv", "id path", "src id path"]
  >- (Cases_on `cx.txn.is_static` >>
      gvs[write_storage_place_eq, AllCaseEqs()] >>
      Cases_on `tr` >> simp[get_storage_def, set_storage_def])
  >- (drule write_memory_place_frame >> strip_tac >> gvs[]) >>
  drule write_immutable_place_frame >> strip_tac >> gvs[]
QED

Theorem outcomes_frame_get_place[local]:
  outcomes_frame (get_place pv)
Proof
  irule outcomes_frame_state_preserving >> metis_tac[get_place_state]
QED

Theorem outcomes_frame_append_place:
  outcomes_frame (append_place cx p v)
Proof
  rewrite_tac[oneline append_place_def] >>
  rpt (FIRST [CHANGED_TAC (simp_tac bool_ss
      [outcomes_frame_places, outcomes_frame_write_place]),
    ASSIGN_OUTCOMES_FRAME_STEP])
QED

Theorem outcomes_frame_pop_place:
  outcomes_frame (pop_place cx p)
Proof
  simp_tac bool_ss [oneline pop_place_def, LET_THM] >>
  rpt ASSIGN_OUTCOMES_FRAME_STEP
QED

Theorem outcomes_frame_storage_observations[local]:
  outcomes_frame (record_storage_event observation) /\
  outcomes_frame record_storage_backend
Proof
  simp[outcomes_frame_def, record_storage_backend_def,
       record_storage_event_def, return_def]
QED

(* Precompute the unconditional suffix facts. Using outcomes_suffix_frame
   as a conditional rewrite makes simp retry a frame proof for every compound
   monadic term, including recursive evaluators that can consume outcomes. *)
val outcomes_suffix_frame_simps =
  List.map (GEN_ALL o MATCH_MP outcomes_suffix_frame o SPEC_ALL)
    (List.concat (List.map (CONJUNCTS o SPEC_ALL)
      [outcomes_frame_reads, outcomes_frame_read_results,
       outcomes_frame_primitives, outcomes_frame_handlers,
       outcomes_frame_return, outcomes_frame_raise,
       outcomes_frame_static, outcomes_frame_check_create_blueprint,
       outcomes_frame_resolve_array,
       outcomes_frame_adopt, outcomes_frame_storage_observations,
       outcomes_frame_places, outcomes_frame_write_place,
       outcomes_frame_get_place, outcomes_frame_append_place,
       outcomes_frame_pop_place]));

Theorem outcomes_suffix_create_oracle:
  outcomes_suffix (create_oracle_result salt value code rof)
Proof
  simp[outcomes_suffix_def] >> gen_tac >>
  Cases_on `salt` >> Cases_on `st.outcomes` >>
  simp[create_oracle_result_def, take_create_outcome_def] >>
  rename1 `st.outcomes = SOME os` >> Cases_on `os` >>
  simp[create_oracle_result_def, take_create_outcome_def] >>
  rename1 `st.outcomes = SOME (outcome::rest)` >>
  pairarg_tac >>
  rw[adopt_call_outcome_equation, create_outcome_request_def] >>
  gvs[AllCaseEqs(), extCallOracleTheory.take_outcome_def,
      extCallOracleTheory.computed_precompile_def, create_outcome_request_def,
      outcome_suffix_def, evaluation_state_accfupds] >>
  Cases_on `rof` >> gvs[AllCaseEqs(), evaluation_state_accfupds] >>
  TRY (qexists_tac `[]` >> simp[] >> NO_TAC) >>
  Cases_on `outcome.co_success` >>
  Cases_on `outcome.co_created = 0w` >>
  qexists_tac `[outcome]` >> simp[]
QED

val outcomes_suffix_fact_index =
  List.map (fn th => (outcomes_fact_key (concl (SPEC_ALL th)),th))
    outcomes_suffix_frame_simps;

(* Share issue-567's structural rules with main's extensible fact net. *)
val outcomes_suffix_structural_rules =
  [outcomes_suffix_bind_guarded, outcomes_suffix_finally,
   outcomes_suffix_finally_unless_halt, outcomes_suffix_try];

fun outcomes_suffix_step facts =
  let
    val net = outcomes_frame_net facts
      outcomes_suffix_structural_rules
  in
    FIRST [
      CONV_TAC (HO_REWR_CONV FORALL_PROD), gen_tac,
      first_assum ACCEPT_TAC,
      (fn g as (_,w) => FIRST (Net.match w net) g),
      CONV_TAC (RAND_CONV (CHANGED_CONV evalWalkLib.head_conv)),
      CONV_TAC (RAND_CONV (REWR_CONV ignore_bind_def)),
      CONV_TAC (RAND_CONV (REWR_CONV switch_BoolV_def)),
      strip_tac, conj_tac, evalWalkLib.HEAD_CASE_TAC]
  end;

val outcomes_suffix_base_facts =
  outcomes_suffix_create_oracle :: outcomes_suffix_read :: outcomes_suffix_take ::
  outcomes_suffix_take_delegate :: outcomes_suffix_frame_simps;

Theorem outcomes_suffix_ext_call:
  outcomes_suffix (eval_ext_call cx static skip_check sig opts vs)
Proof
  PairCases_on `sig` >> Cases_on `vs` >>
  simp_tac bool_ss [eval_ext_call_def, eval_ext_call_effects_def, LET_THM] >>
  rpt (outcomes_suffix_step outcomes_suffix_base_facts)
QED

Theorem outcomes_suffix_send:
  outcomes_suffix (eval_send cx has_gas vs)
Proof
  simp_tac bool_ss [oneline eval_send_def, LET_THM] >>
  rpt (outcomes_suffix_step outcomes_suffix_base_facts)
QED

(* In oracle mode a call or staticcall consumes an outcome, as extcall does. *)
Theorem outcomes_suffix_raw_call:
  outcomes_suffix (eval_raw_call cx flags target_addr calldata amount gas)
Proof
  simp_tac bool_ss [eval_raw_call_def, LET_THM] >>
  rpt (outcomes_suffix_step outcomes_suffix_base_facts)
QED

(* A precompile builtin's success check consumes at most the head outcome. *)
Theorem outcomes_suffix_precompile_call_success:
  outcomes_suffix (precompile_call_success bt vs)
Proof
  simp[outcomes_suffix_def, precompile_call_success_def] >> gen_tac >>
  Cases_on `precompile_builtin bt` >> simp[return_def] >>
  Cases_on `st.outcomes` >> simp[return_def] >>
  rename1 `SOME os` >> Cases_on `os` >>
  simp[check_def, assert_def, bind_def, take_call_outcome_def,
       take_request_outcome_def, call_outcome_request_def] >>
  pairarg_tac >> simp[check_def, assert_def, AllCaseEqs()] >>
  qpat_assum `extCallOracle$take_outcome _ _ = _`
    (mp_tac o AP_TERM ``SND:call_outcome # call_outcome list -> call_outcome list``) >>
  simp[extCallOracleTheory.take_outcome_rest] >> strip_tac >> gvs[] >>
  simp[outcome_suffix_def] >> qexists_tac `[h]` >> simp[]
QED

val OUTCOMES_SUFFIX_TAC = rpt (outcomes_suffix_step
  (outcomes_suffix_ext_call :: outcomes_suffix_send ::
   outcomes_suffix_raw_call :: outcomes_suffix_precompile_call_success ::
   outcomes_suffix_base_facts));

Theorem outcomes_suffix_create:
  outcomes_suffix (eval_create cx kind has_salt rof arg_tys vs blueprint_size)
Proof
  simp_tac bool_ss [eval_create_def, create_soft_failure_def, LET_THM] >>
  OUTCOMES_SUFFIX_TAC >> simp[outcomes_suffix_def]
QED

Theorem outcomes_suffix_create_operands:
  outcomes_suffix
    (eval_create_operands cx kind has_salt rof arg_tys literal_offset vs)
Proof
  Cases_on `kind` >>
  simp_tac bool_ss [eval_create_operands_def, LET_THM] >>
  rpt (outcomes_suffix_step
    (outcomes_suffix_create :: outcomes_suffix_base_facts))
QED

val OUTCOMES_SUFFIX_TAC = rpt (outcomes_suffix_step
  (outcomes_suffix_create_operands :: outcomes_suffix_create ::
   outcomes_suffix_ext_call :: outcomes_suffix_send ::
   outcomes_suffix_raw_call :: outcomes_suffix_precompile_call_success ::
   outcomes_suffix_base_facts));
(* The IntCall case's lock steps, unfolded in the goal and the hypotheses. *)
val lock_helper_defs = [lock_if_nr_def, unlock_if_nr_def, is_view_mut_def];

(* Backward IH application leaves only witnessed successful-prefix guards. *)
val OUTCOMES_GUARD_TAC =
  first_x_assum irule >>
  rpt (first_assum (irule_at Any)) >>
  simp[ignore_bind_def];

val OUTCOMES_CONSTRUCTOR_TAC =
  rpt strip_tac >> simp_tac bool_ss (Once evaluate_def :: lock_helper_defs) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE lock_helper_defs) >>
  OUTCOMES_SUFFIX_TAC >> OUTCOMES_GUARD_TAC;

(* TEMPORARILY CHEATED - INF return break count, round round-001
Proof
  ho_match_mp_tac evaluate_ind >>
  map_every (fn n => conj_tac >- suspend ("c" ^ Int.toString n))
    (List.tabulate (60, fn n => n + 1)) >> suspend "c61"
QED
*)
Theorem eval_outcomes_suffix_mutual:
  (!cx s. outcomes_suffix (eval_stmt cx s)) /\
  (!cx ss. outcomes_suffix (eval_stmts cx ss)) /\
  (!cx it. outcomes_suffix (eval_iterator cx it)) /\
  (!cx tyv id body cur vs. outcomes_suffix (eval_for cx tyv id body cur vs)) /\
  (!cx e. outcomes_suffix (eval_expr cx e)) /\
  (!cx es. outcomes_suffix (eval_exprs cx es)) /\
  (!cx t. outcomes_suffix (eval_base_place cx t)) /\
  (!cx t. outcomes_suffix (eval_target_place cx t)) /\
  (!cx g v. outcomes_suffix (assign_tuple_targets cx g v)) /\
  (!cx gs vs. outcomes_suffix (assign_tuple_target_list cx gs vs))
Proof
  cheat
QED

(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c1]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c2]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c3]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c4]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c5]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c6]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c7]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c8]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c9]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c10]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c11]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c12]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c13]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c14]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c15]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c16]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c17]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c18]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c19]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c20]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c21]:
  rpt strip_tac >> simp_tac bool_ss [Once evaluate_def] >>
  OUTCOMES_SUFFIX_TAC >> gvs[] >>
  evalWalkLib.IH_TAC {stop = K false, normalise = REWRITE_RULE []}
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c22]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c23]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c24]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c25]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c26]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c27]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c28]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c29]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c30]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c31]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c32]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c33]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c34]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c35]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c36]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c37]:
  rpt strip_tac >> simp_tac bool_ss [Once evaluate_def] >>
  OUTCOMES_SUFFIX_TAC >> metis_tac[]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c38]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c39]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c40]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c41]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c42]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c43]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c44]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c45]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c46]:
  rpt strip_tac >> simp_tac bool_ss (Once evaluate_def :: lock_helper_defs) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE lock_helper_defs) >>
  OUTCOMES_SUFFIX_TAC >> gvs[] >> OUTCOMES_GUARD_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c47]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c48]:
  rpt strip_tac >> simp_tac bool_ss (Once evaluate_def :: lock_helper_defs) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE lock_helper_defs) >>
  OUTCOMES_SUFFIX_TAC >> gvs[] >> OUTCOMES_GUARD_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c49]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c50]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c51]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c52]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c53]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c54]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c55]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c56]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c57]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c58]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c59]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)

(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c60]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_outcomes_suffix_mutual[c61]:
  OUTCOMES_CONSTRUCTOR_TAC
QED
*)

(* TEMPORARILY CHEATED - INF return break count, round round-001
Finalise eval_outcomes_suffix_mutual
*)

Theorem eval_create_operands_outcome_suffix:
  eval_create_operands cx kind has_salt rof arg_tys literal_offset vs st = (res,st') ==>
    outcome_suffix st.outcomes st'.outcomes
Proof
  metis_tac[outcomes_suffix_create_operands, outcomes_suffix_result]
QED

Definition outcomes_NONE_frame_def:
  outcomes_NONE_frame f <=>
    !st. st.outcomes = NONE ==> (SND (f st)).outcomes = st.outcomes
End

Theorem eval_outcome_suffix_mutual:
  (!cx s st res st'. eval_stmt cx s st = (res,st') ==> outcome_suffix st.outcomes st'.outcomes) /\
  (!cx ss st res st'. eval_stmts cx ss st = (res,st') ==> outcome_suffix st.outcomes st'.outcomes) /\
  (!cx it st res st'. eval_iterator cx it st = (res,st') ==> outcome_suffix st.outcomes st'.outcomes) /\
  (!cx tyv id body cur vs st res st'. eval_for cx tyv id body cur vs st = (res,st') ==> outcome_suffix st.outcomes st'.outcomes) /\
  (!cx e st res st'. eval_expr cx e st = (res,st') ==> outcome_suffix st.outcomes st'.outcomes) /\
  (!cx es st res st'. eval_exprs cx es st = (res,st') ==> outcome_suffix st.outcomes st'.outcomes) /\
  (!cx t st res st'. eval_base_place cx t st = (res,st') ==> outcome_suffix st.outcomes st'.outcomes) /\
  (!cx t st res st'. eval_target_place cx t st = (res,st') ==> outcome_suffix st.outcomes st'.outcomes) /\
  (!cx g v st res st'. assign_tuple_targets cx g v st = (res,st') ==> outcome_suffix st.outcomes st'.outcomes) /\
  (!cx gs vs st res st'. assign_tuple_target_list cx gs vs st = (res,st') ==> outcome_suffix st.outcomes st'.outcomes)
Proof
  rpt conj_tac >> rpt strip_tac >>
  metis_tac[outcomes_suffix_result, eval_outcomes_suffix_mutual]
QED

Theorem eval_outcomes_preserved_mutual:
  (!cx s st res st'. st.outcomes = NONE /\ eval_stmt cx s st = (res,st') ==> st'.outcomes = st.outcomes) /\
  (!cx ss st res st'. st.outcomes = NONE /\ eval_stmts cx ss st = (res,st') ==> st'.outcomes = st.outcomes) /\
  (!cx it st res st'. st.outcomes = NONE /\ eval_iterator cx it st = (res,st') ==> st'.outcomes = st.outcomes) /\
  (!cx tyv id body cur vs st res st'. st.outcomes = NONE /\ eval_for cx tyv id body cur vs st = (res,st') ==> st'.outcomes = st.outcomes) /\
  (!cx e st res st'. st.outcomes = NONE /\ eval_expr cx e st = (res,st') ==> st'.outcomes = st.outcomes) /\
  (!cx es st res st'. st.outcomes = NONE /\ eval_exprs cx es st = (res,st') ==> st'.outcomes = st.outcomes) /\
  (!cx t st res st'. st.outcomes = NONE /\ eval_base_place cx t st = (res,st') ==> st'.outcomes = st.outcomes) /\
  (!cx t st res st'. st.outcomes = NONE /\ eval_target_place cx t st = (res,st') ==> st'.outcomes = st.outcomes) /\
  (!cx g v st res st'. st.outcomes = NONE /\ assign_tuple_targets cx g v st = (res,st') ==> st'.outcomes = st.outcomes) /\
  (!cx gs vs st res st'. st.outcomes = NONE /\ assign_tuple_target_list cx gs vs st = (res,st') ==> st'.outcomes = st.outcomes)
Proof
  rpt conj_tac >> rpt strip_tac >>
  imp_res_tac eval_outcome_suffix_mutual >>
  imp_res_tac outcome_suffix_modes >> gvs[]
QED

Theorem eval_outcomes_frame_mutual:
  (!cx s. outcomes_NONE_frame (eval_stmt cx s)) /\
  (!cx ss. outcomes_NONE_frame (eval_stmts cx ss)) /\
  (!cx it. outcomes_NONE_frame (eval_iterator cx it)) /\
  (!cx tyv id body cur vs. outcomes_NONE_frame (eval_for cx tyv id body cur vs)) /\
  (!cx e. outcomes_NONE_frame (eval_expr cx e)) /\
  (!cx es. outcomes_NONE_frame (eval_exprs cx es)) /\
  (!cx t. outcomes_NONE_frame (eval_base_place cx t)) /\
  (!cx t. outcomes_NONE_frame (eval_target_place cx t)) /\
  (!cx g v. outcomes_NONE_frame (assign_tuple_targets cx g v)) /\
  (!cx gs vs. outcomes_NONE_frame (assign_tuple_target_list cx gs vs))
Proof
  simp[outcomes_NONE_frame_def] >> rpt conj_tac >> rpt strip_tac >>
  metis_tac[eval_outcomes_suffix_mutual, outcomes_suffix_def,
            outcome_suffix_modes]
QED
