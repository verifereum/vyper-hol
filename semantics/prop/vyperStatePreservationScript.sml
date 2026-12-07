Theory vyperStatePreservation
Ancestors
  vyperAST vyperValue vyperState vyperStorageBackend vyperInterpreter vyperImmutablesPreservation

(* ===== Lemmas about state preservation ===== *)

(* Basic monad operations preserve scopes *)
Theorem return_state:
  !x st res st'. return x st = (res, st') ==> st' = st
Proof
  rw[return_def]
QED

Theorem raise_state:
  !e st res st'. raise e st = (res, st') ==> st' = st
Proof
  rw[raise_def]
QED

Theorem check_state:
  !b s st res st'. check b s st = (res, st') ==> st' = st
Proof
  rw[check_def, type_check_def, assert_def]
QED

Theorem type_check_state:
  !b s st res st'. type_check b s st = (res, st') ==> st' = st
Proof
  rw[type_check_def, assert_def]
QED

Theorem lift_option_type_state:
  !x s st res st'. lift_option_type x s st = (res, st') ==> st' = st
Proof
  rw[lift_option_type_def] >> Cases_on `x` >> fs[return_def, raise_def]
QED

Theorem lift_option_state:
  !x s st res st'. lift_option x s st = (res, st') ==> st' = st
Proof
  rw[lift_option_def] >> Cases_on `x` >> fs[return_def, raise_def]
QED

Theorem lift_sum_state:
  !x st res st'. lift_sum x st = (res, st') ==> st' = st
Proof
  rw[lift_sum_def] >> Cases_on `x` >> fs[return_def, raise_def]
QED

Theorem if_lift_sum_state:
  (if b then lift_sum x else lift_sum y) st = (res,st') ==> st' = st
Proof
  Cases_on `b` >> simp[] >> metis_tac[lift_sum_state]
QED

(* msg.gas is evaluated by next_gas_reading, never by evaluate_builtin. *)
Theorem evaluate_builtin_MsgGas:
  evaluate_builtin cx acc ty (Env MsgGas) ts vs = INR (TypeError "builtin")
Proof
  Cases_on `vs` >> simp[vyperContextTheory.evaluate_builtin_def]
QED

(* msg.gas consumes a reading and changes nothing else. *)
Theorem next_gas_reading_state:
  !st res st'. next_gas_reading st = (res, st') ==>
    ?gobs. st' = st with gas_obs := gobs
Proof
  rw[next_gas_reading_def] >> Cases_on `st.gas_obs` >>
  gvs[return_def, raise_def, evaluation_state_component_equality]
QED
(* A precompile builtin records its request and consumes an outcome. *)
Theorem precompile_call_success_state:
  !bt vs st res st'. precompile_call_success bt vs st = (res, st') ==>
    ?os rqs trace. st' = st with
      <|outcomes := os; requests := rqs; storage_trace := trace|>
Proof
  rw[precompile_call_success_def, return_def, bind_def,
     vyperCallOutcomeTheory.take_call_outcome_def,
     vyperCallOutcomeTheory.take_request_outcome_def,
     vyperCallOutcomeTheory.call_outcome_request_def,
     extCallOracleTheory.take_outcome_def] >>
  BasicProvers.every_case_tac >>
  gvs[check_def, assert_def, evaluation_state_component_equality] >> metis_tac[]
QED

Theorem precompile_call_success_exception:
  !bt vs st exc st'. precompile_call_success bt vs st = (INR exc, st') ==>
    ?msg. exc = Error (RuntimeError msg)
Proof
  rw[precompile_call_success_def, return_def, bind_def,
     vyperCallOutcomeTheory.take_call_outcome_def,
     vyperCallOutcomeTheory.take_request_outcome_def,
     vyperCallOutcomeTheory.call_outcome_request_def,
     extCallOracleTheory.take_outcome_def] >>
  BasicProvers.every_case_tac >> gvs[check_def, assert_def]
QED

Theorem get_accounts_state:
  !st res st'. get_accounts st = (res, st') ==> st' = st
Proof
  rw[get_accounts_def, return_def]
QED

(* A builtin's operand evaluation (ordinary, or slice(x.code, start, len)
   with x evaluated after start and len) preserves any transitive relation
   that each operand evaluation preserves; the hypotheses match evaluate_ind. *)
Theorem builtin_operands_preserve:
  !R cx bt es st res st'.
    (!a b c. R a b /\ R b c ==> R a c) /\
    (code_slice_source bt es = NONE ==>
     !st res st'. eval_exprs cx es st = (res,st') ==> R st st') /\
    (!code_ty addr. code_slice_source bt es = SOME (code_ty,addr) ==>
     !st res st'. eval_exprs cx (TL es) st = (res,st') ==> R st st') /\
    (!code_ty addr s tail_vs t.
       code_slice_source bt es = SOME (code_ty,addr) /\
       eval_exprs cx (TL es) s = (INL tail_vs,t) ==>
       !st res st'. eval_exprs cx [addr] st = (res,st') ==> R st st') /\
    (case code_slice_source bt es of
       NONE => eval_exprs cx es
     | SOME (code_ty,addr) =>
       do
         tail_vs <- eval_exprs cx (TL es);
         addr_vs <- eval_exprs cx [addr];
         code_acc <- get_accounts;
         code_v <- lift_sum (evaluate_code_source cx code_acc
                               (is_self_addr addr) code_ty (expr_type addr)
                               addr_vs);
         return (code_v::tail_vs)
       od) st = (res,st') ==>
    R st st'
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `code_slice_source bt es` >> gvs[] >>
  rename1 `SOME p` >> PairCases_on `p` >>
  gvs[bind_def, return_def, AllCaseEqs()] >>
  imp_res_tac get_accounts_state >> imp_res_tac lift_sum_state >> gvs[] >>
  metis_tac[]
QED

(* The outcomes of a builtin's operand evaluation, step by step. *)
Theorem builtin_operands_cases:
  !cx bt es st res st'.
    (case code_slice_source bt es of
       NONE => eval_exprs cx es
     | SOME (code_ty,addr) =>
       do
         tail_vs <- eval_exprs cx (TL es);
         addr_vs <- eval_exprs cx [addr];
         code_acc <- get_accounts;
         code_v <- lift_sum (evaluate_code_source cx code_acc
                               (is_self_addr addr) code_ty (expr_type addr)
                               addr_vs);
         return (code_v::tail_vs)
       od) st = (res,st') ==>
    (code_slice_source bt es = NONE /\ eval_exprs cx es st = (res,st')) \/
    ?code_ty addr r1 s1.
      code_slice_source bt es = SOME (code_ty,addr) /\
      eval_exprs cx (TL es) st = (r1,s1) /\
      ((?e. r1 = INR e /\ res = INR e /\ st' = s1) \/
       ?tail_vs r2.
         r1 = INL tail_vs /\ eval_exprs cx [addr] s1 = (r2,st') /\
         ((?e. r2 = INR e /\ res = INR e) \/
          ?addr_vs r3.
            r2 = INL addr_vs /\
            lift_sum (evaluate_code_source cx st'.accounts (is_self_addr addr)
                        code_ty (expr_type addr) addr_vs) st' = (r3,st') /\
            ((?e. r3 = INR e /\ res = INR e) \/
             ?code_v. r3 = INL code_v /\ res = INL (code_v::tail_vs))))
Proof
  rpt gen_tac >>
  Cases_on `code_slice_source bt es` >> simp[] >>
  rename1 `SOME p` >> PairCases_on `p` >>
  simp[bind_def, get_accounts_def, return_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  imp_res_tac lift_sum_state >> gvs[] >>
  gvs[lift_sum_def, return_def, raise_def, AllCaseEqs()]
QED

Theorem get_address_immutables_state:
  !cx st res st'. get_address_immutables cx st = (res, st') ==> st' = st
Proof
  rw[get_address_immutables_def, lift_option_type_def] >>
  Cases_on `ALOOKUP st.immutables cx.txn.target` >> fs[return_def, raise_def]
QED

Theorem get_transient_storage_state:
  !st res st'. get_transient_storage st = (res, st') ==> st' = st
Proof
  rw[get_transient_storage_def, return_def]
QED

Theorem read_storage_slot_state:
  !cx is_trans slot tv st res st'. read_storage_slot cx is_trans slot tv st = (res, st') ==> st' = st
Proof
  Cases_on `is_trans` >>
  rw[read_storage_slot_def, bind_def, get_storage_backend_def,
     get_transient_storage_def, get_accounts_def, return_def, lift_option_def] >>
  qpat_x_assum `_ = _` mp_tac >> CASE_TAC >> gvs[raise_def, return_def]
QED

Theorem get_immutables_state:
  !cx src st res st'. get_immutables cx src st = (res, st') ==> st' = st
Proof
  rw[get_immutables_def, bind_def, return_def, get_address_immutables_def, lift_option_type_def, lift_option_def] >>
  Cases_on `ALOOKUP st.immutables cx.txn.target` >> fs[return_def, raise_def]
QED

Theorem lookup_global_state:
  !cx src n st res st'. lookup_global cx src n st = (res, st') ==> st' = st with storage_trace := st'.storage_trace
Proof
  rpt strip_tac >> gvs[lookup_global_def, bind_def, ignore_bind_def, record_storage_event_def, lift_option_type_def,
       get_immutables_def, get_address_immutables_def, return_def, raise_def] >>
  rpt (BasicProvers.FULL_CASE_TAC >>
       gvs[bind_def, ignore_bind_def, record_storage_event_def, get_immutables_def, get_address_immutables_def,
           lift_option_type_def, return_def, raise_def])
QED

Theorem lookup_flag_mem_state:
  !cx nsid mid st res st'. lookup_flag_mem cx nsid mid st = (res, st') ==> st' = st
Proof
  rpt gen_tac >> PairCases_on `nsid` >>
  simp[lookup_flag_mem_def, return_def, raise_def] >>
  rpt CASE_TAC >> simp[return_def, raise_def]
QED

Theorem switch_BoolV_state:
  ∀cx v f g st res st'.
    switch_BoolV cx v f g st = (res, st') ∧
    (∀st1 res1 st1'. f st1 = (res1, st1') ⇒ st1' = st1) ∧
    (∀st1 res1 st1'. g st1 = (res1, st1') ⇒ st1' = st1) ⇒
    st' = st
Proof
  rw[switch_BoolV_def, bind_def, AllCaseEqs()] >>
  imp_res_tac read_result_state >> gvs[raise_def] >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[raise_def])
QED

Theorem resolve_array_element_state:
  !cx b base tv subs st res st'.
    resolve_array_element cx b base tv subs st = (res, st') ==> st' = st
Proof
  ho_match_mp_tac resolve_array_element_ind >> rw[] >>
  qpat_x_assum `_ = (res, st')` mp_tac >>
  simp[Once resolve_array_element_def, bind_def, return_def, raise_def] >>
  rpt (CASE_TAC >> gvs[return_def, raise_def, bind_def, check_def, type_check_def, assert_def, AllCaseEqs()]) >>
  rpt strip_tac >> gvs[] >>
  gvs[assert_def, bind_def, ignore_bind_def, return_def, raise_def,
      AllCaseEqs()] >>
  imp_res_tac get_storage_backend_state >> gvs[] >>
  FIRST [first_x_assum (qspec_then `0` mp_tac) >> simp[] >>
         disch_then drule >> simp[],
         first_x_assum (qspec_then `1` mp_tac) >> simp[] >>
         disch_then drule >> simp[]]
QED

Theorem result_array_length_state:
  !cx res st result st'.
    result_array_length cx res st = (result,st') ==> st' = st
Proof
  rpt gen_tac >> strip_tac >>
  gvs[oneline result_array_length_def, bind_def, return_def, raise_def,
      AllCaseEqs(), eval_result_CASE_rator, place_CASE_rator,
      type_value_CASE_rator, bound_CASE_rator, value_CASE_rator,
      array_value_CASE_rator] >>
  imp_res_tac read_result_state >>
  imp_res_tac get_storage_backend_state >> gvs[] >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[return_def, raise_def])
QED

Theorem bind_state_observation[local]:
  (!s r s'. f s = (r,s') ==> s' = s) /\
  (!x s r s'. g x s = (r,s') ==> s' = s) ==>
  !s r s'. monad_bind f g s = (r,s') ==> s' = s
Proof
  rpt strip_tac >> Cases_on `f s` >> Cases_on `q` >>
  gvs[bind_def] >> metis_tac[]
QED

(* Original proof expanded the aggregate-selection predicate and timed out:
  Cases_on `res` >>
  simp[conditional_result_def, bind_def, return_def, raise_def] >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[bind_def, return_def, raise_def]) >>
  metis_tac[place_type_value_state, read_place_state]
   Keep observations opaque instead. *)
Theorem conditional_result_state:
  conditional_result cx res st = (result,st') ==> st' = st
Proof
  Cases_on `res` >> simp[conditional_result_def, return_def, raise_def] >>
  match_mp_tac bind_state_observation >>
  conj_tac >- metis_tac[place_type_value_state] >>
  rpt gen_tac >> BETA_TAC >> IF_CASES_TAC >- metis_tac[return_state] >>
  match_mp_tac bind_state_observation >>
  metis_tac[read_place_state, return_state]
QED

Theorem for_index_in_bounds_state:
  for_index_in_bounds cx cur rest st = (res,st') ==> st' = st
Proof
  Cases_on `cur` >> simp[for_index_in_bounds_def, return_def] >>
  PairCases_on `x` >> simp[for_index_in_bounds_def, bind_def] >>
  Cases_on `result_array_length cx x0 st` >> Cases_on `q` >>
  simp[return_def] >> drule result_array_length_state >> simp[]
QED

Theorem eval_for_stop_state:
  for_index_in_bounds cx cur (LENGTH vs) st = (test,mid) ∧
  test ≠ INL T ∧ eval_for cx tyv nm body cur (r::vs) st = (res,st') ==>
  st' = st
Proof
  strip_tac >> imp_res_tac for_index_in_bounds_state >> gvs[] >>
  Cases_on `test` >> gvs[Once evaluate_def, bind_def, return_def]
QED

Theorem handle_loop_exception_state:
  handle_loop_exception e s = (r, s') ==> s' = s
Proof
  rw[handle_loop_exception_def, return_def, raise_def]
QED

Theorem update_accounts_immutables:
  !f st res st'. update_accounts f st = (res, st') ==> st'.immutables = st.immutables
Proof
  rw[update_accounts_def, return_def] >> gvs[]
QED

Theorem update_transient_immutables:
  !f st res st'. update_transient f st = (res, st') ==> st'.immutables = st.immutables
Proof
  rw[update_transient_def, return_def] >> gvs[]
QED

Theorem transfer_value_immutables:
  !f t a st res st'.
    transfer_value f t a st = (res, st') ==> st'.immutables = st.immutables
Proof
  rw[transfer_value_def, bind_def, get_accounts_def, return_def,
     check_def, raise_def, update_accounts_def, ignore_bind_def,
     assert_def] >>
  gvs[AllCaseEqs(), return_def, raise_def]
QED

Theorem push_log_immutables:
  !l st res st'. push_log l st = (res, st') ==> st'.immutables = st.immutables
Proof
  rw[push_log_def, return_def] >> gvs[]
QED

Theorem append_logs_immutables:
  ∀logs st res st'.
    append_logs logs st = (res, st') ⇒ st'.immutables = st.immutables
Proof
  rw[append_logs_def, return_def] >> gvs[]
QED

Theorem append_logs_accounts:
  ∀logs st res st'. append_logs logs st = (res, st') ⇒ st'.accounts = st.accounts
Proof
  rw[append_logs_def, return_def] >> gvs[]
QED

Theorem append_logs_tStorage:
  ∀logs st res st'. append_logs logs st = (res, st') ⇒ st'.tStorage = st.tStorage
Proof
  rw[append_logs_def, return_def] >> gvs[]
QED

Theorem acquire_nonreentrant_lock_immutables:
  !addr slot is_view st res st'.
    acquire_nonreentrant_lock addr slot is_view st = (res, st') ==>
    st'.immutables = st.immutables
Proof
  rw[acquire_nonreentrant_lock_def, bind_def, ignore_bind_def, record_storage_event_def,
     get_transient_storage_def, update_transient_def,
     return_def, raise_def, LET_THM]
  \\ rpt (BasicProvers.TOP_CASE_TAC \\ gvs[]) \\ simp[]
QED

Theorem release_nonreentrant_lock_immutables:
  !addr slot st res st'.
    release_nonreentrant_lock addr slot st = (res, st') ==>
    st'.immutables = st.immutables
Proof
  rw[release_nonreentrant_lock_def, bind_def, ignore_bind_def, record_storage_event_def,
     get_transient_storage_def, update_transient_def,
     return_def, raise_def, LET_THM]
  \\ rpt (BasicProvers.TOP_CASE_TAC \\ gvs[]) \\ simp[]
QED

Theorem lift_sum_runtime_state:
  !x st res st'. lift_sum_runtime x st = (res, st') ==> st' = st
Proof
  rw[lift_sum_runtime_def] >> Cases_on `x` >> fs[return_def, raise_def]
QED

Theorem new_variable_immutables:
  !id tv v st res st'.
    new_variable id tv v st = (res, st') ==>
    st'.immutables = st.immutables
Proof
  rw[new_variable_def, bind_def, get_scopes_def, return_def,
     type_check_def, assert_def, set_scopes_def, raise_def,
     ignore_bind_def, AllCaseEqs()] >>
  Cases_on `st.scopes` >> gvs[raise_def, return_def, set_scopes_def]
QED

(* === Monadic chain preservation lemmas === *)
(* These allow proving that a property P is preserved through a monadic chain
   by composing preservation of each operation in the chain. *)

Theorem bind_preserves:
  !f g st res st' (P : evaluation_state -> bool).
    monad_bind f g st = (res, st') /\
    (!st res st'. f st = (res, st') ==> P st ==> P st') /\
    (!v st res st'. g v st = (res, st') ==> P st ==> P st') /\
    P st ==>
    P st'
Proof
  rpt gen_tac >> strip_tac
  >> Cases_on `f st`
  >> Cases_on `q`
  >> gvs[bind_def]
  >- (
    first_x_assum (qspecl_then [`st`, `INL x`, `r`] mp_tac) >> rw[]
    >> first_x_assum (qspecl_then [`x`, `r`, `res`, `st'`] mp_tac) >> rw[])
  >> first_x_assum (qspecl_then [`st`, `INR y`, `r`] mp_tac) >> rw[]
QED

Theorem ignore_bind_preserves:
  !ff gg st res st' (P : evaluation_state -> bool).
    (do ff; gg od) st = (res, st') /\
    (!st res st'. ff st = (res, st') ==> P st ==> P st') /\
    (!st res st'. gg st = (res, st') ==> P st ==> P st') /\
    P st ==>
    P st'
Proof
  rpt gen_tac >> strip_tac
  >> gvs[ignore_bind_apply, CaseEq"prod", CaseEq"sum"]
  >- (res_tac >> res_tac)
  >> res_tac
QED

Theorem bind_split:
  !f g st res st'.
    monad_bind f g st = (res, st') ==>
    (?x st_mid. f st = (INL x, st_mid) /\ g x st_mid = (res, st')) \/
    (?e. f st = (INR e, st') /\ res = INR e)
Proof
  rw[bind_def] >> Cases_on `f st` >> Cases_on `q` >> gvs[]
QED

Theorem case_bind_split:
  !f g st res st'.
    (case f st of (INL x, s) => g x s | (INR e, s) => (INR e, s)) =
    (res, st') ==>
    (?x st_mid. f st = (INL x, st_mid) /\ g x st_mid = (res, st')) \/
    (?e. f st = (INR e, st') /\ res = INR e)
Proof
  rpt gen_tac >> Cases_on `f st` >> Cases_on `q` >> simp[]
QED

Theorem ignore_bind_split:
  !f g st res st'.
    (do f; g od) st = (res, st') ==>
    (?x st_mid. f st = (INL x, st_mid) /\ g st_mid = (res, st')) \/
    (?e. f st = (INR e, st') /\ res = INR e)
Proof
  rw[ignore_bind_apply, CaseEq"prod", CaseEq"sum"]
  >- (disj1_tac >> metis_tac[])
  >> disj2_tac >> metis_tac[]
QED

Theorem return_preserves:
  !x st res st' (P : evaluation_state -> bool).
    return x st = (res, st') ==> P st ==> P st'
Proof
  rw[return_def] >> gvs[]
QED

Theorem raise_preserves:
  !e st res st' (P : evaluation_state -> bool).
    raise e st = (res, st') ==> P st ==> P st'
Proof
  rw[raise_def] >> gvs[]
QED

Theorem check_preserves:
  !b s st res st' (P : evaluation_state -> bool).
    check b s st = (res, st') ==> P st ==> P st'
Proof
  rw[check_def, type_check_def, assert_def] >> gvs[]
QED

Theorem lift_option_type_preserves:
  !x s st res st' (P : evaluation_state -> bool).
    lift_option_type x s st = (res, st') ==> P st ==> P st'
Proof
  rw[lift_option_type_def] >> Cases_on `x` >> gvs[return_def, raise_def]
QED

Theorem lift_sum_preserves:
  !x st res st' (P : evaluation_state -> bool).
    lift_sum x st = (res, st') ==> P st ==> P st'
Proof
  rw[lift_sum_def] >> Cases_on `x` >> gvs[return_def, raise_def]
QED

(* Empty lexical frames do not change a captured read, including failures. *)
Theorem read_result_empty_scope:
  read_result cx pv (st with scopes := FEMPTY::st.scopes) =
    (FST (read_result cx pv st), st with scopes := FEMPTY::st.scopes)
Proof
  Cases_on `pv`
  >- simp[read_result_def, return_def]
  >- (Cases_on `p`
      >- (Cases_on `b` >>
          simp[read_result_def, read_place_def, read_storage_slot_def,
               get_storage_backend_def, get_transient_storage_def,
               get_accounts_def, bind_def, lift_option_def, return_def, raise_def] >>
          rpt (BasicProvers.FULL_CASE_TAC >> gvs[return_def, raise_def]))
      >- (simp[read_result_def, read_place_def, get_scopes_def,
               lookup_scopes_def, finite_mapTheory.FLOOKUP_EMPTY, bind_def,
               lift_option_type_def, lift_sum_def, return_def, raise_def] >>
          rpt (BasicProvers.FULL_CASE_TAC >> gvs[return_def, raise_def])) >>
      simp[read_result_def, read_place_def, get_immutables_def,
           get_address_immutables_def, bind_def, lift_option_type_def,
           lift_sum_def, return_def, raise_def] >>
      rpt (BasicProvers.FULL_CASE_TAC >> gvs[bind_def, return_def, raise_def])) >>
  simp[read_result_def, raise_def]
QED
