Theory vyperStorageTraceRoots
Ancestors
  list pair words finite_map
  vyperAST vyperContext vyperMisc vyperValue vyperState vyperInterpreter
  vyperCreate vyperCallOutcome vyperStorageBackend vyperPlaceFrames vyperTypeEvalProofs
  vyperStorageLayoutSafety vyperStoragePlaceProvenance vyperStatePreservation vyperEvalFrame
Libs
  evalWalkLib monadsyntax

Definition declared_root_event_def:
  declared_root_event = \cx event.
    case event of
    | StorageRoot tr off tv =>
        ?mid name keys.
          declared_storage_region cx mid name keys = SOME (tr,n2w off,tv) /\
          (keys = [] ==> lookup_var_slot_from_layout cx tr mid name = SOME off) /\
          (keys <> [] ==> off < dimword(:256))
    | _ => T
End

Definition mapping_result_def[local]:
  mapping_result = \cx result.
    case result of
    | HashMapRef tr slot kt vt => storage_mapping_region cx tr slot (HashMapT kt vt)
    | _ => T
End

Definition trace_roots_preserved_def[local]:
  trace_roots_preserved = \P Q action.
    !st res st'. action st = (res,st') /\ EVERY P st.storage_trace ==>
      EVERY P st'.storage_trace /\ (!v. res = INL v ==> Q v)
End

Theorem find_storage_decl_name[local]:
  !code name decl id. find_var_decl_by_name name code = SOME (decl,id) ==>
    id = name
Proof
  Induct >> simp[find_var_decl_by_name_def] >>
  Cases >> simp[find_var_decl_by_name_def] >>
  rw[] >> gvs[]
QED

Theorem ordinary_root_event[local]:
  !cx mid name code tr typ id off tv.
    get_module_code cx mid = SOME code /\
    find_var_decl_by_name name code = SOME (StorageVarDecl tr typ,id) /\
    lookup_var_slot_from_layout cx tr mid id = SOME off /\
    evaluate_type (get_tenv cx) typ = SOME tv ==>
    declared_root_event cx (StorageRoot tr off tv)
Proof
  rpt strip_tac >> drule find_storage_decl_name >> strip_tac >> gvs[] >>
  simp[declared_root_event_def] >>
  qexistsl_tac [`mid`,`id`,`[]`] >> simp[declared_storage_region_def]
QED

Theorem lookup_global_declared_roots[local]:
  !cx mid name.
    trace_roots_preserved (declared_root_event cx) (mapping_result cx)
      (lookup_global cx mid name)
Proof
  simp[trace_roots_preserved_def] >> rpt gen_tac >> rpt strip_tac
  >- (gvs[lookup_global_def, bind_def, ignore_bind_def, lift_option_type_def,
          option_CASE_rator, prod_CASE_rator, var_decl_info_CASE_rator,
          return_def, raise_def, get_immutables_def, get_address_immutables_def,
          record_storage_event_def, AllCaseEqs()] >>
      metis_tac[ordinary_root_event]) >>
  Cases_on `v` >> gvs[mapping_result_def] >>
  drule lookup_global_mapping_region >> simp[]
QED

Theorem set_global_declared_roots:
  !cx mid name v st res st'.
    set_global cx mid name v st = (res,st') /\
    EVERY (declared_root_event cx) st.storage_trace ==>
    EVERY (declared_root_event cx) st'.storage_trace
Proof
  rpt gen_tac >>
  simp[set_global_def, bind_def, ignore_bind_def, lift_option_type_def,
       option_CASE_rator, prod_CASE_rator, var_decl_info_CASE_rator,
       record_storage_event_def, return_def, raise_def, AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[write_storage_slot_eq, AllCaseEqs()] >>
  Cases_on `is_transient` >> simp[set_storage_def] >>
  drule_all ordinary_root_event >> simp[]
QED

Theorem mapping_root_event[local]:
  !cx tr slot kt typ key tv.
    storage_mapping_region cx tr slot (HashMapT kt (Type typ)) /\
    evaluate_type (get_tenv cx) typ = SOME tv ==>
    declared_root_event cx
      (StorageRoot tr (w2n (hashmap_slot slot (encode_hashmap_key kt key))) tv)
Proof
  simp[storage_mapping_region_def, declared_root_event_def] >>
  rpt strip_tac >>
  qexistsl_tac [`mid`, `var_name`, `key_prefix ++ [ValueSubscript key]`] >>
  simp[w2n_lt] >>
  first_x_assum irule >> simp[resolve_hashmap_leaf_def, subscript_to_value_def]
QED

Theorem roots_run[local]:
  !P Q action st res st'.
    trace_roots_preserved P Q action /\
    action st = (res,st') /\ EVERY P st.storage_trace ==>
    EVERY P st'.storage_trace /\ (!v. res = INL v ==> Q v)
Proof
  simp[trace_roots_preserved_def] >> metis_tac[]
QED

Theorem roots_bind[local]:
  !Q P R f g.
    trace_roots_preserved P Q f /\
    (!v st st'. f st = (INL v,st') ==> Q v ==> trace_roots_preserved P R (g v)) ==>
    trace_roots_preserved P R (bind f g)
Proof
  rpt gen_tac >> strip_tac >>
  simp[trace_roots_preserved_def, bind_def, prod_CASE_rator, sum_CASE_rator] >>
  rpt gen_tac >> strip_tac >> gvs[AllCaseEqs()] >>
  metis_tac[roots_run, sumTheory.sum_distinct]
QED

Theorem roots_try[local]:
  !P Q f h.
    trace_roots_preserved P Q f /\
    (!e st st'. f st = (INR e,st') ==> trace_roots_preserved P Q (h e)) ==>
    trace_roots_preserved P Q (try f h)
Proof
  rpt gen_tac >> strip_tac >>
  simp[trace_roots_preserved_def, try_def, prod_CASE_rator, sum_CASE_rator] >>
  rpt gen_tac >> strip_tac >> gvs[AllCaseEqs()] >>
  metis_tac[roots_run, sumTheory.sum_distinct]
QED

Theorem roots_finally[local]:
  !P Q f g.
    trace_roots_preserved P Q f /\ trace_roots_preserved P (K T) g ==>
    trace_roots_preserved P Q (finally f g)
Proof
  rpt gen_tac >> strip_tac >>
  simp[trace_roots_preserved_def, finally_def, ignore_bind_def, bind_def,
       prod_CASE_rator, sum_CASE_rator] >>
  rpt gen_tac >> strip_tac >>
  gvs[AllCaseEqs(), return_def, raise_def] >>
  metis_tac[roots_run, sumTheory.sum_distinct]
QED

Theorem roots_finally_unless_halt[local]:
  !P Q f g.
    trace_roots_preserved P Q f /\ trace_roots_preserved P (K T) g ==>
    trace_roots_preserved P Q (finally_unless_halt f g)
Proof
  rpt gen_tac >> strip_tac >>
  simp[trace_roots_preserved_def, finally_unless_halt_def, ignore_bind_def,
       bind_def, prod_CASE_rator, sum_CASE_rator] >>
  rpt gen_tac >> strip_tac >>
  gvs[AllCaseEqs(), return_def, raise_def] >>
  metis_tac[roots_run, sumTheory.sum_distinct]
QED

Theorem roots_return[local]:
  !P Q v. Q v ==> trace_roots_preserved P Q (return v)
Proof
  simp[trace_roots_preserved_def, return_def]
QED

Theorem roots_raise[local]:
  !P Q e. trace_roots_preserved P Q (raise e)
Proof
  simp[trace_roots_preserved_def, raise_def]
QED

Theorem roots_cond[local]:
  !P Q b f g.
    (b ==> trace_roots_preserved P Q f) /\
    (~b ==> trace_roots_preserved P Q g) ==>
    trace_roots_preserved P Q (if b then f else g)
Proof
  Cases_on `b` >> simp[]
QED

Theorem roots_stk[local]:
  !cx f. declared_root_event (cx with stk updated_by f) = declared_root_event cx /\
         mapping_result (cx with stk updated_by f) = mapping_result cx
Proof
  simp[FUN_EQ_THM] >> rpt strip_tac >> Cases_on `x` >>
  simp[declared_root_event_def, mapping_result_def, storage_mapping_region_def,
       lookup_var_slot_from_layout_def, get_tenv_def]
QED

Theorem extend_place_declared_roots[local]:
  !cx operand sb. mapping_result cx operand ==>
    trace_roots_preserved (declared_root_event cx) (mapping_result cx)
      (extend_place cx operand sb)
Proof
  ntac 3 gen_tac >> Cases_on `operand` >>
  simp[mapping_result_def, trace_roots_preserved_def, extend_place_def, raise_def]
  >- (rpt strip_tac
      >- (drule extend_place_PlaceR_state >> simp[]) >>
      rename1 `PlaceR pl` >> Cases_on `pl` >>
      gvs[extend_place_def, bind_def, ignore_bind_def, prod_CASE_rator,
          sum_CASE_rator, return_def, AllCaseEqs(), mapping_result_def]) >>
  Cases_on `sb` >>
  simp[extend_place_def, bind_def, ignore_bind_def, lift_option_type_def,
       value_type_CASE_rator, option_CASE_rator, return_def, raise_def,
       record_storage_event_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[mapping_result_def] >>
  metis_tac[mapping_root_event, storage_mapping_region_step]
QED

Theorem roots_state_reads[local]:
  (!P obs. trace_roots_preserved P (K T) (\st. return (obs st) st)) /\
  (!P cx pv. trace_roots_preserved P (K T) (read_result cx pv)) /\
  (!P cx vs. trace_roots_preserved P (K T) (read_results cx vs)) /\
  (!P cx pl. trace_roots_preserved P (K T) (read_place cx pl)) /\
  (!P cx pl. trace_roots_preserved P (K T) (place_type_value cx pl)) /\
  (!P cx pv. trace_roots_preserved P (K T) (result_array_length cx pv))
Proof
  simp[trace_roots_preserved_def, return_def] >>
  metis_tac[read_result_state, read_results_state, read_place_state,
    place_type_value_state, result_array_length_state]
QED

Theorem roots_state_primitives[local]:
  (!P. trace_roots_preserved P (K T) get_scopes) /\
  (!P scs. trace_roots_preserved P (K T) (set_scopes scs)) /\
  (!P. trace_roots_preserved P (K T) push_scope) /\
  (!P nm ty v. trace_roots_preserved P (K T) (push_scope_with_var nm ty v)) /\
  (!P. trace_roots_preserved P (K T) pop_scope) /\
  (!P sf sc cx. trace_roots_preserved P (K T) (push_function sf sc cx)) /\
  (!P scs. trace_roots_preserved P (K T) (pop_function scs)) /\
  (!P. trace_roots_preserved P (K T) get_accounts) /\
  (!P fa. trace_roots_preserved P (K T) (update_accounts fa)) /\
  (!P. trace_roots_preserved P (K T) get_transient_storage) /\
  (!P ft. trace_roots_preserved P (K T) (update_transient ft)) /\
  (!P fp. trace_roots_preserved P (K T) (update_pending_deletions fp)) /\
  (!P. trace_roots_preserved P (K T) get_pending_deletions) /\
  (!P lg. trace_roots_preserved P (K T) (push_log lg)) /\
  (!P logs. trace_roots_preserved P (K T) (append_logs logs)) /\
  (!P cx imms. trace_roots_preserved P (K T) (set_address_immutables cx imms)) /\
  (!P cx tr. trace_roots_preserved P (K T) (get_storage_backend cx tr)) /\
  (!P cx tr slot tv v.
     trace_roots_preserved P (K T) (write_storage_slot cx tr slot tv v))
Proof
  simp[trace_roots_preserved_def, get_scopes_def, set_scopes_def, push_scope_def,
       push_scope_with_var_def, push_function_def, pop_function_def,
       get_accounts_def, update_accounts_def, get_transient_storage_def,
       update_transient_def, get_pending_deletions_def, update_pending_deletions_def, push_log_def,
       append_logs_def, set_address_immutables_def, get_storage_backend_eq,
       return_def, pop_scope_def, write_storage_slot_eq] >>
  rpt conj_tac >> rpt gen_tac
  >- (Cases_on `st.scopes` >> simp[return_def, raise_def] >> strip_tac >> gvs[]) >>
  Cases_on `tr` >> simp[set_storage_def, AllCaseEqs()] >> strip_tac >> gvs[]
QED

Theorem roots_events[local]:
  (!P ev. P ev ==> trace_roots_preserved P (K T) (record_storage_event ev)) /\
  (!cx. trace_roots_preserved (declared_root_event cx) (K T) record_storage_backend)
Proof
  simp[trace_roots_preserved_def, record_storage_event_def,
       record_storage_backend_def, return_def, declared_root_event_def]
QED

Theorem roots_call_outcome[local]:
  (!cx rq. trace_roots_preserved (declared_root_event cx) (K T)
     (take_request_outcome rq)) /\
  (!cx kind v code. trace_roots_preserved (declared_root_event cx) (K T)
     (take_create_outcome kind v code)) /\
  (!cx rq oc. trace_roots_preserved (declared_root_event cx) (K T)
     (adopt_call_outcome rq oc))
Proof
  simp[trace_roots_preserved_def, take_request_outcome_def, take_create_outcome_def,
       adopt_call_outcome_equation, AllCaseEqs()] >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  rpt (pairarg_tac >> fs[]) >>
  gvs[declared_root_event_def, AllCaseEqs()]
QED

Theorem roots_assert[local]:
  !P guard err. trace_roots_preserved P (K T) (assert guard err)
Proof
  Cases_on `guard` >> simp[trace_roots_preserved_def, assert_def]
QED

Theorem roots_take_call[local]:
  (!cx gas target calldata amount. trace_roots_preserved (declared_root_event cx) (K T)
     (take_call_outcome gas target calldata amount)) /\
  (!cx gas target calldata amount. trace_roots_preserved (declared_root_event cx) (K T)
     (take_delegate_outcome gas target calldata amount))
Proof
  simp[trace_roots_preserved_def, take_call_outcome_def, take_delegate_outcome_def] >>
  metis_tac[roots_run, roots_call_outcome]
QED

val roots_context_simps = [roots_stk, FST, SND, pair_case_thm, UNCURRY,
  push_function_def, return_def, sumTheory.INL_11, PAIR_EQ, ignore_bind_def,
  oneTheory.one];
val ROOTS_IH = evalWalkLib.IH_TAC {stop = K false,
  normalise = SIMP_RULE bool_ss roots_context_simps};

(* Only a successful mapping reference needs to carry result provenance. *)
fun ROOTS_BIND (g as (_,w)) =
  let
    val (head,[event_pred,_,action]) = strip_comb w
    val (bind_head,[first,_]) = strip_comb action
    val (_,result) = dom_rng (type_of first)
    val (outcome,_) = pairSyntax.dest_prod result
    val (ty,_) = sumSyntax.dest_sum outcome
    fun mapping () = mk_comb (``mapping_result``, rand event_pred)
    val pred =
      if ty = ``:eval_result`` then mapping ()
      else if ty = ``:eval_result # (eval_result # subscript) list`` then
        let val pair = mk_var ("r", ty)
        in mk_abs (pair, mk_comb (mapping (), pairSyntax.mk_fst pair)) end
      else inst [alpha |-> ty] ``K T : 'a -> bool``
  in
    if same_const head ``trace_roots_preserved`` andalso
       same_const bind_head ``vyperState$bind`` then
      (MATCH_MP_TAC (ISPEC pred roots_bind) >> conj_tac) g
    else NO_TAC g
  end handle Bind => NO_TAC g | HOL_ERR _ => NO_TAC g;

val roots_leaf_rules = [roots_raise, roots_return, roots_assert, roots_state_reads,
  SIMP_RULE bool_ss [return_def] (CONJUNCT1 roots_state_reads),
  roots_state_primitives, roots_events, roots_call_outcome, roots_take_call,
  lookup_global_declared_roots, extend_place_declared_roots];

val roots_combinators = [roots_cond, roots_finally, roots_finally_unless_halt, roots_try];
val roots_unfolds = [ignore_bind_def, assert_def, check_def, type_check_def,
  check_not_static_def, lift_option_type_def, lift_option_def,
  lift_sum_def, lift_sum_runtime_def];
val ROOTS_SIMPLE = simp_tac (srw_ss()) [
  mapping_result_def, declared_root_event_def] >> NO_TAC;

fun ROOTS_WALK extra_leaves unfolds =
  let
    val leaves = List.concat (map (CONJUNCTS o SPEC_ALL)
      (extra_leaves @ roots_leaf_rules))
    fun leaf th =
      let val fact = SPEC_ALL th in
        if is_imp (concl fact) then
          (snd (dest_imp (concl fact)), MATCH_MP_TAC fact)
        else (concl fact, MATCH_ACCEPT_TAC fact)
      end
    val net = evalWalkLib.walk_net (map SPEC_ALL roots_combinators) (map leaf leaves)
  in
    rpt (evalWalkLib.STEP {net = net, at = RAND_CONV, unfolds = unfolds @ roots_unfolds,
      intros = [ROOTS_BIND, CONV_TAC (HO_REWR_CONV FORALL_PROD),
        gen_tac, strip_tac, ROOTS_SIMPLE],
      fallbacks = [ROOTS_IH, evalWalkLib.NORMALISE_IH_TAC ROOTS_IH]})
  end;

Theorem roots_misc_primitives[local]:
  (!P cx. trace_roots_preserved P (K T) (get_address_immutables cx)) /\
  (!P. trace_roots_preserved P (K T) next_gas_reading) /\
  (!P. trace_roots_preserved P (K T) (\st. (INL (IS_SOME st.outcomes),st)))
Proof
  simp[trace_roots_preserved_def, get_address_immutables_def, next_gas_reading_def,
       lift_option_type_def, option_CASE_rator, AllCaseEqs()] >>
  rpt strip_tac >> gvs[return_def, raise_def]
QED

Theorem roots_places_and_scopes[local]:
  (!cx ty pv sb. mapping_result cx pv ==>
     trace_roots_preserved (declared_root_event cx) (mapping_result cx)
       (select_result cx ty pv sb)) /\
  (!cx pv. trace_roots_preserved (declared_root_event cx) (mapping_result cx)
       (conditional_result cx pv)) /\
  (!P pv. trace_roots_preserved P (K T) (get_place pv)) /\
  (!P cx pv ty. trace_roots_preserved P (K T) (array_iterator_results cx ty pv)) /\
  (!P cx pl value. trace_roots_preserved P (K T) (write_place cx pl value)) /\
  (!P cx pl value. trace_roots_preserved P (K T) (append_place cx pl value)) /\
  (!P nm ty value. trace_roots_preserved P (K T) (new_variable nm ty value)) /\
  (!P nm value. trace_roots_preserved P (K T) (set_variable nm value)) /\
  (!cx sid flag. trace_roots_preserved (declared_root_event cx) (mapping_result cx)
       (lookup_flag_mem cx sid flag))
Proof
  rpt conj_tac >> rpt gen_tac >>
  ROOTS_WALK [roots_misc_primitives]
    [oneline select_result_def, oneline conditional_result_def, oneline get_place_def,
     array_iterator_results_def, oneline write_place_def, oneline append_place_def,
     get_immutables_def, set_immutable_def, new_variable_def, set_variable_def,
     oneline lookup_flag_mem_def]
QED

Theorem roots_pop_place[local]:
  !cx pl. trace_roots_preserved (declared_root_event cx) (mapping_result cx)
      (pop_place cx pl)
Proof
  recInduct pop_place_ind >> rpt strip_tac >>
  pure_rewrite_tac[pop_place_def] >>
  ROOTS_WALK [roots_misc_primitives]
    [get_immutables_def, set_immutable_def]
QED

Theorem roots_locks[local]:
  (!cx nr view. trace_roots_preserved (declared_root_event cx) (K T)
     (lock_if_nr cx nr view)) /\
  (!cx nr view. trace_roots_preserved (declared_root_event cx) (K T)
     (unlock_if_nr cx nr view))
Proof
  rpt conj_tac >> rpt gen_tac >>
  ROOTS_WALK [] [lock_if_nr_def, unlock_if_nr_def, acquire_nonreentrant_lock_def,
    release_nonreentrant_lock_def]
QED

Theorem roots_call_helpers[local]:
  (!cx source dest amount.
     trace_roots_preserved (declared_root_event cx) (K T)
       (transfer_value source dest amount)) /\
  (!cx mut. trace_roots_preserved (declared_root_event cx) (K T)
     (send_call_value mut cx)) /\
  (!P exc. trace_roots_preserved P (K T) (handle_function exc)) /\
  (!P exc. trace_roots_preserved P (K T) (handle_loop_exception exc))
Proof
  rpt conj_tac >> rpt gen_tac >>
  ROOTS_WALK [] [transfer_value_def, send_call_value_def,
    oneline handle_function_def, handle_loop_exception_def]
QED

Theorem roots_precompile[local]:
  !cx bt vs. trace_roots_preserved (declared_root_event cx) (K T)
    (precompile_call_success bt vs)
Proof
  simp[trace_roots_preserved_def, precompile_call_success_def] >>
  rpt gen_tac >> Cases_on `precompile_builtin bt` >> simp[return_def] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `st.outcomes` >> gvs[return_def] >>
  rename1 `st.outcomes = SOME os` >> Cases_on `os` >>
  gvs[check_def, assert_def, raise_def] >>
  qmatch_asmsub_abbrev_tac `bind action next st = _` >>
  `trace_roots_preserved (declared_root_event cx) (K T) (bind action next)` by
    (unabbrev_all_tac >> ROOTS_WALK [] []) >>
  drule_all roots_run >> simp[]
QED

Theorem roots_external_calls[local]:
  (!cx flags target calldata amount gas.
     trace_roots_preserved (declared_root_event cx) (mapping_result cx)
       (eval_raw_call cx flags target calldata amount gas)) /\
  (!cx static_flag skip_check sigt opts vs.
     trace_roots_preserved (declared_root_event cx) (mapping_result cx)
       (eval_ext_call cx static_flag skip_check sigt opts vs)) /\
  (!cx has_gas vs. trace_roots_preserved (declared_root_event cx) (mapping_result cx)
     (eval_send cx has_gas vs))
Proof
  rpt conj_tac >> rpt gen_tac >>
  ROOTS_WALK [] [eval_raw_call_def, oneline eval_ext_call_def, eval_ext_call_effects_def,
    oneline eval_send_def, frame_call_value_def]
QED


Theorem roots_create_oracle[local]:
  !cx salt value code rof.
    trace_roots_preserved (declared_root_event cx) (mapping_result cx)
      (create_oracle_result salt value code rof)
Proof
  rpt gen_tac >> simp[trace_roots_preserved_def, create_oracle_result_def] >>
  rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `take_create_outcome kind value code st` >>
  Cases_on `take_create_outcome kind value code st` >>
  rename1 `take_create_outcome _ _ _ _ = (outcome,mid)` >>
  `trace_roots_preserved (declared_root_event cx) (K T)
    (take_create_outcome kind value code)` by simp[roots_call_outcome] >>
  Cases_on `outcome` >> simp[] >> strip_tac >>
  `EVERY (declared_root_event cx) mid.storage_trace` by metis_tac[roots_run] >>
  gvs[] >>
  rename1 `take_create_outcome _ _ _ _ = (INL result,_)` >>
  PairCases_on `result` >> gvs[] >>
  Cases_on `adopt_call_outcome result0 result1 mid` >>
  `trace_roots_preserved (declared_root_event cx) (K T)
    (adopt_call_outcome result0 result1)` by simp[roots_call_outcome] >>
  drule_all roots_run >> gvs[AllCaseEqs(), mapping_result_def]
QED

Theorem roots_create[local]:
  !cx kind has_salt rof tys offset vs.
    trace_roots_preserved (declared_root_event cx) (mapping_result cx)
      (eval_create_operands cx kind has_salt rof tys offset vs)
Proof
  rpt gen_tac >> Cases_on `kind` >>
  ROOTS_WALK [roots_create_oracle, roots_misc_primitives]
    [eval_create_operands_def, eval_create_def, check_create_blueprint_def,
     create_soft_failure_def]
QED

Triviality roots_for_index_in_bounds:
  trace_roots_preserved P (K T) (for_index_in_bounds cx cur rest)
Proof
  simp[trace_roots_preserved_def] >> metis_tac[for_index_in_bounds_state]
QED

Triviality roots_recheck_target_indices:
  trace_roots_preserved P (K T) (recheck_target_indices cx ancestors)
Proof
  simp[trace_roots_preserved_def] >> metis_tac[recheck_target_indices_state, SND]
QED

Triviality roots_extend_storage_array:
  !vs slot. trace_roots_preserved P (K T) (extend_storage_array cx tr slot tv vs)
Proof
  Induct >> simp[trace_roots_preserved_def, extend_storage_array_def, return_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `write_storage_slot cx tr slot tv h st` >>
  rename1 `write_storage_slot _ _ _ _ _ _ = (result,mid)` >>
  `EVERY P mid.storage_trace` by metis_tac[roots_run, roots_state_primitives] >>
  Cases_on `result` >> gvs[oneTheory.one, trace_roots_preserved_def] >> metis_tac[]
QED

Triviality roots_extend_array_place:
  trace_roots_preserved P (K T) (extend_array_place cx p v)
Proof
  map_every qid_spec_tac [`v`, `p`, `cx`] >>
  ho_match_mp_tac extend_array_place_ind >> rpt conj_tac >> rpt strip_tac >>
  simp_tac bool_ss [Once extend_array_place_def, LET_THM] >>
  ROOTS_WALK [roots_extend_storage_array, roots_places_and_scopes] []
QED

Triviality roots_base_place:
  trace_roots_preserved (declared_root_event cx) (mapping_result cx) (eval_base_place cx t) =
  trace_roots_preserved (declared_root_event cx) (\r. mapping_result cx (FST r))
    (eval_target_reference cx t)
Proof
  simp[trace_roots_preserved_def] >> eq_tac >> rpt strip_tac >>
  metis_tac[eval_base_place_reference_bridge, pairTheory.SND, pairTheory.PAIR,
    sumTheory.sum_CASES, pairTheory.FST]
QED

val evaluator_roots = [roots_for_index_in_bounds, roots_places_and_scopes, roots_pop_place, roots_locks,
  roots_call_helpers, roots_precompile, roots_external_calls, roots_create,
  roots_misc_primitives, roots_recheck_target_indices, roots_extend_array_place];

Theorem evaluate_declared_roots[local]:
  (!cx stmt. trace_roots_preserved (declared_root_event cx) (K T)
     (eval_stmt cx stmt)) /\
  (!cx stmts. trace_roots_preserved (declared_root_event cx) (K T)
     (eval_stmts cx stmts)) /\
  (!cx it. trace_roots_preserved (declared_root_event cx) (K T)
     (eval_iterator cx it)) /\
  (!cx ty nm bdy cur vs. trace_roots_preserved (declared_root_event cx) (K T)
     (eval_for cx ty nm bdy cur vs)) /\
  (!cx expr. trace_roots_preserved (declared_root_event cx) (mapping_result cx)
     (eval_expr cx expr)) /\
  (!cx exprs. trace_roots_preserved (declared_root_event cx) (K T)
     (eval_exprs cx exprs)) /\
  (!cx target. trace_roots_preserved (declared_root_event cx) (mapping_result cx)
     (eval_base_place cx target)) /\
  (!cx target. trace_roots_preserved (declared_root_event cx) (K T)
     (eval_target_place cx target)) /\
  (!cx target v. trace_roots_preserved (declared_root_event cx) (K T)
     (assign_tuple_targets cx target v)) /\
  (!cx targets vs. trace_roots_preserved (declared_root_event cx) (K T)
     (assign_tuple_target_list cx targets vs))
Proof
  pure_rewrite_tac[roots_base_place] >>
  ho_match_mp_tac evaluate_ind >> rpt conj_tac >> rpt strip_tac >>
  simp_tac bool_ss [Once evaluate_def] >>
  ROOTS_WALK evaluator_roots [switch_BoolV_def] >>
  gvs[code_slice_source_SOME, push_function_def,
      vyperTypeEvalProofsTheory.lift_option_type_INL_eq,
      type_check_def, assert_def, return_def, raise_def, ignore_bind_def,
      roots_stk, DISJ_IMP_THM, FORALL_AND_THM, AllCaseEqs()] >>
  evalWalkLib.FORWARD_IH_TAC {normalise = I}
QED

val () = monadsyntax.enable_monad "vyper_evaluation";

Theorem external_entry_roots[local]:
  !cx mut defaults tenv args vals nr stmts st res st'.
    (do send_call_value mut cx;
        dvs <- eval_external_defaults cx defaults;
        case bind_arguments tenv args (vals ++ dvs) of
          NONE => raise (Error (RuntimeError "call bind_arguments"))
        | SOME env => do
            set_scopes [env]; lock_if_nr cx nr (is_view_mut mut); eval_stmts cx stmts
          od
     od) st = (res,st') /\ EVERY (declared_root_event cx) st.storage_trace ==>
    EVERY (declared_root_event cx) st'.storage_trace
Proof
  rpt gen_tac >> strip_tac >>
  qmatch_asmsub_abbrev_tac `ignore_bind first next st = _` >>
  `trace_roots_preserved (declared_root_event cx) (K T) (ignore_bind first next)` by
    (unabbrev_all_tac >>
     ROOTS_WALK (evaluate_declared_roots :: evaluator_roots) [eval_external_defaults_def]) >>
  drule_all roots_run >> simp[]
QED

Theorem unlock_declared_roots[local]:
  !cx nr view st res st'.
    unlock_if_nr cx nr view st = (res,st') /\
    EVERY (declared_root_event cx) st.storage_trace ==>
    EVERY (declared_root_event cx) st'.storage_trace
Proof
  rpt strip_tac >> metis_tac[roots_locks, roots_run]
QED

Theorem call_external_function_trace_declared_roots[local]:
  !orc gs am cx nr mut ts mods args defaults vals stmts ret res am' rqs trace.
    ~cx.in_deploy /\
    call_external_function_trace orc gs am cx nr mut ts mods
      args defaults vals stmts ret = (res,am',rqs,trace) ==>
    EVERY (declared_root_event cx) trace
Proof
  rpt gen_tac >> strip_tac >>
  gvs[call_external_function_trace_def, Excl "lock_if_nr_def",
      Excl "unlock_if_nr_def", Excl "is_view_mut_def", AllCaseEqs()] >>
  qmatch_asmsub_abbrev_tac `ignore_bind (send_call_value mut cx) next init` >>
  Cases_on `ignore_bind (send_call_value mut cx) next init` >>
  rename1 `ignore_bind _ _ _ = (entry_res,mid)` >>
  `EVERY (declared_root_event cx) init.storage_trace` by simp[Abbr `init`] >>
  `EVERY (declared_root_event cx) mid.storage_trace` by
    (unabbrev_all_tac >> drule_all external_entry_roots >> simp[]) >>
  Cases_on `entry_res`
  >| [all_tac, rename1 `ignore_bind _ _ _ = (INR exc,_)` >> Cases_on `exc`] >>
  gvs[Excl "unlock_if_nr_def", Excl "is_view_mut_def"] >>
  Cases_on `unlock_if_nr cx nr (is_view_mut mut) mid` >>
  rename1 `unlock_if_nr _ _ _ _ = (unlock_res,last)` >>
  drule_all_then assume_tac unlock_declared_roots >>
  Cases_on `unlock_res` >>
  gvs[Excl "unlock_if_nr_def", Excl "is_view_mut_def"] >>
  Cases_on `evaluate_type (type_env_all_modules mods) ret` >> gvs[] >>
  qmatch_asmsub_rename_tac `safe_cast return_tv value` >>
  Cases_on `safe_cast return_tv value` >> gvs[]
QED

Theorem source_storage_trace_declared_root:
  !am tx os gs tr off tv.
    MEM (StorageRoot tr off tv) (source_storage_trace am tx os gs) ==>
    ?mid name keys.
      declared_storage_region
        (initial_evaluation_context am.sources am.layouts tx
           (find_function_module am tx.target tx.function_name))
        mid name keys = SOME (tr,n2w off,tv) /\
      (keys = [] ==>
       lookup_var_slot_from_layout
         (initial_evaluation_context am.sources am.layouts tx
            (find_function_module am tx.target tx.function_name))
         tr mid name = SOME off) /\
      (keys <> [] ==> off < dimword(:256))
Proof
  rpt gen_tac >>
  qabbrev_tac `cx = initial_evaluation_context am.sources am.layouts tx
             (find_function_module am tx.target tx.function_name)` >>
  qsuff_tac `EVERY (declared_root_event cx) (source_storage_trace am tx os gs)`
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      first_x_assum (qspec_then `StorageRoot tr off tv` mp_tac) >>
      simp[declared_root_event_def]) >>
  simp[source_storage_trace_def, call_external_trace_def] >>
  qpat_assum `Abbrev (cx = _)`
    (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `ALOOKUP am.sources tx.target` >> gvs[] >>
  qabbrev_tac `code = case find_function_module am tx.target tx.function_name of
                       NONE => get_self_code cx
                     | SOME src_id => get_module_code cx (SOME src_id)` >>
  Cases_on `code` >> gvs[] >>
  Cases_on `lookup_exported_function cx am tx.function_name` >> gvs[] >>
  rename1 `lookup_exported_function _ _ _ = SOME entry` >>
  PairCases_on `entry` >> gvs[] >>
  rename1 `ALOOKUP _ _ = SOME mods` >>
  rename1 `option_CASE (find_function_module _ _ _) _ _ = SOME tops` >>
  rename1 `lookup_exported_function _ _ _ = SOME (mut,nr,args,dflts,ret,stmts)` >>
  Cases_on `call_external_function_trace (SOME os) gs am cx nr mut tops mods
              args dflts tx.args stmts ret` >>
  rename1 `call_external_function_trace _ _ _ _ _ _ _ _ _ _ _ _ _ = (res,rest)` >>
  PairCases_on `rest` >>
  `~cx.in_deploy` by simp[Abbr `cx`, initial_evaluation_context_def] >>
  drule_all_then assume_tac call_external_function_trace_declared_roots >>
  Cases_on `res` >> simp[] >>
  rename1 `_ = (INR exc,_,_,_)` >> Cases_on `exc` >> simp[]
QED
