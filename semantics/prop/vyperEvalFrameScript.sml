(* Evaluator frame theorem.  A transitive relation R on evaluation states
 * that holds across every machine-invisible step (machine_frame) and across
 * each state-changing primitive the evaluator calls relates the start and end
 * states of every evaluator function. *)
Theory vyperEvalFrame
Ancestors
  pair vyperAST vyperMachineFrame vyperCallOutcomeFrame
  vyperCreateFrame vyperStorageBackend vyperStatePreservation vyperPlaceFrames vyperInterpreter vyperState
Libs monadsyntax evalWalkLib

val () = monadsyntax.enable_monad "vyper_evaluation";

Theorem state_rel_frame_machine:
  (!s t. machine_frame s t ==> R s t) /\ state_rel_frame machine_frame f ==>
  state_rel_frame R f
Proof
  simp[state_rel_frame_def]
QED

Theorem recheck_target_indices_state:
  SND (recheck_target_indices cx ancestors st) = st
Proof
  qid_spec_tac `st` >> Induct_on `ancestors`
  >- simp[recheck_target_indices_def, return_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  rename1 `recheck_target_indices cx ((pv,sb)::ancestors) st` >>
  Cases_on `recheck_target_index cx pv sb st` >>
  rename1 `recheck_target_index cx pv sb st = (result,st')` >>
  `st' = st` by
    (Cases_on `pv` >>
     gvs[recheck_target_index_def, ignore_bind_def, bind_def, return_def,
         AllCaseEqs()] >>
     metis_tac[extend_place_PlaceR_state]) >>
  Cases_on `result` >> gvs[recheck_target_indices_def]
QED

Theorem machine_frame_recheck_target_indices:
  state_rel_frame machine_frame (recheck_target_indices cx ancestors)
Proof
  simp[state_rel_frame_def, recheck_target_indices_state, machine_frame_def]
QED

Theorem machine_frame_get_storage_backend[local]:
  state_rel_frame machine_frame (get_storage_backend cx tr)
Proof
  rw[state_rel_frame_def] >>
  Cases_on `get_storage_backend cx tr st` >>
  drule get_storage_backend_state >> simp[machine_frame_def]
QED

Theorem state_rel_frame_base_place[local]:
  state_rel_frame R (eval_base_place cx t) =
  state_rel_frame R (eval_target_reference cx t)
Proof
  simp[state_rel_frame_def, eval_base_place_reference_bridge]
QED

Theorem state_rel_frame_extend_storage_array[local]:
  (!s t u. R s t /\ R t u ==> R s u) /\
  (!s. R s s) /\
  (!slot v. state_rel_frame R (write_storage_slot cx tr slot tv v)) ==>
  state_rel_frame R (extend_storage_array cx tr slot tv vs)
Proof
  qid_spec_tac `slot` >> Induct_on `vs`
  >- simp[extend_storage_array_def, state_rel_frame_def, return_def] >>
  rpt strip_tac >>
  rewrite_tac[state_rel_frame_def] >> gen_tac >>
  rename1 `extend_storage_array cx tr slot tv (v::vs) st` >>
  Cases_on `write_storage_slot cx tr slot tv v st` >>
  rename1 `write_storage_slot cx tr slot tv v st = (res,st')` >>
  `R st st'` by
    (fs[state_rel_frame_def] >>
     first_x_assum (qspecl_then [`slot`, `v`, `st`] mp_tac) >> simp[]) >>
  Cases_on `res` >> simp[extend_storage_array_def] >>
  qpat_assum `!s t u. R s t /\ R t u ==> R s u`
    (qspecl_then [`st`, `st'`] irule) >>
  qexists_tac `st'` >>
  fs[state_rel_frame_def] >>
  qpat_x_assum `!slot. _ ==> !s. R s (SND (extend_storage_array _ _ slot _ _ s))`
    (qspec_then `slot + n2w (type_slot_size tv)`
      (fn ih => qpat_assum `!s t u. R s t /\ R t u ==> R s u`
        (fn trans => ACCEPT_TAC (Q.SPEC `st'` (MP ih trans)))))
QED

val R_tm = mk_var ("R", type_of ``machine_frame``);

(* Each leaf is indexed under its conclusion with machine_frame generalised to
   R, and applied through state_rel_frame_machine. *)
val eval_frame_net =
  let
    val rules = [state_rel_frame_bind_guarded, state_rel_frame_try,
      state_rel_frame_finally, state_rel_frame_finally_unless_halt]
    val leaves = [machine_frame_primitives, machine_frame_read_result,
      machine_frame_read_results, machine_frame_reads, machine_frame_select_result,
      machine_frame_extend_place, machine_frame_get_place, machine_frame_read_place,
      machine_frame_place_type_value, machine_frame_new_variable,
      machine_frame_next_gas_reading, machine_frame_precompile_call_success,
      machine_frame_handlers, machine_frame_push_function,
      machine_frame_pop_function, machine_frame_unchanged_reads,
      machine_frame_array_iterator_results, machine_frame_for_index_in_bounds,
      machine_frame_recheck_target_indices, machine_frame_lookup_global,
      machine_frame_get_storage_backend]
    fun leaf th = (subst [``machine_frame`` |-> R_tm] (concl th),
      MATCH_MP_TAC state_rel_frame_machine >> conj_tac >-
        first_assum ACCEPT_TAC >> MATCH_ACCEPT_TAC th)
  in evalWalkLib.walk_net (map SPEC_ALL rules)
       (map leaf (List.concat (map (CONJUNCTS o SPEC_ALL) leaves))) end;

val EVAL_FRAME_IH_TAC = evalWalkLib.IH_TAC {stop = K false,
  normalise = SIMP_RULE bool_ss
    [oneTheory.one, ignore_bind_def, FST, SND, pair_case_thm, UNCURRY,
     lock_if_nr_def, unlock_if_nr_def]};

val EVAL_FRAME_STEP = evalWalkLib.STEP {net = eval_frame_net, at = RAND_CONV,
  unfolds = [switch_BoolV_def, ignore_bind_def,
    vyperCreateTheory.eval_create_operands_def, LET_THM],
  intros = [CONV_TAC (HO_REWR_CONV FORALL_PROD), gen_tac, strip_tac, conj_tac,
    CONV_TAC (RAND_CONV ETA_CONV),
    CHANGED_TAC (fn (asl,w) => simp_tac bool_ss
      (pair_case_thm :: UNCURRY :: List.map ASSUME (List.filter is_eq asl)) (asl,w)),
    COND_CASES_TAC],
  fallbacks = [EVAL_FRAME_IH_TAC, evalWalkLib.NORMALISE_IH_TAC EVAL_FRAME_IH_TAC]};

Theorem state_rel_frame_extend_array_place[local]:
  (!s t u. R s t /\ R t u ==> R s u) /\
  (!s t. machine_frame s t ==> R s t) /\
  (!cx p v. state_rel_frame R (write_place cx p v)) ==>
  state_rel_frame R (extend_array_place cx p v)
Proof
  strip_tac >>
  `!cx tr slot tv v. state_rel_frame R (write_storage_slot cx tr slot tv v)`
    by metis_tac[CONJUNCT1 write_place_def] >>
  `!s. R s s` by metis_tac[machine_frame_refl] >>
  map_every qid_spec_tac [`v`, `p`, `cx`] >>
  ho_match_mp_tac extend_array_place_ind >> rpt conj_tac >> rpt strip_tac >>
  simp_tac bool_ss [Once extend_array_place_def, LET_THM] >>
  rpt (FIRST [EVAL_FRAME_STEP,
    match_mp_tac state_rel_frame_extend_storage_array >> rpt conj_tac >>
    first_assum MATCH_ACCEPT_TAC])
QED

val EVAL_FRAME_CASE = evalWalkLib.EVAL_CASE (rpt strip_tac)
  (FIRST [EVAL_FRAME_STEP,
    match_mp_tac state_rel_frame_extend_array_place >> rpt conj_tac >>
    first_assum ACCEPT_TAC]);

Theorem eval_state_rel_frame:
  (!s t u. R s t /\ R t u ==> R s u) /\
  (!s t. machine_frame s t ==> R s t) /\
  (!cx p v. state_rel_frame R (write_place cx p v)) /\
  (!cx p v. state_rel_frame R (append_place cx p v)) /\
  (!cx p. state_rel_frame R (pop_place cx p)) /\
  (!ev. state_rel_frame R (push_log ev)) /\
  (!a b n. state_rel_frame R (transfer_value a b n)) /\
  (!cx g vs. state_rel_frame R (eval_send cx g vs)) /\
  (!cx st sk sig opts vs. state_rel_frame R (eval_ext_call cx st sk sig opts vs)) /\
  (!cx fl a d m g. state_rel_frame R (eval_raw_call cx fl a d m g)) /\
  (!cx k h r ts vs cs. state_rel_frame R (eval_create cx k h r ts vs cs)) /\
  (!a n v. state_rel_frame R (acquire_nonreentrant_lock a n v)) /\
  (!a n. state_rel_frame R (release_nonreentrant_lock a n)) /\
  (!f. state_rel_frame R (update_accounts f)) /\
  (!f. state_rel_frame R (update_pending_deletions f)) ==>
  (!cx s. state_rel_frame R (eval_stmt cx s)) /\
  (!cx ss. state_rel_frame R (eval_stmts cx ss)) /\
  (!cx it. state_rel_frame R (eval_iterator cx it)) /\
  (!cx tyv nm body cur vs. state_rel_frame R (eval_for cx tyv nm body cur vs)) /\
  (!cx e. state_rel_frame R (eval_expr cx e)) /\
  (!cx es. state_rel_frame R (eval_exprs cx es)) /\
  (!cx t. state_rel_frame R (eval_base_place cx t)) /\
  (!cx t. state_rel_frame R (eval_target_place cx t)) /\
  (!cx g v. state_rel_frame R (assign_tuple_targets cx g v)) /\
  (!cx gs vs. state_rel_frame R (assign_tuple_target_list cx gs vs))
Proof
  pure_rewrite_tac[state_rel_frame_base_place] >>
  strip_tac >> ho_match_mp_tac evaluate_ind >> rpt conj_tac
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- (EVAL_FRAME_CASE >> gvs[] >> EVAL_FRAME_IH_TAC)
  >- (EVAL_FRAME_CASE >> gvs[] >> EVAL_FRAME_IH_TAC)
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- (EVAL_FRAME_CASE >> metis_tac[])
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >- EVAL_FRAME_CASE
  >> EVAL_FRAME_CASE
QED
