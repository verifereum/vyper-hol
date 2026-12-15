(* An immutable-store observation survives evaluation of guarded syntax
   whose internal calls stay within a closed set of keys. *)
Theory vyperLiveObservationFrame
Ancestors
  list rich_list pair sorting vyperAST vyperState vyperContext vyperMisc
  vyperInterpreter vyperTypeSystem vyperTypeCallGraph vyperTypeEvalProofs
  vyperReadOnlyEval vyperCallOutcomeFrame vyperMachineFrame vyperEvalFrame
  vyperImmutablesPreservation vyperCreateFrame vyperStatePreservation
  vyperGuardedTargetBind vyperProtectedImmutableFrame vyperStorageBackend vyperPlaceFrames
  vyperSubscriptOverlap
Libs evalWalkLib

val cell = ``\(st:evaluation_state). obs st.immutables : bool``;
val observation = rhs (concl (DEPTH_CONV BETA_CONV
  ``\s t. ^cell s ==> ^cell t``));
val observation_result = BETA_RULE
  (ISPEC observation (Q.GEN `R` state_rel_frame_result));
val code = ``\cx. get_module_code cx = M /\
                  cx.in_deploy = deploy /\ cx.txn.target = addr``;
val iterator_writes = ``\it. case it of
    Array e => expr_writes_ok G e
  | Range lo hi => expr_writes_ok G lo /\ expr_writes_ok G hi``;
val guarded_place = ``G target /\
  eval_target_place cx target s = (INL pl,t) /\ ^cell s /\ ^cell t``;
fun mutations_when guard = ``\(addr:address). !cx target s pl t.
    ^guard ==>
    (!v. state_rel_frame ^observation (write_place cx pl v)) /\
    (!v. state_rel_frame ^observation (append_place cx pl v)) /\
    state_rel_frame ^observation (pop_place cx pl)``;
val mutations = mutations_when ``cx.txn.target = addr /\ ^guarded_place``;
val code_mutations = mutations_when
  ``get_module_code cx = M /\ cx.txn.target = addr /\ ^guarded_place``;
val live_callables = ``
  !sid fn ts mut nr args ds rt b.
    P (sid,fn) /\ M sid = SOME ts /\
    lookup_callable_function deploy fn ts = SOME (mut,nr,args,ds,rt,b) ==>
    EVERY (expr_writes_ok G) ds /\ stmts_writes_ok G b /\
    EVERY P (function_int_calls ds b)``;

val every_calls_exprs = SIMP_CONV (srw_ss())
  [int_calls_exprs_FLAT_MAP, EVERY_FLAT, EVERY_MAP]
  ``EVERY P (int_calls_exprs es)``;

val observation_target_bind = BETA_RULE
  (INST [``P : evaluation_state -> bool`` |-> cell]
    state_rel_frame_eval_target_bind);

Theorem live_callable_guards[local]:
  ^live_callables /\ ^code cx /\ P (sid,fn) /\
  lift_option_type (get_module_code cx sid) msg s = (INL ts,t) /\
  lift_option_type (lookup_callable_function cx.in_deploy fn ts) msg' s' =
    (INL (mut,nr,args,ds,rt,b),t') ==>
  EVERY (expr_writes_ok G) ds /\ stmts_writes_ok G b /\
  EVERY P (int_calls_exprs ds) /\ EVERY P (int_calls_stmts b)
Proof
  simp[lift_option_type_INL_eq, function_int_calls_def, EVERY_APPEND] >>
  rpt strip_tac >>
  qpat_x_assum `get_module_code cx sid = SOME ts` mp_tac >>
  qpat_x_assum `lookup_callable_function cx.in_deploy _ _ = _` mp_tac >>
  simp[] >> rpt strip_tac >>
  qpat_assum `!sid fn ts mut nr args ds rt b. _`
    (drule_all_then strip_assume_tac) >> first_assum ACCEPT_TAC
QED

val live_module_code_stk =
  PURE_REWRITE_RULE [GSYM FUN_EQ_THM] get_module_code_stk_irrelevant;

Theorem live_storage_observation_frames[local]:
  state_rel_frame ^observation (get_storage_backend cx tr) /\
  state_rel_frame ^observation (write_storage_slot cx tr slot tv v) /\
  state_rel_frame ^observation (extend_storage_array cx tr slot tv vs)
Proof
  simp[observation_result] >> rpt strip_tac >>
  metis_tac[get_storage_backend_state, write_storage_slot_immutables,
            protected_extend_storage_array_immutables]
QED

Theorem live_captured_target_bind[local]:
  state_rel_frame ^observation (eval_target_reference cx target) /\
  (!s pv anc t pl.
    eval_target_reference cx target s = (INL (pv,anc),t) /\
    get_place pv t = (INL pl,t) /\ ^cell s /\ ^cell t ==>
    state_rel_frame ^observation (next pl anc)) ==>
  state_rel_frame ^observation
    (bind (eval_target_reference cx target)
      (UNCURRY (\pv anc. bind (get_place pv) (\pl. next pl anc))))
Proof
  simp[observation_result] >> strip_tac >> rpt gen_tac >>
  Cases_on `eval_target_reference cx target st` >>
  rename1 `eval_target_reference cx target st = (answer,mid)` >>
  reverse (Cases_on `answer`) >> simp[bind_def]
  >- (rpt strip_tac >> gvs[] >> metis_tac[]) >>
  rename1 `eval_target_reference cx target st = (INL capture,mid)` >>
  PairCases_on `capture` >>
  rename1 `eval_target_reference cx target st = (INL (pv,anc),mid)` >>
  simp[UNCURRY, bind_def, AllCaseEqs()] >> rpt strip_tac >>
  imp_res_tac get_place_state >> gvs[] >>
  qpat_assum `!st res st'. eval_target_reference _ _ _ = _ ==> _`
    (drule_all_then assume_tac) >> TRY (first_assum ACCEPT_TAC) >>
  qpat_x_assum `!s pv anc t pl. _`
    (qspecl_then [`st`, `pv`, `anc`, `mid`, `pl`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`mid`, `res`, `st'`] mp_tac) >> simp[]
QED

val observation_net =
  let
    val leaves = [machine_frame_primitives, machine_frame_read_result,
      machine_frame_read_results, machine_frame_reads, machine_frame_select_result,
      machine_frame_extend_place, machine_frame_get_place, machine_frame_read_place,
      machine_frame_place_type_value, machine_frame_new_variable,
      machine_frame_next_gas_reading, machine_frame_precompile_call_success,
      machine_frame_handlers, machine_frame_push_function,
      machine_frame_pop_function, machine_frame_unchanged_reads,
      machine_frame_array_iterator_results, machine_frame_for_index_in_bounds,
      machine_frame_recheck_target_indices, machine_frame_lookup_global]
    fun leaf th = (subst [``machine_frame`` |-> observation] (concl th),
      irule state_rel_frame_machine >> conj_tac
      >- simp[machine_frame_def] >> MATCH_ACCEPT_TAC th)
  in evalWalkLib.walk_net
    (map SPEC_ALL [state_rel_frame_bind_guarded, state_rel_frame_try,
      state_rel_frame_finally, state_rel_frame_finally_unless_halt])
    (map leaf (List.concat (map (CONJUNCTS o SPEC_ALL) leaves)) @
     map (fn th => (concl th, MATCH_ACCEPT_TAC th))
       (CONJUNCTS (SPEC_ALL live_storage_observation_frames))) end;

val live_context_simps = [live_module_code_stk, oneTheory.one,
  ignore_bind_def, FST, SND, pair_case_thm, UNCURRY];
val LIVE_IH = evalWalkLib.IH_TAC {stop = K false,
  normalise = SIMP_RULE bool_ss live_context_simps};
val LIVE_REFERENCE =
  qmatch_goalsub_rename_tac `state_rel_frame _ (eval_target_reference cx target)` >>
  `state_rel_frame ^observation (eval_base_place cx target)` by LIVE_IH >>
  fs[state_rel_frame_def, eval_base_place_reference_bridge];
val LIVE_FORWARD_IH = evalWalkLib.FORWARD_IH_TAC
  {normalise = SIMP_RULE (srw_ss()) live_context_simps};
val live_syntax = [int_calls_expr_def, int_calls_stmt_def, int_calls_iterator_def,
  int_calls_assert_reason_def, int_calls_raise_reason_def, int_calls_atarget_def,
  stmt_writes_ok_def, expr_writes_ok_def, atarget_writes_ok_def,
  GSYM int_calls_exprs_MAP_SND, EVERY_APPEND, EVERY_DEF, SF ETA_ss];
val LIVE_TRANSITIVITY =
  qmatch_goalsub_abbrev_tac `!s t u. R s t /\ R t u ==> R s u` >>
  simp[Abbr `R`];
val LIVE_TARGET =
  conj_tac >- LIVE_IH >> BETA_TAC >> rpt strip_tac >>
  qpat_assum `!cx target s pl t. _ /\ _ /\ _ /\ eval_target_place cx target s = _ /\ _ ==> _`
    (drule_at_then (Pat `eval_target_place _ _ _ = _`) mp_tac) >>
  simp[] >> strip_tac;
val LIVE_STEP = IF (MATCH_MP_TAC observation_target_bind) LIVE_TARGET
  (evalWalkLib.STEP
    {net = observation_net, at = RAND_CONV,
     unfolds = [switch_BoolV_def, ignore_bind_def, check_not_static_def,
       vyperCreateTheory.eval_create_operands_def],
     intros = [LIVE_TRANSITIVITY, CONV_TAC (HO_REWR_CONV FORALL_PROD),
       gen_tac, strip_tac, conj_tac, CONV_TAC (RAND_CONV ETA_CONV)],
     fallbacks = [LIVE_REFERENCE, LIVE_IH, evalWalkLib.NORMALISE_IH_TAC LIVE_IH]});
val LIVE_CASE = evalWalkLib.EVAL_CASE all_tac LIVE_STEP;
Theorem live_observation_extend_array[local]:
  (!v. state_rel_frame ^observation (write_place cx pl v)) ==>
  state_rel_frame ^observation (extend_array_place cx pl value)
Proof
  map_every qid_spec_tac [`value`, `pl`, `cx`] >>
  ho_match_mp_tac extend_array_place_ind >> rpt conj_tac >> rpt strip_tac >>
  simp_tac bool_ss [Once extend_array_place_def, LET_THM] >>
  rpt LIVE_STEP >> first_assum MATCH_ACCEPT_TAC
QED

fun LIVE_CAPTURED_ARRAY mutation =
  let val rule = BETA_RULE (Q.ISPEC
    `\pl ancestors. do
      tv <- eval_expr cx rhs;
      v <- read_result cx tv;
      (if recheck then recheck_target_indices cx ancestors else return ());
      ^mutation cx pl v
    od` (Q.GEN `next` live_captured_target_bind))
  in
    simp_tac bool_ss [Once evaluate_def] >>
    qmatch_goalsub_rename_tac `eval_expr cx rhs` >>
    MATCH_MP_TAC rule >>
    (conj_tac >- LIVE_REFERENCE >> BETA_TAC >> rpt strip_tac) >>
    qmatch_asmsub_rename_tac `eval_target_reference cx target start = (INL (pv,anc),mid)` >>
    qmatch_asmsub_rename_tac `get_place pv mid = (INL pl,mid)` >>
    `eval_target_place cx target start = (INL pl,mid)` by
      simp[Once evaluate_def, bind_def] >>
    qpat_assum `!cx target s pl t. _ /\ _ /\ _ /\ eval_target_place cx target s = _ /\ _ ==> _`
      (drule_at_then (Pat `eval_target_place _ _ _ = _`) mp_tac) >>
    simp[] >> strip_tac >>
    qmatch_goalsub_rename_tac `target_argument_rechecks cx target rhs` >>
    Cases_on `target_argument_rechecks cx target rhs` >> simp[] >> rpt LIVE_STEP
  end;
val LIVE_APPEND = LIVE_CAPTURED_ARRAY ``append_place``;
val LIVE_EXTEND = LIVE_CAPTURED_ARRAY ``extend_array_place`` >>
  MATCH_MP_TAC (BETA_RULE live_observation_extend_array) >>
  first_assum ACCEPT_TAC;

val LIVE_ATOMIC = simp_tac (srw_ss()) [observation_result,
  return_def, raise_def, push_log_def, update_accounts_def,
  update_pending_deletions_def] >> rpt strip_tac >> gvs[] >>
  metis_tac[eval_ext_call_preserves_non_accounts, eval_raw_call_preserves_non_accounts,
    eval_send_preserves_non_accounts, eval_create_preserves_scopes_immutables,
    transfer_value_immutables];
val LIVE_CUSTOM = LIVE_CASE >>
  qmatch_goalsub_rename_tac `eval_exprs cx ordered` >>
  drule order_custom_error_args_perm >> strip_tac >>
  `EVERY P (int_calls_exprs ordered)` by
    (simp[every_calls_exprs] >>
     qpat_x_assum `EVERY P (int_calls_exprs (custom_error_exprs _))` mp_tac >>
     simp[every_calls_exprs] >> metis_tac[PERM_EVERY]) >>
  `EVERY (expr_writes_ok G) ordered` by metis_tac[PERM_EVERY] >> LIVE_IH;
val LIVE_SIMPLE = LIVE_CASE >>
  (first_assum ACCEPT_TAC ORELSE simp[observation_result, return_def, raise_def]);
fun LIVE_EXPR_CHUNK (g as (_,w)) =
  case strip_comb (rand w) of
    (head,[_,chunk]) =>
      if aconv head ``eval_exprs`` then
        (`EVERY P (int_calls_exprs ^chunk) /\ EVERY (expr_writes_ok G) ^chunk` by
           (fs[every_calls_exprs] >> conj_tac >>
            rpt (FIRST [irule EVERY_TAKE, irule EVERY_DROP]) >> first_assum ACCEPT_TAC) >>
         LIVE_IH) g
      else LIVE_ATOMIC g
  | _ => LIVE_ATOMIC g;

val mutual_frames = ``
  (!cx s. ^code cx /\ EVERY P (int_calls_stmt s) /\ stmt_writes_ok G s ==>
     state_rel_frame ^observation (eval_stmt cx s)) /\
  (!cx ss. ^code cx /\ EVERY P (int_calls_stmts ss) /\ stmts_writes_ok G ss ==>
     state_rel_frame ^observation (eval_stmts cx ss)) /\
  (!cx it. ^code cx /\ EVERY P (int_calls_iterator it) /\ ^iterator_writes it ==>
     state_rel_frame ^observation (eval_iterator cx it)) /\
  (!cx tyv nm bod cur vs. ^code cx /\ EVERY P (int_calls_stmts bod) /\
                     stmts_writes_ok G bod ==>
     state_rel_frame ^observation (eval_for cx tyv nm bod cur vs)) /\
  (!cx e. ^code cx /\ EVERY P (int_calls_expr e) /\ expr_writes_ok G e ==>
     state_rel_frame ^observation (eval_expr cx e)) /\
  (!cx es. ^code cx /\ EVERY P (int_calls_exprs es) /\ EVERY (expr_writes_ok G) es ==>
     state_rel_frame ^observation (eval_exprs cx es)) /\
  (!cx t. ^code cx /\ EVERY P (int_calls_target t) /\ target_writes_ok G t ==>
     state_rel_frame ^observation (eval_base_place cx t)) /\
  (!cx t. ^code cx /\ EVERY P (int_calls_target t) /\ target_writes_ok G t ==>
     state_rel_frame ^observation (eval_target_place cx t)) /\
  (!cx g v. ^code cx /\ EVERY P (int_calls_atarget g) /\ atarget_writes_ok G g ==>
     state_rel_frame ^observation (assign_tuple_targets cx g v)) /\
  (!cx gs vs. ^code cx /\ EVERY P (int_calls_atargets gs) /\
              EVERY (atarget_writes_ok G) gs ==>
     state_rel_frame ^observation (assign_tuple_target_list cx gs vs))``;

Theorem live_guarded_observation_mutual_code:
  ^live_callables /\ ^code_mutations addr ==> ^mutual_frames
Proof
  BETA_TAC >> strip_tac >> ho_match_mp_tac evaluate_ind >>
  rpt conj_tac >> rpt gen_tac >>
  simp_tac (srw_ss()) live_syntax >> rpt strip_tac >>
  all_tac
  >~ [`eval_expr _ (Call _ (IntCall abstract _) _ _)`] >- suspend "intcall"
  >~ [`eval_expr _ (Builtin _ _ _)`] >- suspend "builtin"
  >~ [`eval_expr _ (Call _ (CreateTarget _ _ _ _) _ _)`] >- suspend "create"
  >~ [`eval_expr _ (Call _ RawLog _ _)`] >- suspend "rawlog"
  >~ [`eval_stmt _ (Raise (RaiseCustomError _))`] >- LIVE_CUSTOM
  >~ [`eval_stmt _ (Assert _ (AssertCustomError _))`] >- LIVE_CUSTOM
  >~ [`eval_expr _ (StructLit _ _ _)`] >- (fs[SF ETA_ss] >> LIVE_SIMPLE)
  >~ [`eval_expr _ (TypeBuiltin _ _ _ _)`] >- (fs[SF ETA_ss] >> LIVE_SIMPLE)
  >~ [`eval_stmt _ (For _ _ _ _ _)`] >- (LIVE_SIMPLE >> gvs[] >>
      rewrite_tac[GSYM observation_result] >> first_assum (drule_all_then ACCEPT_TAC))
  >~ [`eval_for _ _ _ _ _ (_::_)`] >-
    (LIVE_SIMPLE >> gvs[] >>
     rewrite_tac[GSYM observation_result] >> first_assum (drule_all_then ACCEPT_TAC))
  >~ [`eval_stmt _ (Log _ _)`] >- (LIVE_CASE >> LIVE_ATOMIC)
  >~ [`eval_stmt _ (Append _ _)`] >- LIVE_APPEND
  >~ [`eval_stmt _ (Extend _ _)`] >- LIVE_EXTEND
  >~ [`eval_base_place _ (NameTarget _)`]
  >- (simp_tac bool_ss [Once eval_base_place_eqs] >> rpt LIVE_STEP)
  >~ [`eval_base_place _ (TopLevelNameTarget _)`]
  >- (simp_tac bool_ss [Once eval_base_place_eqs] >> rpt LIVE_STEP)
  >~ [`eval_base_place _ (AttributeTarget _ _)`]
  >- (simp_tac bool_ss [Once eval_base_place_eqs] >> rpt LIVE_STEP)
  >~ [`eval_base_place _ (SubscriptTarget _ _)`]
  >- (simp_tac bool_ss [Once eval_base_place_def] >> LIVE_SIMPLE)
  >~ [`eval_expr _ (Call _ (Send _) _ _)`] >- (LIVE_CASE >> LIVE_ATOMIC)
  >~ [`eval_expr _ (Call _ (ExtCall _ _ _ _) _ _)`] >- (LIVE_CASE >> LIVE_EXPR_CHUNK)
  >~ [`eval_expr _ (Call _ (RawCallTarget _) _ _)`] >- (LIVE_CASE >> LIVE_ATOMIC)
  >~ [`eval_expr _ (Call _ (RawCallCalldataTarget _) _ _)`] >- (LIVE_CASE >> LIVE_ATOMIC)
  >~ [`eval_expr _ (Call _ SelfDestructTarget _ _)`] >- (LIVE_CASE >> LIVE_ATOMIC) >>
  LIVE_SIMPLE
QED

Resume live_guarded_observation_mutual_code[builtin]:
  LIVE_CASE
  >- (gvs[type_check_def, assert_def, check_def, return_def, raise_def] >>
      Cases_on `es` >> gvs[builtin_args_length_ok_def, int_calls_expr_def,
                            EVERY_APPEND]) >>
  gvs[type_check_def, assert_def, check_def, return_def, raise_def,
      code_slice_source_SOME, expr_writes_ok_def, int_calls_expr_def, EVERY_APPEND,
      DISJ_IMP_THM, FORALL_AND_THM, AllCaseEqs()] >> LIVE_IH
QED

Resume live_guarded_observation_mutual_code[create]:
  LIVE_CASE >>
  all_tac >>~- ([`state_rel_frame _ (eval_create _ _ _ _ _ _ _)`], LIVE_ATOMIC) >>
  rename1 `state_rel_frame _ (eval_exprs cx (create_operand_order kind has_salt es))` >>
  `EVERY P (int_calls_exprs (create_operand_order kind has_salt es)) /\
   EVERY (expr_writes_ok G) (create_operand_order kind has_salt es)` by
    (simp[every_calls_exprs] >> fs[every_calls_exprs] >>
     Cases_on `kind` >> Cases_on `es` >>
     gvs[vyperCreateTheory.create_operand_order_def, EVERY_TAKE, EVERY_DROP] >>
     rename1 `EVERY _ rest` >> Cases_on `rest` >>
     gvs[vyperCreateTheory.create_operand_order_def, EVERY_TAKE, EVERY_DROP]) >>
  LIVE_IH
QED

Resume live_guarded_observation_mutual_code[rawlog]:
  simp_tac bool_ss [Once evaluate_def] >>
  MATCH_MP_TAC state_rel_frame_bind_guarded >> conj_tac >- LIVE_TRANSITIVITY >>
  conj_tac >- LIVE_IH >> rpt gen_tac >> strip_tac >>
  simp[observation_result, bind_def, ignore_bind_def, type_check_def,
       assert_def, check_def, return_def, raise_def, lift_option_type_def,
       check_not_static_def, push_log_def, AllCaseEqs()] >>
  rpt strip_tac >>
  Cases_on `dest_ArrayV (HD v)` >> gvs[return_def, raise_def] >>
  Cases_on `dest_BytesV (EL 1 v)` >> gvs[return_def, raise_def] >> fs[]
QED

Resume live_guarded_observation_mutual_code[intcall]:
  simp_tac bool_ss [Once evaluate_def] >>
  ntac 25 LIVE_STEP >> rpt gen_tac >> strip_tac >>
  simp_tac bool_ss [LET_THM, FST, SND] >>
  rename1 `INL (imut,inr,iargs,idflts,iretty,ibody)` >>
  drule_all_then strip_assume_tac (BETA_RULE live_callable_guards) >>
  `!n. EVERY (expr_writes_ok G) (DROP n idflts) /\
       EVERY P (int_calls_exprs (DROP n idflts))` by
    fs[every_calls_exprs, EVERY_DROP] >>
  ntac 5 LIVE_STEP >> strip_tac >> LIVE_STEP >>
  LIVE_STEP >- LIVE_TRANSITIVITY
  >- (gvs[type_check_def, assert_def, return_def, raise_def] >> LIVE_IH) >>
  ntac 18 LIVE_STEP
  >- (rpt strip_tac >>
      gvs[live_module_code_stk, lift_option_type_INL_eq,
          type_check_def, assert_def, return_def, raise_def] >> LIVE_FORWARD_IH) >>
  rpt (CHANGED_TAC LIVE_STEP) >>
  simp_tac bool_ss [lock_if_nr_def, unlock_if_nr_def]
  >- (POP_ASSUM_LIST (K all_tac) >>
      rewrite_tac[observation_result] >> rpt gen_tac >> strip_tac >>
      Cases_on `inr` >> Cases_on `cx.nonreentrant_slot` >>
      gvs[return_def, raise_def] >>
      rename1 `acquire_nonreentrant_lock _ slot _` >>
      Cases_on `acquire_nonreentrant_lock cx.txn.target slot
        (is_view_mut imut \/ cx.txn.is_static) st` >>
      drule acquire_nonreentrant_lock_immutables >>
      Cases_on `imut = View \/ imut = Pure` >>
      gvs[is_view_mut_def, ignore_bind_def, bind_def, check_not_static_def,
          type_check_def, assert_def, check_def, return_def, raise_def,
          AllCaseEqs()] >> strip_tac >> simp[])
  >~ [`state_rel_frame _ (eval_stmts _ _)`]
  >- (qmatch_asmsub_rename_tac `push_function (sid,fn) env cx ps = (INL cxf,pt)` >>
      `cxf = cx with stk updated_by CONS (sid,fn)` by
        (qpat_x_assum `push_function _ _ _ _ = _` mp_tac >> simp[push_function_def, return_def]) >>
      gvs[live_module_code_stk] >> LIVE_FORWARD_IH) >>
  POP_ASSUM_LIST (K all_tac) >>
  simp[observation_result] >> rpt gen_tac >> strip_tac >>
  Cases_on `inr /\ imut <> View /\ imut <> Pure` >>
  Cases_on `cx.nonreentrant_slot` >> gvs[return_def] >>
  drule release_nonreentrant_lock_immutables >> simp[]
QED

Finalise live_guarded_observation_mutual_code[local]

Theorem live_guarded_observation_mutual[local]:
  ^live_callables /\ ^mutations addr ==>
  (!cx s. ^code cx /\ EVERY P (int_calls_stmt s) /\ stmt_writes_ok G s ==>
     state_rel_frame ^observation (eval_stmt cx s)) /\
  (!cx ss. ^code cx /\ EVERY P (int_calls_stmts ss) /\ stmts_writes_ok G ss ==>
     state_rel_frame ^observation (eval_stmts cx ss)) /\
  (!cx it. ^code cx /\ EVERY P (int_calls_iterator it) /\ ^iterator_writes it ==>
     state_rel_frame ^observation (eval_iterator cx it)) /\
  (!cx tyv nm bod cur vs. ^code cx /\ EVERY P (int_calls_stmts bod) /\
                     stmts_writes_ok G bod ==>
     state_rel_frame ^observation (eval_for cx tyv nm bod cur vs)) /\
  (!cx e. ^code cx /\ EVERY P (int_calls_expr e) /\ expr_writes_ok G e ==>
     state_rel_frame ^observation (eval_expr cx e)) /\
  (!cx es. ^code cx /\ EVERY P (int_calls_exprs es) /\ EVERY (expr_writes_ok G) es ==>
     state_rel_frame ^observation (eval_exprs cx es)) /\
  (!cx t. ^code cx /\ EVERY P (int_calls_target t) /\ target_writes_ok G t ==>
     state_rel_frame ^observation (eval_base_place cx t)) /\
  (!cx t. ^code cx /\ EVERY P (int_calls_target t) /\ target_writes_ok G t ==>
     state_rel_frame ^observation (eval_target_place cx t)) /\
  (!cx g v. ^code cx /\ EVERY P (int_calls_atarget g) /\ atarget_writes_ok G g ==>
     state_rel_frame ^observation (assign_tuple_targets cx g v)) /\
  (!cx gs vs. ^code cx /\ EVERY P (int_calls_atargets gs) /\
              EVERY (atarget_writes_ok G) gs ==>
     state_rel_frame ^observation (assign_tuple_target_list cx gs vs))
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE live_guarded_observation_mutual_code) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
    rpt gen_tac >> strip_tac >>
    qpat_assum `!cx target s pl t. _ ==> _` (drule_all_then ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

val list_frames = ``
  (!cx es. ^code cx /\ EVERY P (int_calls_exprs es) /\ EVERY (expr_writes_ok G) es ==>
     state_rel_frame ^observation (eval_exprs cx es)) /\
  (!cx ss. ^code cx /\ EVERY P (int_calls_stmts ss) /\ stmts_writes_ok G ss ==>
     state_rel_frame ^observation (eval_stmts cx ss))``;

fun LIVE_LIST_FRAMES th =
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE th) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> conj_tac >> first_assum ACCEPT_TAC;

Theorem live_guarded_list_observation_frames_code:
  ^live_callables /\ ^code_mutations addr ==> ^list_frames
Proof
  LIVE_LIST_FRAMES live_guarded_observation_mutual_code
QED

Theorem live_guarded_list_observation_frames:
  ^live_callables /\ ^mutations addr ==>
  (!cx es. ^code cx /\ EVERY P (int_calls_exprs es) /\ EVERY (expr_writes_ok G) es ==>
     state_rel_frame ^observation (eval_exprs cx es)) /\
  (!cx ss. ^code cx /\ EVERY P (int_calls_stmts ss) /\ stmts_writes_ok G ss ==>
     state_rel_frame ^observation (eval_stmts cx ss))
Proof
  LIVE_LIST_FRAMES live_guarded_observation_mutual
QED
