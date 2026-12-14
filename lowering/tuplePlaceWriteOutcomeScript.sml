(* Exhaustive write coverage at the actual pointer endpoint. *)
Theory tuplePlaceWriteOutcome
Ancestors
  tuplePlaceSourceHead stmtSimAugAssignPlaceMemory bodyAugPlaceTarget
  vyperInterpreter vyperPlaceResultTyping vyperLocalAccessFrame vyperLookup
  vyperState vyperPlaceWriteSoundness vyperTypeExprSoundness vyperStorageBackend
  vyperTyping exprLoweringProps compileEnv loweringStateRelDefs

Triviality extend_place_current_memory:
  extend_place cx pv sb s = (INL (PlaceR (MemoryPlace id path)),t) ==>
  ?entry v. lookup_scopes id t.scopes = SOME entry /\
    evaluate_subscripts entry.type entry.value path = INL v
Proof
  strip_tac >> drule_then strip_assume_tac extend_place_memory_origin >> gvs[] >>
  qpat_x_assum `extend_place _ _ _ _ = _` mp_tac >>
  simp[extend_place_def, place_type_value_def, read_place_def, get_scopes_def,
       bind_def, ignore_bind_def, lift_option_type_def, lift_sum_def,
       return_def, raise_def, extend_memory_place_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >> Cases_on `lookup_scopes id s.scopes` >>
  gvs[return_def, raise_def] >>
  rename1 `lookup_scopes id s.scopes = SOME entry` >>
  Cases_on `subscripts_type entry.type path0` >> gvs[return_def, raise_def] >>
  rename1 `subscripts_type entry.type path0 = SOME tv` >>
  Cases_on `evaluate_subscripts entry.type entry.value path0` >>
  gvs[return_def, raise_def] >>
  rename1 `evaluate_subscripts entry.type entry.value path0 = INL v` >>
  Cases_on `evaluate_subscripts tv v [sb]` >> gvs[return_def, raise_def] >>
  drule_all evaluate_subscripts_append >> disch_then (qspec_then `[sb]` mp_tac) >>
  simp[]
QED

Triviality eval_target_place_current_memory:
  eval_target_place cx bt s = (INL (MemoryPlace id path),t) ==>
  ?entry v. lookup_scopes id t.scopes = SOME entry /\
    evaluate_subscripts entry.type entry.value path = INL v
Proof
  strip_tac >> drule_then assume_tac tuple_place_target_base_inversion >>
  Cases_on `bt` >> gvs[eval_base_place_eqs]
  >- (gvs[get_scopes_def, bind_def, ignore_bind_def, type_check_def, assert_def,
          return_def, raise_def, AllCaseEqs(), evaluate_subscripts_def] >>
      metis_tac[optionTheory.IS_SOME_EXISTS])
  >- (PairCases_on `p` >> gvs[eval_base_place_eqs] >>
      metis_tac[lookup_global_not_memory]) >>
  gvs[bind_def, AllCaseEqs()] >> metis_tac[extend_place_current_memory]
QED

Theorem tuple_place_memory_write_from_target:
  eval_target_place cx bt start = (INL (MemoryPlace id path),es) /\
  write_place cx (MemoryPlace id path) v es = (res,ff) /\
  no_type_error_result res ==> res = INL ()
Proof
  strip_tac >> drule_then strip_assume_tac eval_target_place_current_memory >>
  qpat_x_assum `write_place _ _ _ _ = _` mp_tac >>
  simp[write_place_def, get_scopes_def, bind_def, ignore_bind_def,
       lift_option_type_def, type_check_def, assert_def, lift_sum_def,
       set_scopes_def, return_def, raise_def, AllCaseEqs()] >>
  Cases_on `find_containing_scope id es.scopes` >>
  gvs[return_def, raise_def, no_type_error_result_def] >>
  rename1 `SOME fc` >> PairCases_on `fc` >>
  `fc2 = entry` by metis_tac[vyperLookupTheory.find_containing_scope_lookup,
                             optionTheory.SOME_11] >>
  Cases_on `entry.assignable` >>
  gvs[assert_def, bind_def, ignore_bind_def, return_def, raise_def, set_scopes_def,
      replace_memory_entry_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[no_type_error_result_def] >>
  Cases_on `assign_subscripts entry.type entry.value path (Replace v)` >>
  gvs[return_def, raise_def] >>
  drule_all aug_place_replace_read_error >> gvs[]
QED

Theorem tuple_place_source_write_outcome:
  target_pre cenv cx env bt es /\ well_typed_target env bt ty /\
  call_evaluation_safe cx (int_calls_target bt) /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ value_has_type tv v /\
  ~immutable_root cx bt /\ eval_target_place cx bt es = (INL p,ee) /\
  stmt_state_rel H ctx func cenv cx ee s /\
  write_place cx p v ee = (res,ff) ==>
  res = INL () \/
  (?tr slot tv. p = StoragePlace tr slot tv /\ cx.txn.is_static /\
    res = INR (Error (RuntimeError "write in static context")) /\ ff = ee)
Proof
  strip_tac >> drule_all tuple_place_source_target_endpoint >> strip_tac >>
  `state_well_typed ee` by fs[exprSimHypsDefsTheory.expr_sim_inv_def] >>
  drule_all write_place_no_type_error >> strip_tac >>
  Cases_on `p`
  >- (Cases_on `cx.txn.is_static` >>
      gvs[write_place_def, write_storage_slot_eq, AllCaseEqs(),
          no_type_error_result_def])
  >- metis_tac[tuple_place_memory_write_from_target]
  >> drule tuple_place_target_base_inversion >> strip_tac >>
  drule aug_place_base_immutable_origin >> simp[]
QED
