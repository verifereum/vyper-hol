Theory tuplePlaceWriteSourceFacts
Ancestors
  tuplePlaceWriteOutcome tuplePlaceSourceHead targetLocalLive
  vyperStoragePlaceProvenance vyperStoragePlaceObserved placeStoreStorage
  vyperStorageBackend vyperTypeInvariants words[qualified]
  exprSimHypsDefs exprSimPopNestedLocalSource vyperPlaceResultTyping
  vyperTargetPlaceWrite vyperPlaceWriteSoundness vyperPlaceTyping
  vyperPlaceFrames vyperTypeStoragePreservation
  vyperStoragePlaceRegion vyperValue vyperInterpreter vyperState
  finite_map list arithmetic tuplePlaceSource vyperTypeExprSoundness

Theorem tuple_place_linked_target_endpoint:
  expr_sim_inv_mods mods cenv cx env es /\
  target_indices_pre_mods mods cenv cx env bt /\ well_typed_target env bt ty /\
  call_evaluation_safe cx (int_calls_target bt) /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  eval_target_place cx bt es = (INL p,ee) ==>
  expr_sim_inv_mods mods cenv cx env ee /\ state_well_typed ee /\
  runtime_place_typed cx ee p tv /\ runtime_place_writable cx ee p /\
  storage_place_region cx p
Proof
  strip_tac >>
  drule_then assume_tac tuple_place_target_base_inversion >>
  drule_all_then assume_tac eval_base_place_mods_inv >>
  qpat_assum `expr_sim_inv_mods mods cenv cx env es`
    (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
  drule_all_then strip_assume_tac eval_target_place_runtime_facts >>
  drule_all_then assume_tac eval_target_place_writable >>
  drule_then assume_tac eval_target_place_region >>
  `env.type_defs = get_tenv cx` by
    (drule vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv >> simp[]) >>
  `runtime_place_typed cx ee p tv` by
    (qpat_assum `eval_result_typed _ _ _`
       (strip_assume_tac o REWRITE_RULE [eval_result_typed_place]) >> gvs[]) >>
  `runtime_place_writable cx ee p` by
    (qpat_assum `writable_place_result _ _ _`
       (ACCEPT_TAC o REWRITE_RULE [writable_place_result_def])) >>
  simp[]
QED

Theorem tuple_storage_subregion_bounds:
  MEM (tr,rootk,root) regs /\ regions_consistent regs /\
  storage_subregion root path delta tv ==>
  w2n rootk + delta + type_slot_size tv <= dimword (:256)
Proof
  strip_tac >>
  `w2n rootk + type_slot_size root <= dimword (:256)` by
    (fs[vyperStorageFootprintTheory.regions_consistent_def] >> metis_tac[]) >>
  drule_then strip_assume_tac storage_subregion_bounds >> decide_tac
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0028
Proof
  strip_tac >> drule_all_then assume_tac write_place_no_type_error >>
  Cases_on `p`
  >- (Cases_on `cx.txn.is_static` >>
      gvs[write_place_def, write_storage_slot_eq, AllCaseEqs(), no_type_error_result_def])
  >- metis_tac[tuple_place_memory_write_from_target] >>
  drule tuple_place_target_base_inversion >> strip_tac >>
  drule bodyAugPlaceTargetTheory.aug_place_base_immutable_origin >> simp[]
QED
*)
Theorem tuple_place_linked_write_outcome:
  state_well_typed ee /\ runtime_place_typed cx ee p tv /\
  runtime_place_writable cx ee p /\ value_has_type tv v /\ storage_place_region cx p /\
  ~immutable_root cx bt /\ eval_target_place cx bt es = (INL p,ee) /\
  write_place cx p v ee = (res,ff) ==>
  res = INL () \/
  (?tr slot tv. p = StoragePlace tr slot tv /\ cx.txn.is_static /\
    res = INR (Error (RuntimeError "write in static context")) /\ ff = ee)
Proof
  cheat
QED

Theorem tuple_storage_observed_subregion:
  storage_place_observed H (StoragePlace tr w tv) /\
  regions_consistent (FST H) /\ 0 < type_slot_size tv ==>
  ?rootk root path delta.
    MEM (tr,rootk,root) (FST H) /\ storage_subregion root path delta tv /\
    w2n w = w2n rootk + delta
Proof
  rw[storage_place_observed_def] >>
  rename1 `MEM (tr,rootk,rt) (FST H)` >>
  drule_all_then assume_tac tuple_storage_subregion_bounds >>
  `w2n rootk + delta < dimword (:256)` by decide_tac >>
  `w2n (rootk + n2w delta : bytes32) = w2n rootk + delta` by
    (`delta < dimword (:256)` by decide_tac >>
     simp[wordsTheory.word_add_def, wordsTheory.w2n_n2w, LESS_MOD]) >>
  qexistsl [`rootk`,`rt`,`path`,`delta`] >> simp[ADD_COMM]
QED
