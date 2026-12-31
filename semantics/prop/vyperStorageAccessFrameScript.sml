(*
 * What expr_accesses says about the running contract's storage at run
 * time: an expression with no risky call (no external call, send, raw_call,
 * create or call-family builtin, in it or in an internal function it
 * reaches) writes storage only inside the declared regions of variables
 * its accesses write, and the transient nonreentrant lock slot.
 *
 * The regions are those of the writes the evaluation made: a finite list
 * ws of declared regions (a variable, or a hashmap leaf at the keys
 * written), never every key of a written hashmap.  A slot outside all of
 * them, and not the lock, holds what it held before.
 *
 * The function premise ties the accesses analysis to the code that runs:
 * an internal call the expression reaches is looked up in mods, and the
 * function the evaluator calls is the one function_accesses reads (or the
 * empty constructor lookup_function synthesizes).
 *
 * TOP-LEVEL:
 *   eval_expr_unwritten_storage
 *)

Theory vyperStorageAccessFrame
Ancestors
  vyperSubscriptOverlap vyperInterpreter vyperState vyperContext
  vyperStorageBackend vyperStorageLayoutSafety
  vyperStoragePlaceRegion vyperEncodeDecode vyperStoragePlaceProvenance
  vyperMisc words list arithmetic option vyperValue
  vyperStatePreservation
  vyperTypeInvariants vyperTypeCallStackSoundness vyperTypeEvalSoundness
  vyperTypeCallGraphSoundness vyperTypeCallGraph relation pred_set alist
  vyperTypeEvalCaseProofs vyperTypeEvalProofs

(* simp in this file stops at condition depth 2, which keeps its proofs fast.
   A proof that needs deeper conditions must raise the depth locally. *)
val _ = BasicProvers.temp_setsimpset
  (simpLib.set_cond_depth 2 (BasicProvers.srw_ss()));

(* Why it holds (a reader may ignore this): inside an expression only
   Pop writes storage directly; in a reached internal callee Assign,
   AugAssign, Append and Pop do, each through a StoragePlace resolved from a
   target rooted at TopLevelNameTarget (mid,n), whose accesses_target emits
   WriteAcc (StateRef (mid,n)) (eval_target_place_region in
   vyperStoragePlaceProvenance gives the declared region).  Typed values
   keep encode writes inside the region (encode_writes_bounded,
   storage_subregion_bounds; append_place checks len < capacity).  The lock
   is the only other storage write (lock_if_nr/unlock_if_nr, transient).
   External calls, creates, sends and raw calls are RiskyAcc.  A callee's
   own accesses are in expr_accesses via reached_functions, and the glue
   premise makes the evaluator's callee the function function_accesses
   read; nested callees are reached too (contract_call_edges_function,
   MEM_reachable_nodes_NRC in vyperTypeCallGraphSoundness).  The
   evaluate_read_only induction in vyperReadOnlyEval has the same shape
   (statements, loops and calls included). *)

(* Word-address formulation: no numeric non-wrapping premise is needed. *)
Theorem apply_writes_word_frame:
  !writes (base:bytes32) storage k.
    (!off. MEM off (MAP FST writes) ==> k <> base + n2w off) ==>
    lookup_storage k (apply_writes base writes storage) =
    lookup_storage k storage
Proof
  rpt strip_tac >> rename1 `apply_writes root_slot writes storage` >>
  qspecl_then [`writes`, `w2n root_slot`, `storage`, `w2n (k - root_slot)`]
    mp_tac vyperEncodeDecodeTheory.apply_writes_lookup_miss_num >>
  pure_rewrite_tac[GSYM wordsTheory.word_add_n2w, wordsTheory.n2w_w2n,
                   GSYM wordsTheory.WORD_ADD_SUB_ASSOC,
                   wordsTheory.WORD_ADD_SUB2] >>
  metis_tac[]
QED

Theorem typed_write_storage_word_frame:
  value_has_type tv v /\
  write_storage_slot cx b slot tv v st = (res,st') /\
  (tr <> b \/ (!i. i < type_slot_size tv ==> k <> slot + n2w i)) ==>
  lookup_storage k (get_storage cx st' tr) =
  lookup_storage k (get_storage cx st tr)
Proof
  simp[write_storage_slot_eq, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  Cases_on `tr = b`
  >- (gvs[get_storage_after_set] >> irule apply_writes_word_frame >>
      rpt strip_tac >>
      drule_all (cj 1 vyperEncodeDecodeTheory.encode_writes_bounded) >>
      metis_tac[]) >>
  simp[get_storage_after_set_other]
QED

Theorem storage_subregion_word_exclusion:
  storage_subregion root path delta leaf /\
  (!i. i < type_slot_size root ==> k <> slot + n2w i) ==>
  !i. i < type_slot_size leaf ==> k <> (slot + n2w delta) + n2w i
Proof
  strip_tac >> drule vyperStoragePlaceRegionTheory.storage_subregion_bounds >>
  strip_tac >> rpt strip_tac >>
  `delta + i < type_slot_size root` by decide_tac >>
  first_x_assum (qspec_then `delta + i` mp_tac) >>
  simp[GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem typed_subregion_write_word_frame:
  storage_subregion root path delta leaf /\ value_has_type leaf v /\
  write_storage_slot cx b (slot + n2w delta) leaf v st = (res,st') /\
  (tr <> b \/ (!i. i < type_slot_size root ==> k <> slot + n2w i)) ==>
  lookup_storage k (get_storage cx st' tr) =
  lookup_storage k (get_storage cx st tr)
Proof
  strip_tac >> irule typed_write_storage_word_frame >>
  goal_assum (drule_at Any) >> simp[] >>
  metis_tac[storage_subregion_word_exclusion]
QED

Theorem declared_region_frame_append:
  (!tr k.
    (!mid n subs slot tv i.
       MEM (mid,n,subs) ws1 /\
       declared_storage_region cx mid n subs = SOME (tr,slot,tv) /\
       i < type_slot_size tv ==> k <> slot + n2w i) /\
    (tr ==> !lock. cx.nonreentrant_slot = SOME lock ==> k <> n2w lock) ==>
    lookup_storage k (get_storage cx st1 tr) = lookup_storage k (get_storage cx st0 tr)) /\
  (!tr k.
    (!mid n subs slot tv i.
       MEM (mid,n,subs) ws2 /\
       declared_storage_region cx mid n subs = SOME (tr,slot,tv) /\
       i < type_slot_size tv ==> k <> slot + n2w i) /\
    (tr ==> !lock. cx.nonreentrant_slot = SOME lock ==> k <> n2w lock) ==>
    lookup_storage k (get_storage cx st2 tr) = lookup_storage k (get_storage cx st1 tr)) ==>
  !tr k.
    (!mid n subs slot tv i.
       MEM (mid,n,subs) (ws1 ++ ws2) /\
       declared_storage_region cx mid n subs = SOME (tr,slot,tv) /\
       i < type_slot_size tv ==> k <> slot + n2w i) /\
    (tr ==> !lock. cx.nonreentrant_slot = SOME lock ==> k <> n2w lock) ==>
    lookup_storage k (get_storage cx st2 tr) = lookup_storage k (get_storage cx st0 tr)
Proof
  simp[listTheory.MEM_APPEND] >> rpt strip_tac >>
  `lookup_storage k (get_storage cx st1 tr) =
   lookup_storage k (get_storage cx st0 tr)` by
    (first_x_assum (qspecl_then [`tr`,`k`] irule) >>
     simp[] >> rpt strip_tac >> metis_tac[]) >>
  `lookup_storage k (get_storage cx st2 tr) =
   lookup_storage k (get_storage cx st1 tr)` by
    (first_x_assum (qspecl_then [`tr`,`k`] irule) >>
     simp[] >> rpt strip_tac >> metis_tac[]) >>
  simp[]
QED

Theorem storage_pop_word_frame:
  pop_place cx (StoragePlace b slot (ArrayTV tv (Dynamic n))) st = (res,st') /\
  (tr <> b \/ k <> slot) ==>
  lookup_storage k (get_storage cx st' tr) =
  lookup_storage k (get_storage cx st tr)
Proof
  simp[pop_place_def, get_storage_backend_eq, bind_def, ignore_bind_def,
       check_def, assert_def, return_def, raise_def, write_storage_slot_eq,
       vyperStorageTheory.encode_value_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> Cases_on `tr = b`
  >- (gvs[get_storage_after_set] >> irule apply_writes_word_frame >>
      simp[wordsTheory.WORD_ADD_0]) >>
  simp[get_storage_after_set_other]
QED

Theorem storage_append_word_frame:
  value_has_type tv v /\
  append_place cx (StoragePlace b slot (ArrayTV tv (Dynamic n))) v st = (res,st') /\
  (tr <> b \/
   (!i. i < type_slot_size (ArrayTV tv (Dynamic n)) ==> k <> slot + n2w i)) ==>
  lookup_storage k (get_storage cx st' tr) =
  lookup_storage k (get_storage cx st tr)
Proof
  simp[append_place_def, get_storage_backend_eq, bind_def, ignore_bind_def,
       check_def, assert_def, return_def, raise_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  qmatch_assum_abbrev_tac `write_storage_slot cx b elem_slot tv v st = (wr,mid)` >>
  `lookup_storage k (get_storage cx mid tr) =
   lookup_storage k (get_storage cx st tr)` by
    (`storage_subregion (ArrayTV tv (Dynamic n))
        [ValueSubscript (IntV (&(w2n (lookup_storage slot (get_storage cx st b)))))]
        (type_slot_size tv * w2n (lookup_storage slot (get_storage cx st b)) + 1) tv`
       by simp[storage_subregion_def] >>
     irule typed_subregion_write_word_frame >>
     goal_assum (drule_at Any) >>
     simp[Abbr `elem_slot`] >> metis_tac[]) >>
  `lookup_storage k (get_storage cx st' tr) =
   lookup_storage k (get_storage cx mid tr)` by
    (qpat_x_assum `lookup_storage k (get_storage cx mid tr) = _` kall_tac >>
     qpat_x_assum `write_storage_slot cx b slot _ _ mid = _` mp_tac >>
     simp[write_storage_slot_eq, vyperStorageTheory.encode_value_def,
          AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
     Cases_on `tr = b`
     >- (gvs[get_storage_after_set] >> irule apply_writes_word_frame >>
         simp[wordsTheory.WORD_ADD_0] >>
         first_x_assum (qspec_then `0` mp_tac) >>
         simp[vyperValueTheory.type_slot_size_def, wordsTheory.WORD_ADD_0]) >>
     simp[get_storage_after_set_other]) >>
  simp[]
QED

(* Every executed element write is bounded, even if a later write fails. *)
Theorem storage_extend_array_word_frame[local]:
  !vs j st res st'.
    EVERY (value_has_type tv) vs /\ j + LENGTH vs <= n /\
    extend_storage_array cx b (slot + n2w (1 + j * type_slot_size tv)) tv vs st =
      (res,st') /\
    (tr <> b \/
     (!i. i < type_slot_size (ArrayTV tv (Dynamic n)) ==> k <> slot + n2w i)) ==>
    lookup_storage k (get_storage cx st' tr) =
    lookup_storage k (get_storage cx st tr)
Proof
  Induct >- simp[extend_storage_array_def, return_def] >>
  simp[EVERY_DEF, LENGTH] >> rpt strip_tac >>
  `j < n` by decide_tac >>
  `storage_subregion (ArrayTV tv (Dynamic n)) [ValueSubscript (IntV (&j))]
      (1 + j * type_slot_size tv) tv` by simp[storage_subregion_def] >>
  qmatch_asmsub_abbrev_tac `extend_storage_array cx b elem_slot tv (h::vs) st` >>
  Cases_on `write_storage_slot cx b elem_slot tv h st` >>
  rename1 `write_storage_slot _ _ _ _ _ _ = (wr,mid)` >>
  `lookup_storage k (get_storage cx mid tr) =
   lookup_storage k (get_storage cx st tr)` by
    (qpat_x_assum `write_storage_slot _ _ _ _ _ _ = _` mp_tac >>
     simp[Abbr `elem_slot`] >> strip_tac >>
     irule typed_subregion_write_word_frame >>
     goal_assum (drule_at Any) >> metis_tac[ADD_COMM]) >>
  Cases_on `wr` >> gvs[extend_storage_array_def, oneTheory.one] >>
  `elem_slot + n2w (type_slot_size tv) =
     slot + n2w ((j + 1) * type_slot_size tv + 1)` by
    (unabbrev_all_tac >>
     pure_rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w, RIGHT_ADD_DISTRIB,
                      MULT_LEFT_1] >>
     AP_TERM_TAC >> AP_TERM_TAC >> decide_tac) >>
  qpat_x_assum `extend_storage_array _ _ _ _ _ _ = _` mp_tac >>
  qpat_x_assum `elem_slot + _ = _` (fn th => pure_rewrite_tac[th]) >>
  strip_tac >>
  `j + 1 + LENGTH vs <= n` by decide_tac >>
  qpat_x_assum `!j st res st'. _` (qspecl_then [`j + 1`, `mid`, `res`, `st'`] mp_tac) >>
  simp[]
QED

Theorem storage_extend_place_word_frame[local]:
  EVERY (value_has_type tv) vs /\
  extend_array_place cx (StoragePlace b slot (ArrayTV tv (Dynamic n)))
    (ArrayV (DynArrayV vs)) st = (res,st') /\
  (tr <> b \/
   (!i. i < type_slot_size (ArrayTV tv (Dynamic n)) ==> k <> slot + n2w i)) ==>
  lookup_storage k (get_storage cx st' tr) =
  lookup_storage k (get_storage cx st tr)
Proof
  simp[extend_array_place_def, get_storage_backend_eq, bind_def, ignore_bind_def,
       check_def, assert_def, return_def, raise_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  qmatch_assum_abbrev_tac `extend_storage_array cx b elem_slot tv vs st = (wr,mid)` >>
  `lookup_storage k (get_storage cx mid tr) =
   lookup_storage k (get_storage cx st tr)` by
    (qpat_x_assum `extend_storage_array _ _ _ _ _ _ = _` mp_tac >>
     simp[Abbr `elem_slot`] >> strip_tac >>
     irule storage_extend_array_word_frame >>
     map_every qexists [`b`, `w2n (lookup_storage slot (get_storage cx st b))`,
                        `n`, `wr`, `slot`, `tv`, `vs`] >>
     conj_tac >- decide_tac >>
     conj_tac >- metis_tac[ADD_COMM, MULT_COMM] >> simp[]) >>
  gvs[Abbr `mid`, Abbr `wr`] >>
  rename1 `write_storage_slot cx b slot _ _ mid = _` >>
  `lookup_storage k (get_storage cx st' tr) =
   lookup_storage k (get_storage cx mid tr)` suffices_by simp[] >>
  qpat_x_assum `lookup_storage k (get_storage cx mid tr) = _` kall_tac >>
  qpat_x_assum `write_storage_slot cx b slot _ _ mid = _` mp_tac >>
  simp[write_storage_slot_eq, vyperStorageTheory.encode_value_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> Cases_on `tr = b`
  >- (gvs[get_storage_after_set] >> irule apply_writes_word_frame >>
      simp[WORD_ADD_0] >>
      first_x_assum (qspec_then `0` mp_tac) >>
      simp[type_slot_size_def, WORD_ADD_0]) >>
  simp[get_storage_after_set_other]
QED

Theorem acquire_lock_word_frame:
  acquire_nonreentrant_lock cx.txn.target lock is_view st = (res,st') /\
  (tr ==> k <> n2w lock) ==>
  lookup_storage k (get_storage cx st' tr) =
  lookup_storage k (get_storage cx st tr)
Proof
  strip_tac >>
  drule vyperTypeEvalStoragePreservationTheory.acquire_nonreentrant_lock_frame >>
  strip_tac >> Cases_on `tr` >>
  gvs[get_storage_def, vfmExecutionTheory.lookup_transient_storage_def]
QED

Theorem release_lock_word_frame:
  release_nonreentrant_lock cx.txn.target lock st = (res,st') /\
  (tr ==> k <> n2w lock) ==>
  lookup_storage k (get_storage cx st' tr) =
  lookup_storage k (get_storage cx st tr)
Proof
  simp[vyperTypeEvalStoragePreservationTheory.release_nonreentrant_lock_eq] >>
  strip_tac >> gvs[] >> Cases_on `tr` >>
  gvs[get_storage_def, vfmExecutionTheory.update_transient_storage_def,
      vfmExecutionTheory.lookup_transient_storage_def,
      vfmStateTheory.lookup_storage_def, vfmStateTheory.update_storage_def,
      combinTheory.APPLY_UPDATE_THM]
QED

Theorem lock_if_nr_word_frame:
  lock_if_nr cx nr is_view st = (res,st') /\
  (tr ==> !lock. cx.nonreentrant_slot = SOME lock ==> k <> n2w lock) ==>
  lookup_storage k (get_storage cx st' tr) =
  lookup_storage k (get_storage cx st tr)
Proof
  Cases_on `nr` >> Cases_on `cx.nonreentrant_slot` >> Cases_on `is_view` >>
  simp[lock_if_nr_def, ignore_bind_def, bind_def, return_def, raise_def,
       check_not_static_def, check_def, assert_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  irule acquire_lock_word_frame >> goal_assum (drule_at Any) >> metis_tac[]
QED

Theorem unlock_if_nr_word_frame:
  unlock_if_nr cx nr is_view st = (res,st') /\
  (tr ==> !lock. cx.nonreentrant_slot = SOME lock ==> k <> n2w lock) ==>
  lookup_storage k (get_storage cx st' tr) =
  lookup_storage k (get_storage cx st tr)
Proof
  Cases_on `nr` >> Cases_on `cx.nonreentrant_slot` >> Cases_on `is_view` >>
  simp[unlock_if_nr_def, return_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  irule release_lock_word_frame >> goal_assum (drule_at Any) >> metis_tac[]
QED

(* Private closed terms: notation only, not logical definitions. *)
val labelled_place = ``\cx A p. case p of
    StoragePlace tr slot leaf =>
      (?mid n keys root tv path delta.
        MEM (WriteAcc (StateRef (mid,n))) A /\
        declared_storage_region cx mid n keys = SOME (tr,root,tv) /\
        storage_subregion tv path delta leaf /\ slot = root + n2w delta)
  | MemoryPlace id path => T
  | ImmutablePlace mid id path => T``;

val labelled_mapping = ``\cx A tr slot vt.
  ?mid n prefix. MEM (WriteAcc (StateRef (mid,n))) A /\
    (!subs leaf_slot leaf_tv.
      resolve_hashmap_leaf (get_tenv cx) slot vt subs = SOME (leaf_slot,leaf_tv) ==>
      declared_storage_region cx mid n (prefix ++ subs) = SOME (tr,leaf_slot,leaf_tv))``;

val labelled_result = ``\cx A pv. case pv of
    PlaceR p => ^labelled_place cx A p
  | HashMapRef tr slot kt vt => ^labelled_mapping cx A tr slot (HashMapT kt vt)
  | Value v => T``;

Theorem declared_labelled_place[local]:
  declared_storage_region cx mid n keys = SOME (tr,slot,tv) /\
  MEM (WriteAcc (StateRef (mid,n))) A ==>
  ^labelled_place cx A (StoragePlace tr slot tv)
Proof
  strip_tac >> simp[] >>
  qexistsl_tac [`mid`,`n`,`keys`,`slot`,`tv`,`[]`,`0`] >>
  simp[storage_subregion_def, WORD_ADD_0]
QED

(* extend_place and select_result record a storage observation: their end
   state is the start state with a longer storage_trace.  Substitute that
   equation so get_storage_storage_trace can drop the trace update. *)
val trace_subst_tac =
  rpt (qpat_x_assum `_ = _ with storage_trace := _` SUBST_ALL_TAC);

Theorem lookup_global_labelled_mapping[local]:
  lookup_global cx mid n st = (INL (HashMapRef tr slot kt vt),st') /\
  MEM (WriteAcc (StateRef (mid,n))) A ==>
  ^labelled_mapping cx A tr slot (HashMapT kt vt)
Proof
  simp[lookup_global_def, bind_def, lift_option_type_def,
       return_def, raise_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[option_CASE_rator, prod_CASE_rator,
      var_decl_info_CASE_rator, bind_def, ignore_bind_def,
      record_storage_event_def, lift_option_type_def,
      return_def, raise_def, AllCaseEqs()] >>
  simp_tac (srw_ss()) [] >>
  qexistsl_tac [`mid`,`n`,`[]`] >> simp[] >> rpt gen_tac >> strip_tac >>
  asm_simp_tac (srw_ss()) [declared_storage_region_def]
QED

Theorem lookup_global_labelled_result[local]:
  lookup_global cx mid n st = (INL pv,st') /\
  MEM (WriteAcc (StateRef (mid,n))) A ==>
  ^labelled_result cx A pv
Proof
  Cases_on `pv` >> simp[]
  >- (rename1 `PlaceR p` >> Cases_on `p` >> simp[] >> strip_tac >>
      drule lookup_global_storage_region >> strip_tac >>
      drule_all declared_labelled_place >> simp[]) >>
  rpt strip_tac >> drule_all lookup_global_labelled_mapping >> simp[]
QED

Theorem extend_storage_labelled_place[local]:
  ^labelled_place cx A (StoragePlace tr slot tv) /\
  extend_storage_place cx tr slot tv sb st = (INL p,st') ==>
  ^labelled_place cx A p
Proof
  simp_tac (srw_ss()) [] >> strip_tac >>
  drule extend_storage_place_subregion >> strip_tac >>
  qmatch_assum_rename_tac `storage_subregion tv [sb] step_delta leaf` >>
  gvs[] >>
  qmatch_assum_rename_tac
    `declared_storage_region cx source_mid source_name source_keys =
       SOME (tr,declared_root,declared_tv)` >>
  qmatch_assum_rename_tac `storage_subregion declared_tv base_path base_delta tv` >>
  drule_all storage_subregion_append >> strip_tac >> simp[] >>
  qexistsl_tac [`source_mid`,`source_name`,`source_keys`,`declared_root`,`declared_tv`,
               `base_path ++ [sb]`,`base_delta + step_delta`] >>
  asm_simp_tac bool_ss [GSYM word_add_n2w, WORD_ADD_ASSOC]
QED

Theorem mapping_prefix_step[local]:
  (!subs ls lt.
    resolve_hashmap_leaf (get_tenv cx) slot (HashMapT kt vt) subs = SOME (ls,lt) ==>
    declared_storage_region cx mid n (prefix ++ subs) = SOME (tr,ls,lt)) ==>
  !subs ls lt.
    resolve_hashmap_leaf (get_tenv cx)
      (hashmap_slot slot (encode_hashmap_key kt key)) vt subs = SOME (ls,lt) ==>
    declared_storage_region cx mid n ((prefix ++ [ValueSubscript key]) ++ subs) =
      SOME (tr,ls,lt)
Proof
  rpt strip_tac >>
  first_x_assum (qspecl_then [`ValueSubscript key::subs`,`ls`,`lt`] mp_tac) >>
  pure_once_rewrite_tac [resolve_hashmap_leaf_def] >>
  asm_simp_tac bool_ss
    [subscript_to_value_def, option_case_def, APPEND, GSYM APPEND_ASSOC]
QED

Theorem extend_mapping_labelled_result[local]:
  ^labelled_mapping cx A tr slot (HashMapT kt vt) /\
  extend_place cx (HashMapRef tr slot kt vt) sb st = (INL pv,st') ==>
  ^labelled_result cx A pv
Proof
  Cases_on `sb` >>
  simp[extend_place_def, bind_def, lift_option_type_def,
       return_def, raise_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[value_type_CASE_rator, option_CASE_rator, bind_def, ignore_bind_def,
      record_storage_event_def, lift_option_type_def, return_def, raise_def,
      AllCaseEqs()] >>
  drule mapping_prefix_step >> disch_then (qspec_then `v` assume_tac)
  >- (first_x_assum (qspecl_then
        [`[]`,`hashmap_slot slot (encode_hashmap_key kt v)`,`tv`] mp_tac) >>
      simp[resolve_hashmap_leaf_def] >> strip_tac >>
      drule_all declared_labelled_place >> simp[]) >>
  qexistsl_tac [`mid`,`n`,`prefix ++ [ValueSubscript v]`] >> simp[]
QED

Theorem extend_labelled_result[local]:
  ^labelled_result cx A pv /\
  extend_place cx pv sb st = (INL next,st') ==>
  ^labelled_result cx A next
Proof
  Cases_on `pv` >> simp[extend_place_def, raise_def]
  >- (rename1 `PlaceR p` >> Cases_on `p` >> simp[] >> strip_tac >>
      gvs[extend_place_def, bind_def, ignore_bind_def, return_def,
          AllCaseEqs(), extend_memory_place_def] >>
      metis_tac[SRULE [] extend_storage_labelled_place]) >>
  metis_tac[SRULE [] extend_mapping_labelled_result]
QED

Theorem eval_base_place_labelled_region:
  !bt cx st pv st'.
    eval_base_place cx bt st = (INL pv,st') ==>
    ^labelled_result cx (accesses_target bt) pv
Proof
  measureInduct_on `base_assignment_target_size bt` >> Cases_on `bt` >>
  rpt gen_tac >> TRY (PairCases_on `p`) >>
  simp[Once eval_base_place_eqs, Once evaluate_def, bind_def, AllCaseEqs(), get_scopes_def,
       type_check_def, assert_def, ignore_bind_def, return_def, raise_def,
       accesses_expr_def] >>
  rpt strip_tac >> gvs[]
  >~ [`lookup_global _ _ _ _`]
  >- (drule lookup_global_labelled_result >>
      disch_then (qspec_then `[ReadAcc (StateRef (p0,p1)); WriteAcc (StateRef (p0,p1))]` mp_tac) >>
      simp[]) >>
  qmatch_assum_rename_tac `eval_base_place cx child st = (INL child_pv,child_st)` >>
  qpat_x_assum `!y. _` (qspec_then `child` mp_tac) >>
  simp[vyperASTTheory.expr_size_def] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule_at Any (SRULE [] extend_labelled_result) >>
  disch_then drule >> strip_tac >>
  rpt CASE_TAC >> gvs[] >> metis_tac[]
QED

Theorem eval_target_place_labelled_region:
  eval_target_place cx bt st = (INL (StoragePlace tr slot leaf),st') ==>
  ?mid n keys root tv path delta.
    MEM (WriteAcc (StateRef (mid,n))) (accesses_target bt) /\
    declared_storage_region cx mid n keys = SOME (tr,root,tv) /\
    storage_subregion tv path delta leaf /\ slot = root + n2w delta
Proof
  simp[eval_target_place_eq, bind_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule eval_base_place_labelled_region >> strip_tac >>

  rename1 `get_place pv mid = (INL (StoragePlace tr slot leaf),st')` >>
  Cases_on `pv` >> gvs[get_place_def, return_def, raise_def] >> metis_tac[]
QED

(* Callee-local variables are hidden, but state writes and risk survive. *)
Theorem callee_accesses_write:
  !xs. MEM (WriteAcc (StateRef ns)) (callee_accesses xs) <=>
       MEM (WriteAcc (StateRef ns)) xs
Proof
  recInduct callee_accesses_ind >> simp[callee_accesses_def]
QED

Theorem callee_accesses_risky:
  !xs. MEM RiskyAcc (callee_accesses xs) <=> MEM RiskyAcc xs
Proof
  recInduct callee_accesses_ind >> simp[callee_accesses_def]
QED

Theorem reached_function_accesses:
  !src fn mods e ts dflts body a.
  MEM (src,fn) (reached_functions mods e) /\
  ALOOKUP mods src = SOME ts /\
  (find_function fn ts = SOME (dflts,body) \/ (dflts = [] /\ body = [])) /\
  MEM a (callee_accesses (accesses_exprs dflts ++ accesses_stmts body)) ==>
  MEM a (expr_accesses mods e)
Proof
  rpt gen_tac >> strip_tac >>
  gvs[accesses_expr_def, accesses_stmt_def, callee_accesses_def] >>
  simp[expr_accesses_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> disj2_tac >>
  qexists_tac `(src,fn)` >> simp[function_accesses_def]
QED

Theorem direct_function_reached:
  MEM callee (int_calls_expr e) ==> MEM callee (reached_functions mods e)
Proof
  simp[reached_functions_def]
QED

Theorem direct_expr_accesses:
  MEM a (accesses_expr e) ==> MEM a (expr_accesses mods e)
Proof
  simp[expr_accesses_def]
QED

(* Unlike the self-cycle boundary, this also preserves distinct endpoints. *)
Theorem LRC_path_shorten[local]:
  LRC R ls x y /\ ~ALL_DISTINCT ls ==>
  ?m. 0 < m /\ m < LENGTH ls /\ NRC R m x y
Proof
  strip_tac >> drule not_ALL_DISTINCT_split >> strip_tac >>
  gvs[LRC_APPEND, LRC_def] >>
  qexists_tac `LENGTH (p ++ e::r)` >> simp[NRC_LRC] >>
  qexists_tac `p ++ e::r` >> simp[LRC_APPEND, LRC_def] >> metis_tac[]
QED

Theorem finite_TC_path_bound[local]:
  (!x y. R x y ==> MEM x nodes /\ MEM y nodes) ==>
  TC R x y ==>
  ?n. 0 < n /\ n <= LENGTH nodes /\ NRC R n x y
Proof
  rpt strip_tac >>
  `?n. 0 < n /\ NRC R n x y` by
    (gvs[TC_eq_NRC] >> qexists_tac `SUC n` >> simp[]) >>
  qspec_then `\m. 0 < m /\ NRC R m x y` mp_tac WOP >>
  (impl_tac >- (qexists_tac `n` >> simp[])) >> strip_tac >>
  fs[NRC_LRC] >>
  `ALL_DISTINCT ls'` by
    (spose_not_then assume_tac >> drule_all LRC_path_shorten >>
     fs[NRC_LRC] >> metis_tac[]) >>
  `set ls' SUBSET set nodes` by
    (rw[SUBSET_DEF] >> drule_all LRC_MEM >> metis_tac[]) >>
  qexists_tac `n'` >> simp[] >>
  `CARD (set ls') <= CARD (set nodes)` by
    metis_tac[CARD_SUBSET, FINITE_LIST_TO_SET] >>
  `CARD (set nodes) <= LENGTH nodes` by simp[CARD_LIST_TO_SET] >>
  conj_tac
  >- (`CARD (set ls') = LENGTH ls'` by
        simp[ALL_DISTINCT_CARD_LIST_TO_SET] >> decide_tac) >>
  qexists_tac `ls'` >> simp[]
QED

Theorem contract_reachable_TC:
  MEM callee (reachable_nodes (contract_call_edges mods)
                (LENGTH (contract_call_nodes mods)) caller) <=>
  TC (call_edge_rel (contract_call_edges mods)) caller callee
Proof
  eq_tac
  >- (simp[MEM_reachable_nodes_NRC] >> strip_tac >>
      Cases_on `n` >> gvs[TC_eq_NRC] >> metis_tac[]) >>
  strip_tac >>
  `?n. 0 < n /\ n <= LENGTH (contract_call_nodes mods) /\
       NRC (call_edge_rel (contract_call_edges mods)) n caller callee` by
    (irule finite_TC_path_bound >> simp[call_edge_rel_def] >>
     metis_tac[contract_call_edge_nodes, pairTheory.FST, pairTheory.SND]) >>
  simp[MEM_reachable_nodes_NRC] >> qexists_tac `n` >> simp[]
QED

Theorem reached_functions_edge:
  MEM caller (reached_functions mods e) /\
  MEM (caller,callee) (contract_call_edges mods) ==>
  MEM callee (reached_functions mods e)
Proof
  simp[reached_functions_def, MEM_FLAT, MEM_MAP, PULL_EXISTS,
       contract_reachable_TC] >>
  rpt strip_tac >> disj2_tac
  >- (qexists_tac `caller` >> simp[] >>
      metis_tac[TC_SUBSET, call_edge_rel_def]) >>
  qexists_tac `y` >> simp[] >>
  metis_tac[TC_TRANSITIVE, transitive_def, TC_SUBSET, call_edge_rel_def]
QED

Theorem reached_callable_calls:
  !src fn mods e ts in_deploy mut nr args dflts ret body callee.
  MEM (src,fn) (reached_functions mods e) /\
  ALOOKUP mods src = SOME ts /\
  lookup_callable_function in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) /\
  MEM callee (function_int_calls dflts body) ==>
  MEM callee (reached_functions mods e)
Proof
  rpt gen_tac >> strip_tac >>
  drule lookup_callable_function_SOME_decompose >>
  strip_tac >> gvs[function_int_calls_def, int_calls_expr_def, int_calls_stmt_def] >>
  irule reached_functions_edge >> qexists_tac `(src,fn)` >> simp[] >>
  irule contract_call_edges_function >>
  drule ALOOKUP_MEM >> strip_tac >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
  simp[function_int_calls_def]
QED

Theorem reached_function_write_accesses:
  !src fn mods e ts dflts body ns.
  MEM (src,fn) (reached_functions mods e) /\
  ALOOKUP mods src = SOME ts /\
  (find_function fn ts = SOME (dflts,body) \/ (dflts = [] /\ body = [])) /\
  MEM (WriteAcc (StateRef ns)) (accesses_exprs dflts ++ accesses_stmts body) ==>
  MEM (WriteAcc (StateRef ns)) (expr_accesses mods e)
Proof
  metis_tac[reached_function_accesses, callee_accesses_write]
QED

Theorem reached_function_no_risky:
  !src fn mods e ts dflts body.
  MEM (src,fn) (reached_functions mods e) /\
  ALOOKUP mods src = SOME ts /\
  (find_function fn ts = SOME (dflts,body) \/ (dflts = [] /\ body = [])) /\
  ~MEM RiskyAcc (expr_accesses mods e) ==>
  ~MEM RiskyAcc (accesses_exprs dflts ++ accesses_stmts body)
Proof
  metis_tac[reached_function_accesses, callee_accesses_risky]
QED

(* Closed proof-interface notation; no additional logical definitions. *)
val frame = ``\cx A st st'. ?ws.
  EVERY (\(mid,n,subs). MEM (WriteAcc (StateRef (mid,n))) A) ws /\
  !tr k.
    (!mid n subs slot tv i.
       MEM (mid,n,subs) ws /\
       declared_storage_region cx mid n subs = SOME (tr,slot,tv) /\
       i < type_slot_size tv ==> k <> slot + n2w i) /\
    (tr ==> !lock. cx.nonreentrant_slot = SOME lock ==> k <> n2w lock) ==>
    lookup_storage k (get_storage cx st' tr) =
    lookup_storage k (get_storage cx st tr)``;
val typed_state = ``\env cx st.
  env_consistent env cx st /\ state_well_typed st /\ context_well_typed cx /\
  accounts_well_typed st.accounts /\ functions_well_typed cx``;
val allowed_writes = ``\A xs. !ns.
  MEM (WriteAcc (StateRef ns)) xs ==> MEM (WriteAcc (StateRef ns)) A``;
val safe_accesses = ``\A (R:(num option # string) list) xs cs.
  ^allowed_writes A xs /\ ~MEM RiskyAcc xs /\
  (!c. MEM c cs ==> MEM c R)``;
val callable_closed = ``\cx A R.
  !src fn ts mut nr args dflts ret body.
    MEM (src,fn) R /\ get_module_code cx src = SOME ts /\
    lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) ==>
    ^safe_accesses A R (accesses_exprs dflts ++ accesses_stmts body)
      (function_int_calls dflts body)``;

Theorem finite_frame_refl:
  ^frame cx A st st
Proof
  simp[] >> qexists_tac `[]` >> simp[]
QED

Theorem finite_frame_trans:
  ^frame cx A s0 s1 /\ ^frame cx A s1 s2 ==> ^frame cx A s0 s2
Proof
  simp[] >> strip_tac >> qexists_tac `ws ++ ws'` >>
  conj_tac >- simp[EVERY_APPEND] >> rpt strip_tac >>
  `lookup_storage k (get_storage cx s2 tr) =
   lookup_storage k (get_storage cx s1 tr)` by
    (qpat_x_assum `!tr k. _ ==> _ = lookup_storage k (get_storage cx s1 tr)`
       (qspecl_then [`tr`,`k`] irule) >>
     simp[] >> rpt strip_tac >> metis_tac[MEM_APPEND]) >>
  `lookup_storage k (get_storage cx s1 tr) =
   lookup_storage k (get_storage cx s0 tr)` by
    (qpat_x_assum `!tr k. _ ==> _ = lookup_storage k (get_storage cx s0 tr)`
       (qspecl_then [`tr`,`k`] irule) >>
     simp[] >> rpt strip_tac >> metis_tac[MEM_APPEND]) >> simp[]
QED

Theorem finally_unless_halt_unlock_frame[local]:
  finally_unless_halt f (unlock_if_nr cx nr is_view) s0 = (res,s') /\
  f s0 = (r1,s1) /\ ^frame cx A r s1 ==> ^frame cx A r s'
Proof
  strip_tac >> BETA_TAC >> irule (BETA_RULE finite_frame_trans) >>
  qexists_tac `s1` >> conj_tac >- first_assum (ACCEPT_TAC o BETA_RULE) >>
  Cases_on `unlock_if_nr cx nr is_view s1` >>
  rename1 `unlock_if_nr cx nr is_view s1 = (ur,us)` >>
  `^frame cx A s1 us` by
    (BETA_TAC >> qexists_tac `[]` >> simp[] >>
     rpt strip_tac >> drule_then irule unlock_if_nr_word_frame >>
     first_assum ACCEPT_TAC) >>
  pop_assum (assume_tac o BETA_RULE) >>
  qpat_x_assum `finally_unless_halt _ _ _ = _` mp_tac >>
  qabbrev_tac `g = unlock_if_nr cx nr is_view` >>
  simp[finally_unless_halt_def] >>
  Cases_on `r1` >> TRY (rename1 `INR ex` >> Cases_on `ex`) >>
  simp[ignore_bind_def, bind_def, return_def, raise_def] >>
  Cases_on `ur` >> simp[] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
  >>~- ([`_ = (INR HaltException,_)`], qexists_tac `[]` >> simp[]) >>
  first_assum ACCEPT_TAC
QED

Theorem finite_frame_stk:
  ^frame (cx with stk := stk') A s0 s1 <=> ^frame cx A s0 s1
Proof
  simp[oneline get_storage_def]
QED

Theorem callable_closed_stk:
  ^callable_closed (cx with stk := stk') A R <=> ^callable_closed cx A R
Proof
  simp[get_module_code_def]
QED

Theorem safe_accesses_append:
  ^safe_accesses A R (xs ++ ys) (cs ++ ds) <=>
  ^safe_accesses A R xs cs /\ ^safe_accesses A R ys ds
Proof
  simp[] >> metis_tac[]
QED

Theorem safe_accesses_expr_initial:
  ~MEM RiskyAcc (expr_accesses mods e) ==>
  ^safe_accesses (expr_accesses mods e) (reached_functions mods e)
    (accesses_expr e) (int_calls_expr e)
Proof
  simp[] >> metis_tac[direct_expr_accesses, direct_function_reached]
QED

Theorem callable_closed_initial:
  (!src fn ts mut nr args dflts ret body.
     MEM (src,fn) (reached_functions mods e) /\
     get_module_code cx src = SOME ts /\
     lookup_callable_function cx.in_deploy fn ts =
       SOME (mut,nr,args,dflts,ret,body) ==>
     ALOOKUP mods src = SOME ts /\
     (find_function fn ts = SOME (dflts,body) \/
      (dflts = [] /\ body = []))) /\
  ~MEM RiskyAcc (expr_accesses mods e) ==>
  ^callable_closed cx (expr_accesses mods e) (reached_functions mods e)
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  (conj_tac >- metis_tac[reached_function_write_accesses]) >>
  (conj_tac >- metis_tac[reached_function_no_risky]) >>
  metis_tac[reached_callable_calls]
QED

(* Only the returned state matters for a frame; the reference payload also
   contains the captured ancestor indices. *)
Theorem finite_frame_base_reference_iff[local]:
  (!r st'. H /\ eval_base_place cx bt st = (r,st') ==> ^frame cx A st st') <=>
  (!r st'. H /\ eval_target_reference cx bt st = (r,st') ==> ^frame cx A st st')
Proof
  Cases_on `eval_base_place cx bt st` >>
  Cases_on `eval_target_reference cx bt st` >>
  `SND (eval_target_reference cx bt st) = SND (eval_base_place cx bt st)` by
    irule (cj 3 eval_base_place_reference_bridge) >>
  gvs[] >> metis_tac[]
QED

(* Replace just the seventh conjunct before matching evaluate_ind. *)
Theorem finite_frame_base_reference_predicate[local]:
  (!cx bt A R env vt st res st'.
    type_place_target env bt = SOME vt /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_target bt) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_target bt) (int_calls_target bt) /\
    eval_base_place cx bt st = (res,st') ==> ^frame cx A st st') <=>
  (!cx bt A R env vt st res st'.
    type_place_target env bt = SOME vt /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_target bt) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_target bt) (int_calls_target bt) /\
    eval_target_reference cx bt st = (res,st') ==> ^frame cx A st st')
Proof
  ntac 7 (AP_TERM_TAC >> ABS_TAC) >>
  pure_rewrite_tac[CONJ_ASSOC] >>
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [CONJ_ASSOC] finite_frame_base_reference_iff)
QED

Theorem finite_frame_reference_subscript_case[local]:
  !cx bt e.
  ((!ss pv anc s1. eval_target_reference cx bt ss = (INL (pv,anc),s1) ==>
      !A R env st res st'.
        (well_typed_expr env e \/ ?vt. type_place_expr env e = SOME vt) /\
        ^typed_state env cx st /\ call_evaluation_safe cx (int_calls_expr e) /\
        ^callable_closed cx A R /\
        ^safe_accesses A R (accesses_expr e) (int_calls_expr e) /\
        eval_expr cx e st = (res,st') ==> ^frame cx A st st') /\
   (!A R env vt st res st'.
      type_place_target env bt = SOME vt /\ ^typed_state env cx st /\
      call_evaluation_safe cx (int_calls_target bt) /\ ^callable_closed cx A R /\
      ^safe_accesses A R (accesses_target bt) (int_calls_target bt) /\
      eval_target_reference cx bt st = (res,st') ==> ^frame cx A st st')) ==>
  !A R env vt st res st'.
    type_place_target env (SubscriptTarget bt e) = SOME vt /\
    ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_target (SubscriptTarget bt e)) /\
    ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_target (SubscriptTarget bt e))
      (int_calls_target (SubscriptTarget bt e)) /\
    eval_target_reference cx (SubscriptTarget bt e) st = (res,st') ==>
    ^frame cx A st st'
Proof
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "index_ih") (mk_asm "base_ih")) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[vyperTypeEnvTheory.type_place_target_SubscriptTarget,
      accesses_expr_def, int_calls_expr_def, safe_accesses_append] >>
  drule_then assume_tac call_evaluation_safe_append_left >>
  drule_then assume_tac call_evaluation_safe_append_right >>
  Cases_on `eval_target_reference cx bt st` >>
  rename1 `eval_target_reference cx bt st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >> asm "base_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "base_ih" kall_tac >>
  qpat_x_assum `eval_target_reference _ (SubscriptTarget _ _) _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def] >>
  reverse (Cases_on `r1`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o SRULE [])) >>
  rename1 `eval_target_reference cx bt st = (INL captured,s1)` >>
  PairCases_on `captured` >> simp[] >> strip_tac >>
  asm_x "index_ih" drule >> disch_then (mk_asm "index_ih") >>
  `?pv. eval_base_place cx bt st = (INL pv,s1)` by
    metis_tac[eval_base_place_reference_bridge] >>
  qspecl_then [`cx`,`bt`] (drule_all o CONJUNCT1)
    (cj 7 eval_scc_type_sound_results_mutual) >> strip_tac >> gvs[] >>
  Cases_on `eval_expr cx e s1` >> rename1 `eval_expr cx e s1 = (r2,s2)` >>
  `^frame cx A s1 s2` by
    (BETA_TAC >> asm "index_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A s1 s2` (mk_asm "suffix") >>
  gvs[bind_def, return_def, AllCaseEqs()] >>
  imp_res_tac read_result_state >>
  imp_res_tac vyperPlaceFramesTheory.extend_place_state >> trace_subst_tac >> gvs[] >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `s1` >>
  (conj_tac >- asm "prefix" (ACCEPT_TAC o SRULE [])) >>
  asm "suffix" (ACCEPT_TAC o SRULE [])
QED

(* Append and Extend share the same guarded RHS and capture IHs. *)
val frame_array_ihs = ``\cx bt e.
  (!ss pv anc s1 mid p s2.
    eval_target_reference cx bt ss = (INL (pv,anc),s1) /\
    get_place pv mid = (INL p,s2) ==>
    !A R env st res st'.
      (well_typed_expr env e \/ ?vt. type_place_expr env e = SOME vt) /\
      ^typed_state env cx st /\ call_evaluation_safe cx (int_calls_expr e) /\
      ^callable_closed cx A R /\
      ^safe_accesses A R (accesses_expr e) (int_calls_expr e) /\
      eval_expr cx e st = (res,st') ==> ^frame cx A st st') /\
  (!A R env vt st res st'.
    type_place_target env bt = SOME vt /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_target bt) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_target bt) (int_calls_target bt) /\
    eval_target_reference cx bt st = (res,st') ==> ^frame cx A st st')``;

val frame_array_action = ``\cx bt e (m:place -> value -> evaluation_state ->
  (unit + vyperState$exception) # evaluation_state).
  bind (eval_target_reference cx bt) (\(pv,anc).
    bind (get_place pv) (\p.
      bind (eval_expr cx e) (\rhs.
        bind (read_result cx rhs) (\v.
          ignore_bind
            (if target_argument_rechecks cx bt e then recheck_target_indices cx anc
             else return ()) (m p v)))))``;

Theorem frame_array_capture_typed[local]:
  type_place_target env bt = SOME vt /\ ^typed_state env cx st /\
  call_evaluation_safe cx (int_calls_target bt) /\
  eval_target_reference cx bt st = (INL (pv,anc),s1) ==>
  ^typed_state env cx s1 /\ eval_base_place cx bt st = (INL pv,s1)
Proof
  simp[] >> strip_tac >>
  `eval_base_place cx bt st = (INL pv,s1)` by
    metis_tac[eval_base_place_reference_bridge] >>
  qspecl_then [`cx`,`bt`] (drule_all o CONJUNCT1)
    (cj 7 eval_scc_type_sound_results_mutual) >> simp[]
QED

Theorem frame_array_load_typed[local]:
  well_typed_expr env e /\ ^typed_state env cx st /\
  call_evaluation_safe cx (int_calls_expr e) /\
  eval_expr cx e st = (INL rhs,s2) /\ read_result cx rhs s2 = (INL v,s2) ==>
  value_runtime_typed env (expr_type e) v
Proof
  simp[] >> strip_tac >>
  qspecl_then [`cx`,`e`] (drule_all o CONJUNCT1)
    (cj 5 eval_scc_type_sound_results_mutual) >> simp[] >> strip_tac >>
  `live_memory_result s2 rhs` by
    (qspecl_then [`cx`,`e`] (mp_tac o cj 3) (cj 5 eval_scc_type_sound_results_mutual) >>
     disch_then (qspecl_then [`env`,`st`,`INL rhs`,`s2`] mp_tac) >> simp[]) >>
  drule_all live_result_read_typed >> simp[]
QED

Theorem frame_array_prefix[local]:
  !cx bt e. ^frame_array_ihs cx bt e ==>
  !A R env vt st res st' m.
    type_place_target env bt = SOME vt /\ well_typed_expr env e /\
    ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_target bt ++ int_calls_expr e) /\
    ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_target bt ++ accesses_expr e)
      (int_calls_target bt ++ int_calls_expr e) /\
    (!p s1 v s2. eval_target_place cx bt st = (INL p,s1) /\
      value_runtime_typed env (expr_type e) v /\ m p v s2 = (res,st') ==>
      ^frame cx A s2 st') /\
    ^frame_array_action cx bt e m st = ((res:unit + vyperState$exception),st') ==>
    ^frame cx A st st'
Proof
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "rhs_ih") (mk_asm "target_ih") o BETA_RULE) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  qpat_x_assum `^typed_state env cx st` (strip_assume_tac o BETA_RULE) >>
  qpat_x_assum `!p s1 v s2. _ ==> ^frame cx A s2 st'` (mk_asm "mutation") >>
  qpat_x_assum `^frame_array_action cx bt e m st = _` (assume_tac o BETA_RULE) >>
  qpat_x_assum `^safe_accesses A R (_ ++ _) (_ ++ _)` mp_tac >>
  simp[NoAsms, safe_accesses_append] >> strip_tac >>
  drule_then assume_tac call_evaluation_safe_append_left >>
  drule_then assume_tac call_evaluation_safe_append_right >>
  Cases_on `eval_target_reference cx bt st` >>
  rename1 `eval_target_reference cx bt st = (capt,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >> asm "target_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "capture") >>
  asm_x "target_ih" kall_tac >>
  qpat_x_assum `bind (eval_target_reference _ _) _ _ = _` mp_tac >>
  simp[bind_def] >> reverse (Cases_on `capt`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "capture" (ACCEPT_TAC o BETA_RULE)) >>
  rename1 `eval_target_reference cx bt st = (INL captured,s1)` >>
  PairCases_on `captured` >> simp[] >> strip_tac >>
  rename1 `eval_target_reference cx bt st = (INL (pv,anc),s1)` >>
  drule_all (BETA_RULE frame_array_capture_typed) >> strip_tac >>
  Cases_on `pv` >> gvs[get_place_def, return_def, raise_def, bind_def]
  >- asm "capture" (ACCEPT_TAC o BETA_RULE)
  >~ [`eval_base_place cx bt st = (INL (PlaceR p),s1)`]
  >- (rename1 `eval_base_place cx bt st = (INL (PlaceR p),s1)` >>
      `get_place (PlaceR p) s1 = (INL p,s1)` by simp[get_place_def, return_def] >>
      `eval_target_place cx bt st = (INL p,s1)` by simp[eval_target_place_eq, bind_def] >>
      asm_x "rhs_ih" (drule_then (drule_then (mk_asm "rhs_frame_ih"))) >>
      Cases_on `eval_expr cx e s1` >> rename1 `eval_expr cx e s1 = (er,s2)` >>
      `^frame cx A s1 s2` by
        (BETA_TAC >> asm "rhs_frame_ih" irule >>
         goal_assum (drule_at Any) >> simp[] >>
         (conj_tac >- (qexists_tac `R` >> conj_tac
           >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
         qexists_tac `env` >> simp[]) >>
      pop_assum (mk_asm "rhs_frame") >>
      asm_x "rhs_frame_ih" kall_tac >>
      asm_x "closure" kall_tac >>
      BETA_TAC >> irule (BETA_RULE finite_frame_trans) >> qexists_tac `s1` >>
      (conj_tac >- asm "capture" (ACCEPT_TAC o BETA_RULE)) >>
      irule (BETA_RULE finite_frame_trans) >> qexists_tac `s2` >>
      (conj_tac >- asm "rhs_frame" (ACCEPT_TAC o BETA_RULE)) >>
      reverse (Cases_on `er`) >> gvs[]
      >- (qexists_tac `[]` >> simp[]) >>
      rename1 `eval_expr cx e s1 = (INL rhs,s2)` >>
      Cases_on `read_result cx rhs s2` >> drule_then SUBST_ALL_TAC read_result_state >>
      rename1 `read_result cx rhs s2 = (rr,s2)` >>
      reverse (Cases_on `rr`) >> gvs[]
      >- (qexists_tac `[]` >> simp[]) >>
      qabbrev_tac `recheck =
        if target_argument_rechecks cx bt e then recheck_target_indices cx anc
        else return ()` >>
      Cases_on `recheck s2` >>
      `SND (recheck s2) = s2` by
        (simp[NoAsms, Abbr `recheck`] >> IF_CASES_TAC >>
         simp[return_def, vyperEvalFrameTheory.recheck_target_indices_state]) >>
      gvs[ignore_bind_def, bind_def] >>
      rename1 `recheck s2 = (ck,s2)` >>
      reverse (Cases_on `ck`) >> gvs[]
      >- (qexists_tac `[]` >> simp[]) >>
      drule_all (BETA_RULE frame_array_load_typed) >> strip_tac >>
      asm "mutation" (drule_all_then (ACCEPT_TAC o BETA_RULE))) >>
  asm "capture" (ACCEPT_TAC o BETA_RULE)
QED

Theorem frame_array_storage_type[local]:
  type_place_target env bt = SOME (Type (ArrayT elem_ty (Dynamic n))) /\
  ^typed_state env cx st /\ call_evaluation_safe cx (int_calls_target bt) /\
  eval_target_place cx bt st = (INL (StoragePlace b slot leaf),s1) ==>
  ?tv. evaluate_type env.type_defs elem_ty = SOME tv /\ leaf = ArrayTV tv (Dynamic n)
Proof
  simp[] >> strip_tac >>
  `well_typed_target env bt (ArrayT elem_ty (Dynamic n))` by
    simp[vyperTypeSystemTheory.well_typed_target_def] >>
  qspecl_then [`cx`,`bt`] (drule_all o CONJUNCT1)
    (cj 8 eval_scc_type_sound_results_mutual) >>
  simp[eval_result_typed_def, runtime_place_typed_def, place_type_value_def, return_def] >>
  strip_tac >> drule vyperTypeValuesTheory.evaluate_type_ArrayT_cases >> metis_tac[]
QED

Theorem frame_array_storage_write[local]:
  eval_target_place cx bt st = (INL (StoragePlace b slot leaf),s1) /\
  ^allowed_writes A (accesses_target bt) /\
  (!tr k. tr <> b \/ (!i. i < type_slot_size leaf ==> k <> slot + n2w i) ==>
    lookup_storage k (get_storage cx st' tr) = lookup_storage k (get_storage cx s2 tr)) ==>
  ^frame cx A s2 st'
Proof
  simp[] >> strip_tac >> drule eval_target_place_labelled_region >> strip_tac >>
  qexists_tac `[(mid,n,keys)]` >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> Cases_on `tr = b` >> simp[] >>
  metis_tac[storage_subregion_word_exclusion]
QED

Theorem frame_array_append_write[local]:
  type_place_target env bt = SOME (Type (ArrayT elem_ty (Dynamic n))) /\
  ^typed_state env cx st /\ call_evaluation_safe cx (int_calls_target bt) /\
  ^allowed_writes A (accesses_target bt) /\
  type_widens_to env.type_defs src_ty elem_ty /\ value_runtime_typed env src_ty v /\
  eval_target_place cx bt st = (INL p,s1) /\
  append_place cx p v s2 = (res,st') ==> ^frame cx A s2 st'
Proof
  BETA_TAC >> strip_tac >> Cases_on `p`
  >- (drule_all (BETA_RULE frame_array_storage_type) >> strip_tac >> gvs[] >>
      `value_has_type tv v` by
        (gvs[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >>
         drule_all vyperTypeArgFitsTheory.type_widens_to_value_has_type >> simp[]) >>
      irule (BETA_RULE frame_array_storage_write) >>
      goal_assum (drule_at Any) >> simp[] >>
      rpt strip_tac >> irule storage_append_word_frame >> metis_tac[])
  >- (drule vyperPlaceStoragePreservationTheory.append_memory_place_storage >>
      strip_tac >> qexists_tac `[]` >> simp[]) >>
  drule vyperPlaceStoragePreservationTheory.append_immutable_place_storage >>
  strip_tac >> qexists_tac `[]` >> simp[]
QED

Theorem frame_array_extend_values[local]:
  value_runtime_typed env (ArrayT src_ty (Dynamic m)) v /\
  type_widens_to env.type_defs src_ty elem_ty /\
  evaluate_type env.type_defs elem_ty = SOME tv ==>
  ?vs. v = ArrayV (DynArrayV vs) /\ EVERY (value_has_type tv) vs
Proof
  rw[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >>
  drule vyperTypeValuesTheory.evaluate_type_ArrayT_cases >> strip_tac >> gvs[] >>
  Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def] >>
  rename1 `ArrayV av` >> Cases_on `av` >>
  gvs[vyperTypingTheory.value_has_type_def, vyperTypingTheory.all_have_type_EVERY, EVERY_MEM] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  drule_all vyperTypeArgFitsTheory.type_widens_to_value_has_type >> simp[]
QED

Theorem frame_array_extend_nonstorage[local]:
  extend_array_place cx p v st = (res,st') /\
  (!b slot tv. p <> StoragePlace b slot tv) ==>
  !tr. get_storage cx st' tr = get_storage cx st tr
Proof
  Cases_on `p` >> simp[] >> Cases_on `v` >> simp[extend_array_place_def, raise_def] >>
  rename1 `ArrayV av` >> Cases_on `av` >> simp[extend_array_place_def, raise_def] >>
  simp[bind_def, ignore_bind_def, check_def, assert_def, return_def, raise_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> imp_res_tac place_type_value_state >>
  imp_res_tac read_place_state >> gvs[] >>
  qpat_x_assum `_ _ = (res,st')` mp_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >>
       gvs[bind_def, assert_def, return_def, raise_def, COND_RATOR]) >>
  metis_tac[vyperPlaceFramesTheory.write_memory_place_storage,
            vyperPlaceFramesTheory.write_immutable_place_storage]
QED

val frame_extend_word_contract = ``
  !tv vs cx b slot n st res st' tr k.
    EVERY (value_has_type tv) vs /\
    extend_array_place cx (StoragePlace b slot (ArrayTV tv (Dynamic n)))
      (ArrayV (DynArrayV vs)) st = (res,st') /\
    (tr <> b \/
     (!i. i < type_slot_size (ArrayTV tv (Dynamic n)) ==> k <> slot + n2w i)) ==>
    lookup_storage k (get_storage cx st' tr) = lookup_storage k (get_storage cx st tr)``;

Theorem frame_array_extend_write[local]:
  ^frame_extend_word_contract /\
  type_place_target env bt = SOME (Type (ArrayT elem_ty (Dynamic n))) /\
  ^typed_state env cx st /\ call_evaluation_safe cx (int_calls_target bt) /\
  ^allowed_writes A (accesses_target bt) /\
  type_widens_to env.type_defs src_ty elem_ty /\
  value_runtime_typed env (ArrayT src_ty (Dynamic m)) v /\
  eval_target_place cx bt st = (INL p,s1) /\
  extend_array_place cx p v s2 = (res,st') ==> ^frame cx A s2 st'
Proof
  BETA_TAC >> strip_tac >> Cases_on `p`
  >- (drule_all (BETA_RULE frame_array_storage_type) >> strip_tac >> gvs[] >>
      drule_all frame_array_extend_values >> strip_tac >> gvs[] >>
      irule (BETA_RULE frame_array_storage_write) >> goal_assum (drule_at Any) >> simp[] >>
      rpt strip_tac >> first_x_assum irule >> metis_tac[]) >>
  drule frame_array_extend_nonstorage >> simp[] >> strip_tac >> qexists_tac `[]` >> simp[]
QED

Theorem frame_append_inversion[local]:
  type_stmt env ret_ty (Append bt e) = SOME env' ==>
  ?elem_ty n. type_place_target env bt = SOME (Type (ArrayT elem_ty (Dynamic n))) /\
  well_typed_expr env e /\ type_widens_to env.type_defs (expr_type e) elem_ty
Proof
  simp[Once vyperTypeSystemTheory.type_stmt_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem frame_extend_inversion[local]:
  type_stmt env ret_ty (Extend bt e) = SOME env' ==>
  ?elem_ty n src_ty m.
    type_place_target env bt = SOME (Type (ArrayT elem_ty (Dynamic n))) /\
    expr_type e = ArrayT src_ty (Dynamic m) /\ well_typed_expr env e /\
    type_widens_to env.type_defs src_ty elem_ty
Proof
  simp[Once vyperTypeSystemTheory.type_stmt_def, AllCaseEqs()] >> metis_tac[]
QED

val frame_array_use_prefix_tac = fn mutation =>
  gvs[accesses_stmt_def, int_calls_stmt_def, Once evaluate_def] >>
  qspecl_then [`cx`,`bt`,`e`] mp_tac (BETA_RULE frame_array_prefix) >>
  (impl_tac >- asm_x "array_ihs" ACCEPT_TAC) >> disch_then irule >>
  goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac >> first_assum ACCEPT_TAC)) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  map_every qexists [`env`, mutation, `res`, `Type (ArrayT elem_ty (Dynamic n))`] >>
  simp[] >> rpt strip_tac >>
  drule_then assume_tac call_evaluation_safe_append_left >>
  `!ns. MEM (WriteAcc (StateRef ns)) (accesses_target bt) ==>
        MEM (WriteAcc (StateRef ns)) A` by simp[];

Theorem finite_frame_append_case[local]:
  !cx bt e. ^frame_array_ihs cx bt e ==>
  !A R env ret_ty env' st res st'.
    type_stmt env ret_ty (Append bt e) = SOME env' /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_stmt (Append bt e)) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_stmt (Append bt e)) (int_calls_stmt (Append bt e)) /\
    eval_stmt cx (Append bt e) st = (res,st') ==> ^frame cx A st st'
Proof
  BETA_TAC >> rpt gen_tac >> disch_then (mk_asm "array_ihs") >>
  rpt gen_tac >> strip_tac >> dxrule_then strip_assume_tac frame_append_inversion >>
  frame_array_use_prefix_tac `append_place cx` >>
  drule_all_then ACCEPT_TAC (BETA_RULE frame_array_append_write)
QED

Theorem finite_frame_extend_case[local]:
  ^frame_extend_word_contract ==>
  !cx bt e. ^frame_array_ihs cx bt e ==>
  !A R env ret_ty env' st res st'.
    type_stmt env ret_ty (Extend bt e) = SOME env' /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_stmt (Extend bt e)) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_stmt (Extend bt e)) (int_calls_stmt (Extend bt e)) /\
    eval_stmt cx (Extend bt e) st = (res,st') ==> ^frame cx A st st'
Proof
  BETA_TAC >> disch_then (mk_asm "extend_word_frame") >>
  rpt gen_tac >> disch_then (mk_asm "array_ihs") >>
  rpt gen_tac >> strip_tac >> dxrule_then strip_assume_tac frame_extend_inversion >>
  frame_array_use_prefix_tac `extend_array_place cx` >>
  asm_x "extend_word_frame" assume_tac >>
  drule_all_then ACCEPT_TAC (BETA_RULE frame_array_extend_write)
QED

Theorem frame_type_check_INL[local]:
  type_check b msg st = (INL u,st') <=> b /\ u = () /\ st' = st
Proof
  Cases_on `b` >> Cases_on `u` >>
  simp[type_check_def, assert_def, return_def, raise_def] >> metis_tac[]
QED

Theorem frame_call_lock[local]:
  lock_if_nr cx nr is_view st = (res,st') ==> ^frame cx A st st'
Proof
  strip_tac >> BETA_TAC >> qexists_tac `[]` >> simp[] >>
  rpt strip_tac >> drule_then irule lock_if_nr_word_frame >> simp[]
QED

Theorem frame_safe_accesses_DROP[local]:
  !n es. ^safe_accesses A R (accesses_exprs es) (int_calls_exprs es) ==>
    ^safe_accesses A R (accesses_exprs (DROP n es)) (int_calls_exprs (DROP n es))
Proof
  Induct >> Cases_on `es` >> simp[accesses_expr_def, int_calls_expr_def] >>
  metis_tac[MEM_APPEND]
QED

Theorem frame_intcall_args_accesses[local]:
  ^safe_accesses A R (accesses_expr (Call ty (IntCall abstract (src,fn)) es drv))
    (int_calls_expr (Call ty (IntCall abstract (src,fn)) es drv)) ==>
  MEM (src,fn) R /\ ^safe_accesses A R (accesses_exprs es) (int_calls_exprs es)
Proof
  simp[accesses_expr_def, int_calls_expr_def, risky_call_target_def] >> metis_tac[]
QED

Theorem frame_intcall_unlock_refold[local]:
  (if nr /\ mut <> View /\ mut <> Pure then
     (case cx.nonreentrant_slot of NONE => return ()
      | SOME slot => release_nonreentrant_lock cx.txn.target slot)
   else return ()) = unlock_if_nr cx nr (is_view_mut mut)
Proof
  simp[unlock_if_nr_def, is_view_mut_def, CONJ_ASSOC]
QED

Theorem frame_intcall_cleanup[local]:
  !body. eval_stmts cxf body call_st = (body_res,body_st) /\
  ^frame cx A st (body_st with scopes := prev) /\
  finally_unless_halt
    (finally (try (ignore_bind (eval_stmts cxf body) (return NoneV)) handle_function)
      (pop_function prev)) (unlock_if_nr cx nr is_view) call_st = (res,st') ==>
  ^frame cx A st st'
Proof
  qx_gen_tac `bdy` >> strip_tac >> BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
  `?r. finally (try (ignore_bind (eval_stmts cxf bdy) (return NoneV)) handle_function)
        (pop_function prev) call_st = (r,body_st with scopes := prev)` by
    (simp[finally_def, try_def, bind_def, ignore_bind_def] >>
     Cases_on `body_res` >> simp[return_def] >>
     TRY (rename1 `handle_function ex body_st` >> Cases_on `ex`) >>
     simp[handle_function_def, return_def, raise_def, set_scopes_def,
          pop_function_def, ignore_bind_def, bind_def]) >>
  drule_all_then ACCEPT_TAC (BETA_RULE finally_unless_halt_unlock_frame)
QED

val frame_intcall_preflight_tac = fn lab =>
  asm_x lab drule >> disch_then drule >>
  disch_then (mp_tac o SIMP_RULE (pure_ss ++ pairSimps.PAIR_ss) [SUB_RIGHT_LESS_EQ]) >>
  ntac 2 (disch_then drule);

val frame_call_exprs = ``\cx es.
  !A R env st res st'.
    well_typed_exprs env es /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_exprs es) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_exprs es) (int_calls_exprs es) /\
    eval_exprs cx es st = (res,st') ==> ^frame cx A st st'``;

val frame_call_body = ``\cx ss.
  !A R env ret_ty env' st res st'.
    type_stmts env ret_ty ss = SOME env' /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_stmts ss) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_stmts ss) (int_calls_stmts ss) /\
    eval_stmts cx ss st = (res,st') ==> ^frame cx A st st'``;

Theorem finite_frame_intcall_case[local]:
  !cx ty src fn es drv.
    (!s0 x t0 s1 ts t1 s2 tup t2 mut stup nr stup2 args sstup dflts sstup2 ret ss
      s3 x' t3 s4 vs t4 needed_dflts cxd s5 prev t5 s6 dflt_vs t6 all_tenv
      s7 call_env t7 s8 rtv t8 is_view s9 x'' t9 s10 cxf t10.
       type_check (~MEM (src,fn) cx.stk) "recursion" s0 = (INL x,t0) /\
       lift_option_type (get_module_code cx src) "IntCall get_module_code" s1 = (INL ts,t1) /\
       lift_option_type (lookup_callable_function cx.in_deploy fn ts)
         "IntCall lookup_function" s2 = (INL tup,t2) /\
       mut = FST tup /\ stup = SND tup /\ nr = FST stup /\ stup2 = SND stup /\
       args = FST stup2 /\ sstup = SND stup2 /\ dflts = FST sstup /\ sstup2 = SND sstup /\
       ret = FST sstup2 /\ ss = SND sstup2 /\
       type_check (LENGTH es <= LENGTH args /\ LENGTH args - LENGTH es <= LENGTH dflts)
         "IntCall args length" s3 = (INL x',t3) /\ eval_exprs cx es s4 = (INL vs,t4) /\
       needed_dflts = DROP (LENGTH dflts - (LENGTH args - LENGTH es)) dflts /\
       cxd = cx with stk updated_by CONS (src,fn) /\ get_scopes s5 = (INL prev,t5) /\
       finally (ignore_bind (set_scopes [FEMPTY]) (eval_exprs cxd needed_dflts))
         (set_scopes prev) s6 = (INL dflt_vs,t6) /\ all_tenv = get_tenv cx /\
       lift_option_type (bind_arguments all_tenv args (vs ++ dflt_vs))
         "IntCall bind_arguments" s7 = (INL call_env,t7) /\
       lift_option_type (evaluate_type all_tenv ret) "IntCall eval ret" s8 = (INL rtv,t8) /\
       is_view = is_view_mut mut /\ lock_if_nr cx nr is_view s9 = (INL x'',t9) /\
       push_function (src,fn) call_env cx s10 = (INL cxf,t10) ==>
       ^frame_call_body cxf ss) /\
    (!s0 x t0 s1 ts t1 s2 tup t2 mut stup nr stup2 args sstup dflts sstup2 ret body
      s3 x' t3 s4 vs t4 needed_dflts cxd s5 prev t5 s6 x'' t6.
       type_check (~MEM (src,fn) cx.stk) "recursion" s0 = (INL x,t0) /\
       lift_option_type (get_module_code cx src) "IntCall get_module_code" s1 = (INL ts,t1) /\
       lift_option_type (lookup_callable_function cx.in_deploy fn ts)
         "IntCall lookup_function" s2 = (INL tup,t2) /\
       mut = FST tup /\ stup = SND tup /\ nr = FST stup /\ stup2 = SND stup /\
       args = FST stup2 /\ sstup = SND stup2 /\ dflts = FST sstup /\ sstup2 = SND sstup /\
       ret = FST sstup2 /\ body = SND sstup2 /\
       type_check (LENGTH es <= LENGTH args /\ LENGTH args - LENGTH es <= LENGTH dflts)
         "IntCall args length" s3 = (INL x',t3) /\ eval_exprs cx es s4 = (INL vs,t4) /\
       needed_dflts = DROP (LENGTH dflts - (LENGTH args - LENGTH es)) dflts /\
       cxd = cx with stk updated_by CONS (src,fn) /\ get_scopes s5 = (INL prev,t5) /\
       set_scopes [FEMPTY] s6 = (INL x'',t6) ==>
       ^frame_call_exprs cxd needed_dflts) /\
    (!s0 x t0 s1 ts t1 s2 tup t2 mut stup nr stup2 args sstup dflts sstup2 ret body
      s3 x' t3.
       type_check (~MEM (src,fn) cx.stk) "recursion" s0 = (INL x,t0) /\
       lift_option_type (get_module_code cx src) "IntCall get_module_code" s1 = (INL ts,t1) /\
       lift_option_type (lookup_callable_function cx.in_deploy fn ts)
         "IntCall lookup_function" s2 = (INL tup,t2) /\
       mut = FST tup /\ stup = SND tup /\ nr = FST stup /\ stup2 = SND stup /\
       args = FST stup2 /\ sstup = SND stup2 /\ dflts = FST sstup /\ sstup2 = SND sstup /\
       ret = FST sstup2 /\ body = SND sstup2 /\
       type_check (LENGTH es <= LENGTH args /\ LENGTH args - LENGTH es <= LENGTH dflts)
         "IntCall args length" s3 = (INL x',t3) ==>
       ^frame_call_exprs cx es) ==>
    !A R env st res st'.
      (well_typed_expr env (Call ty (IntCall abstract (src,fn)) es drv) \/
       ?vt. type_place_expr env (Call ty (IntCall abstract (src,fn)) es drv) = SOME vt) /\
      ^typed_state env cx st /\
      call_evaluation_safe cx (int_calls_expr (Call ty (IntCall abstract (src,fn)) es drv)) /\
      ^callable_closed cx A R /\
      ^safe_accesses A R (accesses_expr (Call ty (IntCall abstract (src,fn)) es drv))
        (int_calls_expr (Call ty (IntCall abstract (src,fn)) es drv)) /\
      eval_expr cx (Call ty (IntCall abstract (src,fn)) es drv) st = (res,st') ==>
      ^frame cx A st st'
Proof
  BETA_TAC >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "body_ih")
    (CONJUNCTS_THEN2 (mk_asm "defaults_ih") (mk_asm "arguments_ih"))) >>
  RULE_ASSUM_TAC (SIMP_RULE (pure_ss ++ boolSimps.UNWIND_ss)
    [frame_type_check_INL, lift_option_type_INL_eq, get_scopes_def,
     set_scopes_def, push_function_def, return_def, pairTheory.PAIR_EQ, sumTheory.INL_11,
     boolTheory.AND_CLAUSES]) >>
  simp_tac bool_ss [type_place_expr_Call_IntCall_NONE, optionTheory.NOT_NONE_SOME] >>
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac intcall_call_evaluation_safe_target_not_mem >>
  drule_then assume_tac intcall_call_evaluation_safe_args >>
  qpat_x_assum `well_typed_expr _ (Call _ (IntCall abstract _) _ _)` mp_tac >>
  rewrite_tac[Once vyperTypeSystemTheory.well_typed_expr_def] >> strip_tac >>
  qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_apply, ignore_bind_apply, LET_THM,
       type_check_def, assert_def, lift_option_type_def, return_def, raise_def,
       Excl "lock_if_nr_def", Excl "unlock_if_nr_def", Excl "is_view_mut_def"] >>
  Cases_on `get_module_code cx src` >> simp[return_def, raise_def]
  >- (strip_tac >> qexists_tac `[]` >> simp[]) >>
  rename1 `get_module_code cx src = SOME ts` >>
  Cases_on `lookup_callable_function cx.in_deploy fn ts` >> simp[return_def, raise_def]
  >- (strip_tac >> qexists_tac `[]` >> simp[]) >>
  rename1 `lookup_callable_function cx.in_deploy fn ts = SOME fdecl` >>
  PairCases_on `fdecl` >>
  qmatch_asmsub_rename_tac `lookup_callable_function cx.in_deploy fn ts =
    SOME (fmut,fnr,fparams,fdflts,fret,fbody)` >>
  reverse (Cases_on `LENGTH es <= LENGTH fparams /\ LENGTH fparams <= LENGTH es + LENGTH fdflts`) >>
  simp[return_def, raise_def] >- (strip_tac >> qexists_tac `[]` >> simp[]) >>
  map_every (fn lab => asm_x lab (mk_asm lab o
    SIMP_RULE (bool_ss ++ boolSimps.UNWIND_ss ++ pairSimps.PAIR_ss)
      [boolTheory.FORALL_SIMP, optionTheory.SOME_11, GSYM AND_IMP_INTRO]))
    ["body_ih","defaults_ih","arguments_ih"] >>
  qpat_x_assum `LENGTH es <= LENGTH fparams /\ _` strip_assume_tac >>
  drule_all_then strip_assume_tac (BETA_RULE frame_intcall_args_accesses) >>
  frame_intcall_preflight_tac "arguments_ih" >> disch_then (mk_asm "args_frame") >>
  Cases_on `eval_exprs cx es st` >>
  rename1 `eval_exprs cx es st = (args_res,args_st)` >>
  `^frame cx A st args_st` by
    (BETA_TAC >> asm_x "args_frame" (qspecl_then [`A`,`R`,`env`,`st`,`args_res`,`args_st`]
       (mp_tac o PURE_REWRITE_RULE [AND_IMP_INTRO])) >>
     (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (qpat_assum `!a b c d e f g h i. _ ==> _ /\ _ /\ _` mp_tac >>
        simp_tac bool_ss [CONJ_ASSOC, MEM_APPEND, DE_MORGAN_THM])))) >>
     simp_tac bool_ss [CONJ_ASSOC]) >>
  asm_x "args_frame" kall_tac >>
  pop_assum (mk_asm "args_prefix") >>
  reverse (Cases_on `args_res`)
  >- (simp_tac bool_ss [sumTheory.sum_case_def, pairTheory.pair_case_def, pairTheory.PAIR_EQ] >>
      strip_tac >> qpat_x_assum `args_st = st'` (SUBST_ALL_TAC o SYM) >>
      asm "args_prefix" (ACCEPT_TAC o BETA_RULE)) >>
  rename1 `eval_exprs cx es st = (INL arg_vals,args_st)` >>
  suspend "after_args"
QED

Resume finite_frame_intcall_case[after_args]:
  simp_tac bool_ss [sumTheory.sum_case_def, pairTheory.pair_case_def, get_scopes_def, return_def] >>
  qspecl_then [`cx`,`es`] (drule_all_then strip_assume_tac o CONJUNCT1)
    (cj 6 eval_scc_type_sound_results_mutual) >>
  `IS_SOME (FLOOKUP env.fn_sigs (src,fn))` by simp[] >>
  drule_all callable_body_typing_from_env_consistent >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `env_body` (qx_choose_then `ret_tv` (qx_choose_then `env_after`
      (fn th => map_every assume_tac (CONJUNCTS th)))))) >>
  drule_all intcall_default_env_side_conditions >>
  disch_then (qspec_then `fn` strip_assume_tac) >>
  `^callable_closed (cx with stk updated_by CONS (src,fn)) A R` by
    (BETA_TAC >> qpat_assum `!a b c d e f g h i. _ ==> _ /\ _ /\ _` mp_tac >>
     simp_tac (srw_ss()) [get_module_code_stk_irrelevant]) >>
  pop_assum (assume_tac o BETA_RULE) >>
  `^safe_accesses A R (accesses_exprs fdflts) (int_calls_exprs fdflts) /\
   ^safe_accesses A R (accesses_stmts fbody) (int_calls_stmts fbody)` by
    (qpat_assum `!a b c d e f g h i. _ ==> _ /\ _ /\ _` (qspecl_then
       [`src`,`fn`,`ts`,`fmut`,`fnr`,`fparams`,`fdflts`,`fret`,`fbody`] mp_tac) >>
     BETA_TAC >> simp[function_int_calls_def, MEM_APPEND, get_module_code_stk_irrelevant] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  qpat_x_assum `^safe_accesses A R (accesses_exprs fdflts) (int_calls_exprs fdflts)`
    (strip_assume_tac o BETA_RULE) >>
  frame_intcall_preflight_tac "defaults_ih" >> disch_then drule >>
  disch_then (mk_asm "defaults_frame") >>
  qabbrev_tac `nd = LENGTH fdflts - (LENGTH fparams - LENGTH es)` >>
  `LENGTH es + LENGTH fdflts - LENGTH fparams = nd` by
    (simp[Abbr `nd`] >> Omega.OMEGA_TAC) >>
  qpat_assum `LENGTH es + LENGTH fdflts - LENGTH fparams = nd` (rewrite_tac o single) >>
  drule_all intcall_call_evaluation_safe_needed_defaults >>
  disch_then (qspec_then `nd` assume_tac) >>
  `^safe_accesses A R (accesses_exprs (DROP nd fdflts)) (int_calls_exprs (DROP nd fdflts))` by
    (BETA_TAC >> irule (BETA_RULE frame_safe_accesses_DROP) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  pop_assum (strip_assume_tac o SIMP_RULE bool_ss []) >>
  `env_consistent (defaults_env env_body)
      (cx with stk updated_by CONS (src,fn)) (args_st with scopes := [FEMPTY])` by
    (irule defaults_env_empty_frame_consistent >> simp[]) >>
  `state_well_typed (args_st with scopes := [FEMPTY])` by
    (qpat_assum `state_well_typed args_st` mp_tac >>
     simp_tac (srw_ss()) [state_well_typed_def, scope_well_typed_def]) >>
  `well_typed_exprs (defaults_env env_body) (DROP nd fdflts)` by
    (irule well_typed_exprs_DROP >> first_assum ACCEPT_TAC) >>
  `accounts_well_typed (args_st with scopes := [FEMPTY]).accounts` by simp[] >>
  Cases_on `eval_exprs (cx with stk updated_by CONS (src,fn)) (DROP nd fdflts)
                       (args_st with scopes := [FEMPTY])` >>
  rename1 `eval_exprs _ _ (args_st with scopes := [FEMPTY]) = (dr,ds)` >>
  `^frame cx A args_st (ds with scopes := args_st.scopes)` by
    (BETA_TAC >> asm_x "defaults_frame" (qspecl_then [`A`,`R`,`defaults_env env_body`,
       `args_st with scopes := [FEMPTY]`,`dr`,`ds`] (mp_tac o PURE_REWRITE_RULE [AND_IMP_INTRO])) >>
     (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> (metisTools.METIS_TAC []))) >>
     simp_tac (srw_ss()) [oneline get_storage_def, CONJ_ASSOC]) >>
  pop_assum (mk_asm "dflt_frame" o BETA_RULE) >>
  asm_x "defaults_frame" kall_tac >>
  `^frame cx A st (ds with scopes := args_st.scopes)` by
    (BETA_TAC >> irule (BETA_RULE finite_frame_trans) >> qexists_tac `args_st` >>
     conj_tac >- asm "args_prefix" (ACCEPT_TAC o BETA_RULE) >> asm "dflt_frame" ACCEPT_TAC) >>
  pop_assum (mk_asm "call_prefix" o BETA_RULE) >>
  `finally (ignore_bind (set_scopes [FEMPTY])
      (eval_exprs (cx with stk updated_by CONS (src,fn)) (DROP nd fdflts)))
      (set_scopes args_st.scopes) args_st = (dr,ds with scopes := args_st.scopes)` by
    (simp[finally_def, ignore_bind_def, bind_def, set_scopes_def, return_def] >>
     Cases_on `dr` >> simp[raise_def]) >>
  qpat_assum `finally _ _ args_st = _` (rewrite_tac o single) >>
  reverse (Cases_on `dr`)
  >- (simp_tac bool_ss [sumTheory.sum_case_def, pairTheory.pair_case_def, pairTheory.PAIR_EQ] >>
      strip_tac >> qpat_x_assum `(ds with scopes := args_st.scopes) = st'` (SUBST_ALL_TAC o SYM) >>
      asm "call_prefix" ACCEPT_TAC) >>
  rename1 `eval_exprs _ _ (args_st with scopes := [FEMPTY]) = (INL dflt_vals,ds)` >>
  suspend "after_defaults"
QED

Resume finite_frame_intcall_case[after_defaults]:
  simp_tac bool_ss [sumTheory.sum_case_def, pairTheory.pair_case_def] >>
  qspecl_then [`cx with stk updated_by CONS (src,fn)`,`DROP nd fdflts`]
    (drule_all_then strip_assume_tac o CONJUNCT1) (cj 6 eval_scc_type_sound_results_mutual) >>
  Cases_on `bind_arguments (get_tenv cx) fparams (arg_vals ++ dflt_vals)` >>
  simp_tac bool_ss [optionTheory.option_case_def, raise_def, return_def,
    sumTheory.sum_case_def, pairTheory.pair_case_def, pairTheory.PAIR_EQ]
  >- (strip_tac >> qpat_x_assum `(ds with scopes := args_st.scopes) = st'` (SUBST_ALL_TAC o SYM) >>
      asm "call_prefix" ACCEPT_TAC) >>
  rename1 `bind_arguments _ _ _ = SOME call_env` >>
  qpat_assum `evaluate_type (get_tenv cx) fret = SOME ret_tv` (rewrite_tac o single) >>
  simp_tac bool_ss [optionTheory.option_case_def, return_def, sumTheory.sum_case_def, pairTheory.pair_case_def] >>
  pure_rewrite_tac[GSYM is_view_mut_def, GSYM lock_if_nr_def] >>
  Cases_on `lock_if_nr cx fnr (is_view_mut fmut) (ds with scopes := args_st.scopes)` >>
  rename1 `lock_if_nr _ _ _ _ = (lr,ls)` >>
  `^frame cx A st ls` by
    (BETA_TAC >> irule (BETA_RULE finite_frame_trans) >>
     qexists_tac `ds with scopes := args_st.scopes` >>
     conj_tac >- asm "call_prefix" ACCEPT_TAC >>
     drule_then MATCH_ACCEPT_TAC (BETA_RULE frame_call_lock)) >>
  pop_assum (mk_asm "lock_prefix" o BETA_RULE) >>
  reverse (Cases_on `lr`)
  >- (simp_tac bool_ss [sumTheory.sum_case_def, pairTheory.pair_case_def, pairTheory.PAIR_EQ] >>
      strip_tac >> qpat_x_assum `ls = st'` (SUBST_ALL_TAC o SYM) >>
      asm "lock_prefix" ACCEPT_TAC) >>
  rename1 `lock_if_nr _ _ _ _ = (INL lu,ls)` >> Cases_on `lu` >>
  simp_tac bool_ss [sumTheory.sum_case_def, pairTheory.pair_case_def, push_function_def, return_def] >>
  drule_then assume_tac vyperTypeBindArgumentsTheory.bind_arguments_scope_well_typed_from_success >>
  `state_well_typed (ds with scopes := args_st.scopes)` by
    (qpat_assum `state_well_typed ds` mp_tac >> qpat_assum `state_well_typed args_st` mp_tac >>
     simp_tac (srw_ss()) [state_well_typed_def]) >>
  `accounts_well_typed (ds with scopes := args_st.scopes).accounts` by simp[] >>
  `env_scopes_consistent env_body (cx with stk updated_by CONS (src,fn))
      ((ds with scopes := args_st.scopes) with scopes := [call_env])` by
    (irule vyperTypeBindArgumentsTheory.bind_arguments_env_scopes_consistent >>
     qexistsl_tac [`fparams`,`get_tenv cx`,`arg_vals ++ dflt_vals`] >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[get_tenv_def])) >>
  `env_immutables_consistent env_body (cx with stk updated_by CONS (src,fn))
      (ds with scopes := args_st.scopes)` by
    (qpat_assum `env_consistent (defaults_env env_body) _ ds` mp_tac >>
     simp_tac (srw_ss()) [env_consistent_def, vyperTypeSystemTheory.defaults_env_def,
                         env_immutables_consistent_def] >>
     strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `lock_if_nr _ _ _ _ = (INL (),ls)`
    (assume_tac o REWRITE_RULE [lock_if_nr_def]) >>
  qspecl_then [`env`,`env_body`,`cx`]
    (fn th => qpat_assum `env_body.current_src = src` (fn eq =>
      drule_all_then strip_assume_tac (REWRITE_RULE [eq] th)))
    intcall_live_pushed_body_preconditions >>
  suspend "run_body"
QED

Resume finite_frame_intcall_case[run_body]:
  drule_all_then assume_tac intcall_call_evaluation_safe_body >>
  qpat_x_assum `^safe_accesses A R (accesses_stmts fbody) (int_calls_stmts fbody)`
    (strip_assume_tac o BETA_RULE) >>
  frame_intcall_preflight_tac "body_ih" >> disch_then drule >>
  qpat_assum `Abbrev (nd = _)` (fn th => disch_then
    (drule o PURE_REWRITE_RULE [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
  ntac 3 (disch_then drule) >> disch_then (mk_asm "body_frame") >>
  Cases_on `eval_stmts (cx with stk updated_by CONS (src,fn)) fbody (ls with scopes := [call_env])` >>
  rename1 `eval_stmts _ _ (ls with scopes := [call_env]) = (body_res,bs)` >>
  `^frame cx A ls (bs with scopes := args_st.scopes)` by
    (BETA_TAC >> asm_x "body_frame" (qspecl_then [`A`,`R`,`env_body`,`fret`,`env_after`,
      `ls with scopes := [call_env]`,`body_res`,`bs`] (mp_tac o PURE_REWRITE_RULE [AND_IMP_INTRO])) >>
     (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
        (qpat_assum `!a b c d e f g h i. _ ==> _ /\ _ /\ _` mp_tac >>
         simp_tac (srw_ss()) [CONJ_ASSOC, get_module_code_stk_irrelevant])))) >>
     simp_tac (srw_ss()) [oneline get_storage_def, CONJ_ASSOC]) >>
  `^frame cx A st (bs with scopes := args_st.scopes)` by
    (BETA_TAC >> irule (BETA_RULE finite_frame_trans) >> qexists_tac `ls` >>
     conj_tac >- asm "lock_prefix" ACCEPT_TAC >> first_assum (ACCEPT_TAC o BETA_RULE)) >>
  pop_assum (assume_tac o BETA_RULE) >>
  pure_rewrite_tac[frame_intcall_unlock_refold] >>
  BasicProvers.TOP_CASE_TAC >>
  rename1 `finally_unless_halt _ _ (ls with scopes := [call_env]) = (final_res,final_st)` >>
  drule_all_then (mk_asm "finished") (BETA_RULE frame_intcall_cleanup) >>
  reverse (Cases_on `final_res`)
  >- (simp_tac bool_ss [sumTheory.sum_case_def, pairTheory.pair_case_def, pairTheory.PAIR_EQ] >>
      strip_tac >> qpat_x_assum `final_st = st'` (SUBST_ALL_TAC o SYM) >> asm "finished" ACCEPT_TAC) >>
  rename1 `finally_unless_halt _ _ _ = (INL rv,final_st)` >>
  simp_tac bool_ss [sumTheory.sum_case_def, pairTheory.pair_case_def] >>
  Cases_on `safe_cast ret_tv rv` >>
  simp_tac bool_ss [optionTheory.option_case_def, return_def, raise_def,
    sumTheory.sum_case_def, pairTheory.pair_case_def, pairTheory.PAIR_EQ] >>
  strip_tac >> qpat_x_assum `final_st = st'` (SUBST_ALL_TAC o SYM) >> asm "finished" ACCEPT_TAC
QED

Finalise finite_frame_intcall_case[local]

val frame_expr_case = ``\cx e.
  !A R env st res st'.
    (well_typed_expr env e \/ ?vt. type_place_expr env e = SOME vt) /\
    ^typed_state env cx st /\ call_evaluation_safe cx (int_calls_expr e) /\
    ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_expr e) (int_calls_expr e) /\
    eval_expr cx e st = (res,st') ==> ^frame cx A st st'``;

Theorem frame_expr_post_typed[local]:
  eval_expr cx e st = (res,st') ==>
  !env. (well_typed_expr env e \/ ?vt. type_place_expr env e = SOME vt) /\
  ^typed_state env cx st /\ call_evaluation_safe cx (int_calls_expr e) ==>
  ^typed_state env cx st'
Proof
  simp[] >> rpt strip_tac >>
  qspecl_then [`cx`,`e`] (drule_all o CONJUNCT1)
    (cj 5 eval_scc_type_sound_results_mutual) >> strip_tac >> metis_tac[]
QED

val frame_use_expr_ih = fn lab =>
  BETA_TAC >> asm lab (irule o BETA_RULE) >>
  goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac
    >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
  qexists_tac `env` >> simp[];

Theorem frame_switch_BoolV[local]:
  (!r s'. f st = (r,s') ==> ^frame cx A st s') /\
  (!r s'. g st = (r,s') ==> ^frame cx A st s') /\
  switch_BoolV cx pv f g st = (res,st') ==> ^frame cx A st st'
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `switch_BoolV _ _ _ _ _ = _` mp_tac >>
  simp[switch_BoolV_def, bind_def] >>
  Cases_on `read_result cx pv st` >>
  drule read_result_state >> strip_tac >> gvs[] >>
  rename1 `read_result _ _ ss = (rr,ss)` >> reverse (Cases_on `rr`) >> simp[]
  >- (strip_tac >> qexists_tac `[]` >> simp[]) >>
  IF_CASES_TAC >- (simp[] >> metis_tac[]) >>
  IF_CASES_TAC >- (simp[] >> metis_tac[]) >>
  simp[raise_def] >> strip_tac >> qexists_tac `[]` >> simp[]
QED

Theorem frame_ifexp_typing[local]:
  (well_typed_expr env (IfExp ty c yes no) \/
   ?vt. type_place_expr env (IfExp ty c yes no) = SOME vt) ==>
  well_typed_expr env c /\ well_typed_expr env yes /\ well_typed_expr env no
Proof
  simp[type_place_expr_IfExp_NONE, Once vyperTypeSystemTheory.well_typed_expr_def]
QED

Theorem finite_frame_ifexp_case[local]:
  !cx ty c yes no.
  ((!s pv t. eval_expr cx c s = (INL pv,t) ==> ^frame_expr_case cx yes) /\
   (!s pv t. eval_expr cx c s = (INL pv,t) ==> ^frame_expr_case cx no) /\
   ^frame_expr_case cx c) ==> ^frame_expr_case cx (IfExp ty c yes no)
Proof
  BETA_TAC >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "yes_ih")
    (CONJUNCTS_THEN2 (mk_asm "no_ih") (mk_asm "cond_ih"))) >>
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (strip_assume_tac o MATCH_MP frame_ifexp_typing)
    strip_assume_tac) >>
  qpat_x_assum `!src fn ts mut nr args dflts ret body. MEM (src,fn) R /\ _ ==> _`
    (mk_asm "closure") >>
  gvs[accesses_expr_def, int_calls_expr_def] >>
  drule_then assume_tac call_evaluation_safe_append_right >>
  imp_res_tac call_evaluation_safe_append_left >>
  imp_res_tac call_evaluation_safe_append_right >>
  `call_evaluation_safe cx (int_calls_expr c)` by
    metis_tac[call_evaluation_safe_append_left] >>
  Cases_on `eval_expr cx c st` >> rename1 `eval_expr cx c st = (cr,s1)` >>
  `^frame cx A st s1` by frame_use_expr_ih "cond_ih" >>
  pop_assum (mk_asm "prefix") >> asm_x "cond_ih" kall_tac >>
  qpat_x_assum `eval_expr _ (IfExp _ _ _ _) _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def] >> reverse (Cases_on `cr`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  rename1 `eval_expr cx c st = (INL pv,s1)` >>
  Cases_on `switch_BoolV cx pv (eval_expr cx yes) (eval_expr cx no) s1` >>
  rename1 `switch_BoolV _ _ _ _ _ = (r2,s2)` >> simp[] >> strip_tac >>
  `st' = s2` by
    (fs[switch_BoolV_def, bind_def, COND_RATOR, return_def, raise_def, AllCaseEqs()] >>
     gvs[bind_def, COND_RATOR, return_def, AllCaseEqs()] >>
     imp_res_tac read_result_state >> imp_res_tac conditional_result_state >> gvs[]) >>
  qpat_x_assum `st' = s2` SUBST_ALL_TAC >>
  `^typed_state env cx s1` by
    (BETA_TAC >> drule (BETA_RULE frame_expr_post_typed) >>
     disch_then (qspec_then `env` mp_tac) >> simp[]) >>
  pop_assum (STRIP_ASSUME_TAC o BETA_RULE) >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `s1` >>
  conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE) >>
  irule (BETA_RULE (INST_TYPE [alpha |-> ``:eval_result``] frame_switch_BoolV)) >>
  qexistsl_tac [`eval_expr cx yes`,`eval_expr cx no`,`pv`,`r2`] >> simp[] >>
  conj_tac
  >- (rpt gen_tac >> disch_tac >>
      asm_x "yes_ih" drule >> disch_then (mk_asm "branch") >> frame_use_expr_ih "branch") >>
  rpt gen_tac >> disch_tac >>
  asm_x "no_ih" drule >> disch_then (mk_asm "branch") >> frame_use_expr_ih "branch"
QED

Theorem frame_subscript_typing[local]:
  (well_typed_expr env (Subscript ty e idx) \/
   ?vt. type_place_expr env (Subscript ty e idx) = SOME vt) ==>
  well_typed_expr env idx /\ (well_typed_expr env e \/ ?vt. type_place_expr env e = SOME vt)
Proof
  simp_tac (srw_ss()) [Ntimes vyperTypeSystemTheory.well_typed_expr_def 2, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem frame_subscript_early_state[local]:
  (if subscript_reads_base cx e idx then
     bind (read_result cx pv) (\v. return (Value v))
   else return pv) st = (r,st') ==> st' = st
Proof
  Cases_on `subscript_reads_base cx e idx` >>
  simp[bind_def, return_def, AllCaseEqs()] >> metis_tac[read_result_state]
QED

Theorem finite_frame_subscript_case[local]:
  !cx ty e idx.
  ((!s pv t s1 pv1 t1. eval_expr cx e s = (INL pv,t) /\
      (if subscript_reads_base cx e idx then
         bind (read_result cx pv) (\v. return (Value v))
       else return pv) s1 = (INL pv1,t1) ==> ^frame_expr_case cx idx) /\
   ^frame_expr_case cx e) ==> ^frame_expr_case cx (Subscript ty e idx)
Proof
  BETA_TAC >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "index_ih") (mk_asm "base_ih")) >>
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 assume_tac (mk_asm "base_typed") o MATCH_MP frame_subscript_typing)
    strip_assume_tac) >>
  qpat_x_assum `!src fn ts mut nr args dflts ret body. MEM (src,fn) R /\ _ ==> _`
    (mk_asm "closure") >>
  gvs[accesses_expr_def, int_calls_expr_def] >>
  drule_then assume_tac call_evaluation_safe_append_left >>
  drule_then assume_tac call_evaluation_safe_append_right >>
  asm_x "base_typed" assume_tac >>
  Cases_on `eval_expr cx e st` >> rename1 `eval_expr cx e st = (r1,s1)` >>
  `^frame cx A st s1` by frame_use_expr_ih "base_ih" >>
  pop_assum (mk_asm "prefix") >> asm_x "base_ih" kall_tac >>
  qpat_x_assum `eval_expr _ (Subscript _ _ _) _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def] >> reverse (Cases_on `r1`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  rename1 `eval_expr _ _ _ = (INL base_pv,_)` >>
  Cases_on `(if subscript_reads_base cx e idx then
    bind (read_result cx base_pv) (\v. return (Value v)) else return base_pv) s1` >>
  rename1 `_ s1 = (early_res,early_st)` >>
  drule frame_subscript_early_state >> disch_then SUBST_ALL_TAC >>
  reverse (Cases_on `early_res`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  rename1 `(if _ then _ else _) _ = (INL early_pv,_)` >> strip_tac >>
  asm_x "index_ih" (qspecl_then [`st`,`base_pv`,`s1`,`s1`,`early_pv`,`s1`] mp_tac) >>
  asm_rewrite_tac [] >> disch_then (mk_asm "index_ih") >>
  `^typed_state env cx s1` by
    (BETA_TAC >> drule (BETA_RULE frame_expr_post_typed) >>
     disch_then (qspec_then `env` mp_tac) >> simp[]) >>
  pop_assum (STRIP_ASSUME_TAC o BETA_RULE) >>
  Cases_on `eval_expr cx idx s1` >> rename1 `eval_expr cx idx s1 = (r2,s2)` >>
  `^frame cx A s1 s2` by frame_use_expr_ih "index_ih" >>
  pop_assum (mk_asm "suffix") >> asm_x "index_ih" kall_tac >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `s1` >>
  conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE) >>
  qpat_x_assum `_ = (res,st')` mp_tac >> reverse (Cases_on `r2`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "suffix" (ACCEPT_TAC o BETA_RULE)) >>
  rename1 `eval_expr _ idx _ = (INL index_pv,s2)` >>
  Cases_on `read_result cx index_pv s2` >>
  drule read_result_state >> disch_then SUBST_ALL_TAC >>
  rename1 `read_result _ _ _ = (ir,_)` >> reverse (Cases_on `ir`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "suffix" (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >> drule vyperPlaceFramesTheory.select_result_state >>
  disch_then SUBST1_TAC >> asm "suffix" (mp_tac o BETA_RULE) >> simp[]
QED

val frame_stmts_case = ``\cx ss. !A R env ret_ty env' st res st'.
  type_stmts env ret_ty ss = SOME env' /\ ^typed_state env cx st /\
  call_evaluation_safe cx (int_calls_stmts ss) /\ ^callable_closed cx A R /\
  ^safe_accesses A R (accesses_stmts ss) (int_calls_stmts ss) /\
  eval_stmts cx ss st = (res,st') ==> ^frame cx A st st'``;

val frame_for_case = ``\cx tyv id body cur vs. !A R env ret_ty ty env_after st res st'.
  evaluate_type env.type_defs ty = SOME tyv /\
  (∃sty stv. type_widens_to env.type_defs sty ty /\
    evaluate_type env.type_defs sty = SOME stv /\
    EVERY (iterator_result_typed stv) vs) /\
  id NOTIN FDOM env.var_types /\
  type_stmts (extend_local env id ty F) ret_ty body = SOME env_after /\
  ^typed_state env cx st /\ call_evaluation_safe cx (int_calls_stmts body) /\
  ^callable_closed cx A R /\
  ^safe_accesses A R (accesses_stmts body) (int_calls_stmts body) /\
  eval_for cx tyv id body cur vs st = (res,st') ==> ^frame cx A st st'``;

val frame_loop_cleanup = ``\cx body.
  finally (try (ignore_bind (eval_stmts cx body) (return F)) handle_loop_exception)
    pop_scope``;

Theorem frame_loop_push_typed[local]:
  ^typed_state env cx st /\ id NOTIN FDOM env.var_types /\
  evaluate_type env.type_defs ty = SOME tyv /\ value_has_type tyv v /\
  push_scope_with_var id tyv v st = (INL (),sp) ==>
  ^typed_state (extend_local env id ty F) cx sp
Proof
  simp[push_scope_with_var_def, return_def] >> strip_tac >> gvs[] >>
  conj_tac
  >- (`env.type_defs = get_tenv cx` by
        fs[env_consistent_def, env_context_consistent_def] >>
      irule vyperTypeEnvPreservationTheory.push_scope_with_var_env_consistent >>
      gvs[]) >>
  irule for_cons_pushed_state_well_typed >> simp[] >>
  metis_tac[vyperTypeValuesTheory.evaluate_type_well_formed_type_value]
QED

Theorem frame_loop_pop_typed[local]:
  env_consistent env cx st /\ id NOTIN FDOM env.var_types /\
  push_scope_with_var id tyv v st = (INL (),sp) /\
  ^typed_state (extend_local env id ty F) cx sp /\
  type_stmts (extend_local env id ty F) ret_ty bdy = SOME env_after /\
  call_evaluation_safe cx (int_calls_stmts bdy) /\
  eval_stmts cx bdy sp = (rb,sb) ==>
  ^typed_state env cx (sb with scopes := TL sb.scopes)
Proof
  BETA_TAC >> strip_tac >>
  drule_all (cj 2 eval_scc_type_sound_results_mutual) >> strip_tac >>
  gvs[push_scope_with_var_def, return_def] >>
  `env_maps_wf env` by metis_tac[vyperTypeEnvExtensionTheory.env_consistent_env_maps_wf] >>
  conj_tac
  >- (Cases_on `rb` >> gvs[]
      >- (irule for_body_env_consistent_after_pop >>
          simp[] >> goal_assum (drule_at Any) >> metis_tac[]) >>
      irule for_body_env_extends_consistent_after_pop >>
      simp[] >> goal_assum (drule_at Any) >> metis_tac[]) >>
  irule vyperTypeScopePopTheory.scope_bracket_preserves_swt >>
  simp[] >> goal_assum (drule_at Any) >> simp[]
QED

Theorem frame_loop_cleanup_state[local]:
  push_scope_with_var id tyv v st = (INL (),sp) /\
  ^frame_loop_cleanup cx bdy sp = (rl,sl) ==>
  ?rb sb. eval_stmts cx bdy sp = (rb,sb) /\ sl = sb with scopes := TL sb.scopes
Proof
  simp[push_scope_with_var_def, return_def, ignore_bind_def] >> strip_tac >>
  qpat_assum `_ = sp` (assume_tac o SYM) >>
  drule for_body_decompose_for_cons_pushed >> rewrite_tac[ignore_bind_def] >>
  disch_then drule >> metis_tac[]
QED

Theorem frame_loop_push_pop_storage[local]:
  push_scope_with_var id tyv v st = (INL (),sp) /\
  ^frame cx A sp sb ==> ^frame cx A st (sb with scopes := TL sb.scopes)
Proof
  simp[push_scope_with_var_def, return_def] >> strip_tac >>
  gvs[oneline get_storage_def] >> qexists_tac `ws` >>
  simp[] >> first_assum ACCEPT_TAC
QED

Theorem finite_frame_for_cons_case[local]:
  !cx tyv id body cur r vs.
  ((!sg more tg s0 v s1 s x t u broke w.
      for_index_in_bounds cx cur (LENGTH vs) sg = (INL more,tg) /\ ~~more /\
      read_result cx r s0 = (INL v,s1) /\
      push_scope_with_var id tyv v s = (INL x,t) /\
      ^frame_loop_cleanup cx body u = (INL broke,w) /\ ~broke ==>
      ^frame_for_case cx tyv id body cur vs) /\
   (!sg more tg s0 v s1 s x t.
      for_index_in_bounds cx cur (LENGTH vs) sg = (INL more,tg) /\ ~~more /\
      read_result cx r s0 = (INL v,s1) /\
      push_scope_with_var id tyv v s = (INL x,t) ==> ^frame_stmts_case cx body)) ==>
  ^frame_for_case cx tyv id body cur (r::vs)
Proof
  BETA_TAC >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "tail_ih") (mk_asm "body_ih")) >>
  rpt gen_tac >> rewrite_tac[EVERY_DEF] >> strip_tac >>
  Cases_on `for_index_in_bounds cx cur (LENGTH vs) st` >>
  rename1 `for_index_in_bounds cx cur (LENGTH vs) st = (test,mid)` >>
  drule for_index_in_bounds_state >> disch_then SUBST_ALL_TAC >>
  reverse (Cases_on `test = INL T`)
  >- (drule_all eval_for_stop_state >> disch_then SUBST_ALL_TAC >>
      ACCEPT_TAC (BETA_RULE finite_frame_refl)) >>
  qpat_x_assum `test = INL T` SUBST_ALL_TAC >>
  Cases_on `read_result cx r st` >> rename1 `read_result cx r st = (rd,sr)` >>
  drule read_result_state >> disch_then SUBST_ALL_TAC >>
  reverse (Cases_on `rd`)
  >- (drule_all eval_for_cons_read_error >> strip_tac >> gvs[] >>
      qexists_tac `[]` >> simp[]) >>
  rename1 `read_result cx r st = (INL v,st)` >>
  rename1 `type_stmts (extend_local env id ty F) ret_ty bdy = SOME env_after` >>
  `value_has_type stv v` by (drule_all iterator_result_read_typed >> simp[]) >>
  `value_has_type tyv v` by
    metis_tac[vyperTypeArgFitsTheory.type_widens_to_value_has_type,
              optionTheory.SOME_11] >>
  qabbrev_tac `sp = st with scopes updated_by
    CONS (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>))` >>
  `push_scope_with_var id tyv v st = (INL (),sp)` by
    simp[push_scope_with_var_def, return_def, Abbr `sp`] >>
  `^typed_state (extend_local env id ty F) cx sp` by
    (BETA_TAC >> irule (BETA_RULE frame_loop_push_typed) >>
     simp[] >> qexistsl_tac [`st`,`v`] >> simp[]) >>
  pop_assum (strip_assume_tac o BETA_RULE) >>
  Cases_on `^frame_loop_cleanup cx bdy sp` >>
  qpat_x_assum `^frame_loop_cleanup cx bdy sp = _` (assume_tac o BETA_RULE) >>
  rename1 `finally _ pop_scope sp = (rl,sl)` >>
  drule_all (BETA_RULE frame_loop_cleanup_state) >> strip_tac >>
  `^frame cx A sp sb` by
    (BETA_TAC >> asm_x "body_ih" (qspecl_then [`st`,`T`,`st`,`st`,`v`,`st`,`st`,`()`,`sp`] mp_tac) >>
     (impl_tac >- simp[]) >>
     disch_then (qspecl_then [`A`,`R`,`extend_local env id ty F`,`ret_ty`,
       `env_after`,`sp`,`rb`,`sb`] mp_tac) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]) >>
  `^frame cx A st sl` by
    (qpat_assum `sl = _` SUBST1_TAC >> drule_all frame_loop_push_pop_storage >>
     disch_then ACCEPT_TAC) >>
  pop_assum (mk_asm "prefix" o BETA_RULE) >>
  qpat_x_assum `sl = _` (mk_asm "popped") >>
  qpat_x_assum `eval_for _ _ _ _ _ (_::_) _ = _` mp_tac >>
  drule_all eval_for_cons_read >> disch_then (fn th => simp[th,ignore_bind_apply,bind_apply]) >>
  reverse (Cases_on `rl`) >> simp[]
  >- (strip_tac >> qpat_x_assum `sl = st'` (SUBST_ALL_TAC o SYM) >>
      asm "prefix" ACCEPT_TAC) >>
  rename1 `finally _ pop_scope sp = (INL broke,sl)` >>
  Cases_on `broke` >> simp[return_def]
  >- (strip_tac >> qpat_x_assum `sl = st'` (SUBST_ALL_TAC o SYM) >>
      asm "prefix" ACCEPT_TAC) >>
  strip_tac >>
  `^typed_state env cx sl` by
    (asm "popped" SUBST1_TAC >> drule_all (BETA_RULE frame_loop_pop_typed) >> simp[]) >>
  pop_assum (strip_assume_tac o BETA_RULE) >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `sl` >>
  conj_tac >- asm "prefix" ACCEPT_TAC >>
  asm_x "tail_ih" (qspecl_then [`st`,`T`,`st`,`st`,`v`,`st`,`st`,`()`,`sp`,`sp`,`F`,`sl`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qspecl_then [`A`,`R`,`env`,`ret_ty`,`ty`,`env_after`,`sl`,`res`,`st'`] mp_tac) >>
  (impl_tac >- (
    SUBGOAL_THEN ``∃source_ty source_tv.
      type_widens_to env.type_defs source_ty ty /\
      evaluate_type env.type_defs source_ty = SOME source_tv /\
      EVERY (iterator_result_typed source_tv) vs`` assume_tac
    >- (qexistsl_tac [`sty`, `stv`] >> simp[]) >>
    rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]
QED

Theorem frame_extend_word_boundary[local]:
  ^frame_extend_word_contract
Proof
  rpt gen_tac >> MATCH_ACCEPT_TAC storage_extend_place_word_frame
QED

Theorem evaluate_finite_frame:
  (!cx s. !A R env ret_ty env' st res st'.
    type_stmt env ret_ty s = SOME env' /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_stmt s) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_stmt s) (int_calls_stmt s) /\
    eval_stmt cx s st = (res,st') ==> ^frame cx A st st') /\
  (!cx ss. !A R env ret_ty env' st res st'.
    type_stmts env ret_ty ss = SOME env' /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_stmts ss) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_stmts ss) (int_calls_stmts ss) /\
    eval_stmts cx ss st = (res,st') ==> ^frame cx A st st') /\
  (!cx it. !A R env ty st res st'.
    well_typed_iterator env ty it /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_iterator it) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_iterator it) (int_calls_iterator it) /\
    eval_iterator cx it st = (res,st') ==> ^frame cx A st st') /\
  (!cx tyv id body cur vs. !A R env ret_ty ty env_after st res st'.
    evaluate_type env.type_defs ty = SOME tyv /\
    (∃sty stv. type_widens_to env.type_defs sty ty /\
      evaluate_type env.type_defs sty = SOME stv /\
      EVERY (iterator_result_typed stv) vs) /\
    id NOTIN FDOM env.var_types /\
    type_stmts (extend_local env id ty F) ret_ty body = SOME env_after /\
    ^typed_state env cx st /\ call_evaluation_safe cx (int_calls_stmts body) /\
    ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_stmts body) (int_calls_stmts body) /\
    eval_for cx tyv id body cur vs st = (res,st') ==> ^frame cx A st st') /\
  (!cx e. !A R env st res st'.
    (well_typed_expr env e \/ ?vt. type_place_expr env e = SOME vt) /\
    ^typed_state env cx st /\ call_evaluation_safe cx (int_calls_expr e) /\
    ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_expr e) (int_calls_expr e) /\
    eval_expr cx e st = (res,st') ==> ^frame cx A st st') /\
  (!cx es. !A R env st res st'.
    well_typed_exprs env es /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_exprs es) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_exprs es) (int_calls_exprs es) /\
    eval_exprs cx es st = (res,st') ==> ^frame cx A st st') /\
  (!cx bt. !A R env vt st res st'.
    type_place_target env bt = SOME vt /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_target bt) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_target bt) (int_calls_target bt) /\
    eval_base_place cx bt st = (res,st') ==> ^frame cx A st st') /\
  (!cx bt. !A R env ty st res st'.
    well_typed_target env bt ty /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_target bt) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_target bt) (int_calls_target bt) /\
    eval_target_place cx bt st = (res,st') ==> ^frame cx A st st') /\
  (!cx g v. !A R env ty st res st'.
    well_typed_atarget env g ty /\ value_runtime_typed env ty v /\
    ^typed_state env cx st /\ call_evaluation_safe cx (int_calls_atarget g) /\
    ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_atarget g) (int_calls_atarget g) /\
    assign_tuple_targets cx g v st = (res,st') ==> ^frame cx A st st') /\
  (!cx gs vs. !A R env tys st res st'.
    LIST_REL (\g ty. well_typed_atarget env g ty) gs tys /\
    LIST_REL (value_runtime_typed env) tys vs /\ ^typed_state env cx st /\
    call_evaluation_safe cx (int_calls_atargets gs) /\ ^callable_closed cx A R /\
    ^safe_accesses A R (accesses_atargets gs) (int_calls_atargets gs) /\
    assign_tuple_target_list cx gs vs st = (res,st') ==> ^frame cx A st st')
Proof
  pure_rewrite_tac[finite_frame_base_reference_predicate] >>
  ho_match_mp_tac evaluate_ind >> rpt conj_tac >>
  (* Route by the executed evaluator in the final antecedent, not by an
     evaluator mentioned in a recursive hypothesis or a typing alternative. *)
  (fn (g as (_,w)) =>
    let
      fun head tm = #Name (dest_thy_const (#1 (strip_comb tm)))
      fun final_pre tm =
        let val (p,q) = dest_imp (#2 (strip_forall tm))
        in if is_forall q orelse is_imp q then final_pre q else p end
      fun outer tm = is_eq tm andalso
        let val (h,args) = strip_comb (lhs tm)
        in case head h of
          "eval_for" => length args = 7
        | "assign_tuple_targets" => length args = 4
        | "assign_tuple_target_list" => length args = 4
        | n => List.exists (fn k => k = n)
            ["eval_stmt", "eval_stmts", "eval_iterator", "eval_expr", "eval_exprs",
             "eval_target_reference", "eval_target_place"] andalso length args = 3
        end handle HOL_ERR _ => false
      val (h,args) = case List.filter outer (strip_conj (final_pre w)) of
          [eq] => strip_comb (lhs eq)
        | _ => raise Fail "Expected one outer frame evaluator equation"
      val arg = el 2 args
      val hold = suspend
      fun use th = BETA_TAC >> MATCH_ACCEPT_TAC (BETA_RULE th)
      val neutral = rpt gen_tac >>
        simp[Once evaluate_def, return_def, raise_def] >>
        rpt strip_tac >> gvs[] >> qexists_tac `[]` >> simp[]
      val return_value = rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
        gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def,
            accesses_expr_def, int_calls_expr_def,
            Once evaluate_def, bind_def, raise_def, AllCaseEqs()] >>
        imp_res_tac read_result_state >> gvs[] >>
        first_x_assum irule >> goal_assum (drule_at Any) >> simp[] >>
        (conj_tac >- (qexists_tac `R` >> conj_tac
          >- first_assum ACCEPT_TAC >> simp[])) >> qexists_tac `env` >> simp[]
      val risky = rpt gen_tac >> rpt strip_tac >>
        qpat_x_assum `^safe_accesses A R (accesses_expr _) _` mp_tac >>
        simp[accesses_expr_def, risky_call_target_def]
      fun unknown n = FAIL_TAC ("Unclassified frame evaluator equation: " ^ n)
      fun by_list xs nil_case cons_case =
        if listSyntax.is_nil xs then nil_case
        else if listSyntax.is_cons xs then cons_case
        else unknown (term_to_string xs)
      fun stmt s = case head s of
          "Pass" => neutral | "Continue" => neutral | "Break" => neutral
        | "Return" => if head (hd (snd (strip_comb s))) = "NONE" then neutral
                      else return_value
        | "Raise" => (case head (hd (snd (strip_comb s))) of
            "RaiseBare" => neutral | "RaiseUnreachable" => neutral
          | "RaiseReason" => hold "raise_reason" | "RaiseCustomError" => hold "raise_custom"
          | n => unknown n)
        | "Assert" => (case head (el 2 (snd (strip_comb s))) of
            "AssertBare" => hold "assert_bare" | "AssertUnreachable" => hold "assert_bare"
          | "AssertReason" => hold "assert_reason" | "AssertCustomError" => hold "assert_custom"
          | n => unknown n)
        | "Log" => hold "stmt_log" | "AnnAssign" => hold "stmt_annassign"
        | "If" => hold "stmt_if" | "For" => hold "stmt_for" | "Expr" => hold "stmt_expr"
        | "Append" => use finite_frame_append_case
        | "Extend" => use (MATCH_MP (BETA_RULE finite_frame_extend_case)
                              frame_extend_word_boundary)
        | "Assign" => (case head (hd (snd (strip_comb s))) of
            "BaseTarget" => hold "assign_base" | "TupleTarget" => hold "assign_tuple"
          | n => unknown n)
        | "AugAssign" => hold "augassign"
        | n => unknown n
      fun expr e = case head e of
          "Name" => hold "expr_name" | "TopLevelName" => hold "expr_global"
        | "FlagMember" => hold "expr_flag" | "Literal" => hold "expr_literal"
        | "Attribute" => hold "expr_attr" | "StructLit" => hold "expr_struct"
        | "TypeBuiltin" => hold "expr_typebuiltin" | "Builtin" => hold "expr_builtin"
        | "IfExp" => use finite_frame_ifexp_case | "Subscript" => use finite_frame_subscript_case
        | "Pop" => hold "pop"
        | "Call" => (case head (el 2 (snd (strip_comb e))) of
            "IntCall" => use finite_frame_intcall_case
          | "RawLog" => hold "rawlog" | "RawRevert" => hold "rawrevert"
          | "SelfDestructTarget" => hold "selfdestruct"
          | "Send" => risky | "ExtCall" => risky | "RawCallTarget" => risky
          | "RawCallCalldataTarget" => risky | "CreateTarget" => risky
          | n => unknown n)
        | n => unknown n
    in
      (case head h of
        "eval_stmt" => stmt arg
      | "eval_expr" => expr arg
      | "eval_stmts" => by_list arg (hold "stmts_nil") (hold "stmts_cons")
      | "eval_exprs" => by_list arg (hold "exprs_nil") (hold "exprs_cons")
      | "eval_iterator" => (case head arg of
          "Array" => hold "iterator_array" | "Range" => hold "iterator_range"
        | n => unknown n)
      | "eval_for" => by_list (el 6 args) (hold "for_nil") (use finite_frame_for_cons_case)
      | "eval_target_reference" => (case head arg of
          "NameTarget" => hold "base_name" | "TopLevelNameTarget" => hold "base_global"
        | "AttributeTarget" => hold "base_attr"
        | "SubscriptTarget" => use finite_frame_reference_subscript_case
        | n => unknown n)
      | "eval_target_place" => hold "target_place"
      | "assign_tuple_targets" => (case head arg of
          "BaseTarget" => hold "tuple_base" | "TupleTarget" => hold "tuple_nested"
        | n => unknown n)
      | "assign_tuple_target_list" =>
          (case (head arg, head (el 3 args)) of
            ("NIL","NIL") => hold "tuple_list_nil" | ("CONS","CONS") => hold "tuple_list_cons"
          | ("NIL","CONS") => hold "tuple_list_error" | ("CONS","NIL") => hold "tuple_list_error"
          | _ => unknown "tuple list shape")
      | n => unknown n) g
      handle HOL_ERR e => raise Fail (head h ^ ": " ^ term_to_string arg ^ ": " ^ General.exnMessage (HOL_ERR e))
    end)
QED

Resume evaluate_finite_frame[assign_base]:
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "target_ih") (mk_asm "value_ih")) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def,
      safe_accesses_append] >>
  gvs[accesses_atarget_def, int_calls_atarget_def] >>
  drule call_evaluation_safe_append_left >> strip_tac >>
  drule call_evaluation_safe_append_right >> strip_tac >>
  Cases_on `eval_expr cx e st` >>
  rename1 `eval_expr cx e st = (value_res,value_st)` >>
  `^frame cx A st value_st` by
    (BETA_TAC >> asm "value_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A st value_st` (mk_asm "prefix") >>
  qpat_x_assum `eval_stmt _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def] >>
  Cases_on `value_res`
  >- (strip_tac >>
      qspecl_then [`cx`,`e`] (drule_all o CONJUNCT1)
        (cj 5 eval_scc_type_sound_results_mutual) >> strip_tac >> gvs[] >>
      Cases_on `read_result cx x value_st` >>
      rename1 `read_result cx x value_st = (loaded,read_st)` >>
      drule read_result_state >> strip_tac >> pop_assum SUBST_ALL_TAC >>
      reverse (Cases_on `loaded`)
      >- (gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
      rename1 `read_result cx x value_st = (INL loaded_v,value_st)` >>
      gvs[] >>
      drule_all vyperTypeArgFitsTheory.atarget_accepts_well_typed_atarget >>
      strip_tac >> gvs[vyperTypeSystemTheory.well_typed_atarget_def] >>
      `runtime_consistent env cx st` by
        simp[vyperTypeExprSoundnessTheory.runtime_consistent_def] >>
      drule_all vyperTypeEvalStoragePreservationTheory.eval_expr_success_storage_facts >>
      strip_tac >>
      `value_runtime_typed env (expr_type e) loaded_v` by
        (fs[vyperTypeExprSoundnessTheory.runtime_consistent_def] >>
         drule_all read_live_result_success_type >> simp[]) >>
      qpat_assum `read_result cx x value_st = _` (fn read_eq =>
        asm_x "target_ih" drule >>
        disch_then (mk_asm "target_frame" o
          SIMP_RULE bool_ss [read_eq] o Q.SPECL [`value_st`,`loaded_v`,`value_st`])) >>
      Cases_on `eval_target_place cx bt value_st` >>
      rename1 `eval_target_place cx bt value_st = (target_res,target_st)` >>
      `^frame cx A value_st target_st` by
        (BETA_TAC >> asm "target_frame" (irule o BETA_RULE) >>
         goal_assum (drule_at Any) >> simp[] >>
         (conj_tac >- (qexists_tac `R` >> conj_tac
           >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
         qexists_tac `env` >> gvs[vyperTypeSystemTheory.well_typed_target_def]) >>
      qpat_x_assum `^frame cx A value_st target_st` (mk_asm "target_prefix") >>
      reverse (Cases_on `target_res`)
      >- (gvs[bind_def, raise_def] >> irule (BETA_RULE finite_frame_trans) >>
          qexists_tac `value_st` >> conj_tac
          >- asm "prefix" (ACCEPT_TAC o BETA_RULE) >>
          asm "target_prefix" (ACCEPT_TAC o BETA_RULE)) >>
      gvs[bind_def] >>
      qspecl_then [`cx`,`bt`] (drule_all o CONJUNCT1)
        (cj 8 eval_scc_type_sound_results_mutual) >> strip_tac >>
      gvs[] >>
      `value_has_type tv loaded_v` by
        (fs[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >>
         drule_all vyperTypeArgFitsTheory.type_widens_to_value_has_type >>
         strip_tac >> gvs[]) >>
      irule (BETA_RULE finite_frame_trans) >> qexists_tac `value_st` >>
      (conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
      irule (BETA_RULE finite_frame_trans) >> qexists_tac `target_st` >>
      (conj_tac >- asm "target_prefix" (ACCEPT_TAC o BETA_RULE)) >>
      Cases_on `x'`
      >- (gvs[runtime_place_typed_def, place_type_value_def, return_def] >>
          drule eval_target_place_labelled_region >> strip_tac >> gvs[] >>
          qexists_tac `[(mid,n,keys)]` >> simp[] >>
          rpt strip_tac >> irule typed_subregion_write_word_frame >>
          goal_assum (drule_at Any) >>
          gvs[write_place_def] >> metis_tac[]) 
      >- (drule vyperPlaceFramesTheory.write_memory_place_storage >>
          strip_tac >> qexists_tac `[]` >> simp[]) >>
      drule vyperPlaceFramesTheory.write_immutable_place_storage >>
      strip_tac >> qexists_tac `[]` >> simp[]) >>
  strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)
QED
Resume evaluate_finite_frame[assign_tuple]:
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "tuple_ih") (mk_asm "value_ih")) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def,
      safe_accesses_append] >>
  drule call_evaluation_safe_append_left >> strip_tac >>
  drule call_evaluation_safe_append_right >> strip_tac >>
  Cases_on `eval_expr cx e st` >>
  rename1 `eval_expr cx e st = (value_res,value_st)` >>
  `^frame cx A st value_st` by
    (BETA_TAC >> asm "value_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A st value_st` (mk_asm "prefix") >>
  qpat_x_assum `eval_stmt _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def] >>
  reverse (Cases_on `value_res`)
  >- (simp[raise_def] >> strip_tac >> gvs[] >>
      asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >>
  qspecl_then [`cx`,`e`] (drule_all o CONJUNCT1)
    (cj 5 eval_scc_type_sound_results_mutual) >> strip_tac >>
  Cases_on `read_result cx x value_st` >>
  rename1 `read_result cx x value_st = (loaded,read_st)` >>
  drule read_result_state >> strip_tac >> gvs[] >>
  reverse (Cases_on `loaded`)
  >- (gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  gvs[] >>
  `runtime_consistent env cx st` by simp[vyperTypeExprSoundnessTheory.runtime_consistent_def] >>
  drule_all vyperTypeEvalStoragePreservationTheory.eval_expr_success_storage_facts >> strip_tac >>
  drule_all live_result_read_typed >> strip_tac >> gvs[] >>
  drule_all vyperTypeArgFitsTheory.atarget_accepts_well_typed_atarget >> strip_tac >>
  asm_x "tuple_ih" drule >> disch_then (mk_asm "tuple_frame") >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `read_st` >>
  (conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  asm "tuple_frame" (irule o BETA_RULE) >>
  goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac
    >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
  qexists_tac `env` >> simp[] >>
  `value_runtime_typed env ty x'` by
    (gvs[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >>
     metis_tac[vyperTypeArgFitsTheory.type_widens_to_value_has_type]) >>
  metis_tac[]
QED
Resume evaluate_finite_frame[augassign]:
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 (mk_asm "value_ih") (mk_asm "target_ih")) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def,
      AllCaseEqs()] >>
  drule call_evaluation_safe_append_left >> strip_tac >>
  drule call_evaluation_safe_append_right >> strip_tac >>
  Cases_on `eval_target_place cx bt st` >>
  rename1 `eval_target_place cx bt st = (pr,ps)` >>
  `^frame cx A st ps` by
    (BETA_TAC >> asm "target_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[] >> metis_tac[]) >>
  qpat_x_assum `^frame cx A st ps` (mk_asm "prefix") >>
  qpat_x_assum `eval_stmt _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def] >>
  reverse (Cases_on `pr`)
  >- (simp[raise_def] >> strip_tac >> gvs[] >>
      asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >>
  qspecl_then [`cx`,`bt`] (drule_all o CONJUNCT1)
    (cj 8 eval_scc_type_sound_results_mutual) >> strip_tac >>
  Cases_on `read_place cx x ps` >>
  rename1 `read_place cx x ps = (cr,cs)` >>
  drule read_place_state >> strip_tac >> gvs[] >>
  reverse (Cases_on `cr`)
  >- (gvs[raise_def] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  gvs[] >>
  `place_type_value cx x cs = (INL tv,cs)` by
    fs[runtime_place_typed_def] >>
  gvs[] >>
  asm_x "value_ih" drule >> disch_then drule >> disch_then drule >>
  disch_then (mk_asm "value_frame") >>
  Cases_on `eval_expr cx e cs` >>
  rename1 `eval_expr cx e cs = (vr,vs)` >>
  `^frame cx A cs vs` by
    (BETA_TAC >> asm "value_frame" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A cs vs` (mk_asm "value_prefix") >>
  gvs[] >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `cs` >>
  (conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  reverse (Cases_on `vr`)
  >- (gvs[raise_def] >> asm "value_prefix" (ACCEPT_TAC o BETA_RULE)) >>
  gvs[] >>
  qspecl_then [`cx`,`e`] (drule_all o CONJUNCT1)
    (cj 5 eval_scc_type_sound_results_mutual) >> strip_tac >>
  Cases_on `read_result cx x'' vs` >>
  rename1 `read_result cx x'' vs = (rr,rs)` >>
  drule read_result_state >> strip_tac >> gvs[] >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `rs` >>
  (conj_tac >- asm "value_prefix" (ACCEPT_TAC o BETA_RULE)) >>
  reverse (Cases_on `rr`)
  >- (gvs[] >> qexists_tac `[]` >> simp[]) >>
  gvs[] >>
  `runtime_consistent env cx cs` by
    simp[vyperTypeExprSoundnessTheory.runtime_consistent_def] >>
  drule_all vyperTypeEvalStoragePreservationTheory.eval_expr_success_storage_facts >>
  strip_tac >> drule_all live_result_read_typed >> strip_tac >> gvs[] >>
  qmatch_asmsub_abbrev_tac `lift_sum binres rs` >>
  Cases_on `binres`
  >- (gvs[lift_sum_def, return_def] >>
      Cases_on `x`
      >- (rename1 `write_place cx (StoragePlace b slot leaf) result rs = (res,st')` >>
          `live_memory_result cs (PlaceR (StoragePlace b slot leaf))` by
            simp[live_memory_result_def] >>
          drule_all vyperPlaceResultTypingTheory.read_place_live_typed >>
          strip_tac >> gvs[] >>
          fs[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >>
          `value_has_type leaf result` by
            (irule vyperTypeBuiltinsTheory.well_typed_binop_success_type >>
             goal_assum (drule_at (Pat `evaluate_binop _ _ _ _ _ = _`)) >>
             simp[] >> goal_assum (drule_at Any) >> simp[] >>
             metis_tac[]) >>
          gvs[runtime_place_typed_def, place_type_value_def, return_def] >>
          drule eval_target_place_labelled_region >> strip_tac >> gvs[] >>
          qexists_tac `[(mid,n,keys)]` >> simp[] >> rpt strip_tac >>
          irule typed_subregion_write_word_frame >> goal_assum (drule_at Any) >>
          gvs[write_place_def] >> goal_assum (drule_at Any) >>
          simp[] >> metis_tac[])
      >- (drule vyperPlaceFramesTheory.write_memory_place_storage >>
          strip_tac >> qexists_tac `[]` >> simp[]) >>
      drule vyperPlaceFramesTheory.write_immutable_place_storage >>
      strip_tac >> qexists_tac `[]` >> simp[]) >>
  gvs[lift_sum_def, raise_def] >> qexists_tac `[]` >> simp[]
QED
Resume evaluate_finite_frame[pop]:
  rpt gen_tac >> disch_then (mk_asm "target_ih") >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[vyperTypeSystemTheory.well_typed_expr_def,
      accesses_expr_def, int_calls_expr_def] >>
  rename1 `eval_expr cx (Pop elem_ty bt) st = _` >>
  `well_typed_target env bt (ArrayT elem_ty (Dynamic n))` by
    simp[vyperTypeSystemTheory.well_typed_target_def] >>
  Cases_on `eval_target_place cx bt st` >>
  rename1 `eval_target_place cx bt st = (pr,ps)` >>
  `^frame cx A st ps` by
    (BETA_TAC >> asm "target_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[] >> metis_tac[]) >>
  qpat_x_assum `^frame cx A st ps` (mk_asm "prefix") >>
  qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def] >>
  reverse (Cases_on `pr`)
  >- (simp[raise_def] >> strip_tac >> gvs[] >>
      asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `ps` >>
  (conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  gvs[] >>
  qspecl_then [`cx`,`bt`] (drule_all o CONJUNCT1)
    (cj 8 eval_scc_type_sound_results_mutual) >> strip_tac >>
  Cases_on `x`
  >- (gvs[runtime_place_typed_def, place_type_value_def, return_def] >>
      drule eval_target_place_labelled_region >> strip_tac >> gvs[] >>
      gvs[vyperValueTheory.evaluate_type_def, AllCaseEqs()] >>
      rename1 `declared_storage_region cx mid name keys = SOME (b,root,tv)` >>
      qexists_tac `[(mid,name,keys)]` >> simp[] >> rpt strip_tac >>
      asm_x "target_ih" kall_tac >> asm_x "closure" kall_tac >>
      asm_x "prefix" kall_tac >>
      irule storage_pop_word_frame >> goal_assum (drule_at Any) >>
      Cases_on `tr = b` >> simp[] >>
      `!i. i < type_slot_size (ArrayTV tv' (Dynamic n)) ==>
           k <> (root + n2w delta) + n2w i` by
        (metis_tac[storage_subregion_word_exclusion]) >>
      first_x_assum (qspec_then `0` mp_tac) >>
      simp[vyperValueTheory.type_slot_size_def, wordsTheory.WORD_ADD_0])
  >- (drule vyperPlaceStoragePreservationTheory.pop_memory_place_storage >>
      strip_tac >> qexists_tac `[]` >> simp[]) >>
  drule vyperPlaceStoragePreservationTheory.pop_immutable_place_storage >>
  strip_tac >> qexists_tac `[]` >> simp[]
QED
Resume evaluate_finite_frame[tuple_base]:
  markerLib.RESUME_TAC >> rpt gen_tac >> disch_then (mk_asm "target_ih") >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[vyperTypeSystemTheory.well_typed_atarget_def, accesses_atarget_def,
      int_calls_atarget_def] >>
  Cases_on `eval_target_place cx bt st` >>
  rename1 `eval_target_place cx bt st = (pr,ps)` >>
  `^frame cx A st ps` by
    (BETA_TAC >> asm "target_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> metis_tac[]) >>
  qpat_x_assum `^frame cx A st ps` (mk_asm "prefix") >>
  qpat_x_assum `assign_tuple_targets _ _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def] >> reverse (Cases_on `pr`)
  >- (simp[raise_def] >> strip_tac >> gvs[] >>
      asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >> gvs[] >>
  qspecl_then [`cx`,`bt`] (drule_all o CONJUNCT1)
    (cj 8 eval_scc_type_sound_results_mutual) >> strip_tac >>
  gvs[eval_result_typed_def] >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `ps` >>
  (conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  Cases_on `x`
  >- (gvs[runtime_place_typed_def, place_type_value_def, return_def] >>
      drule eval_target_place_labelled_region >> strip_tac >> gvs[] >>
      gvs[vyperTypeExprSoundnessTheory.value_runtime_typed_def,
          vyperValueTheory.evaluate_type_def, AllCaseEqs()] >>
      qexists_tac `[(mid,n,keys)]` >> simp[] >> rpt strip_tac >>
      irule typed_subregion_write_word_frame >> goal_assum (drule_at Any) >>
      gvs[write_place_def] >> metis_tac[])
  >- (drule vyperPlaceFramesTheory.write_memory_place_storage >>
      strip_tac >> qexists_tac `[]` >> simp[]) >>
  drule vyperPlaceFramesTheory.write_immutable_place_storage >>
  strip_tac >> qexists_tac `[]` >> simp[]
QED
Resume evaluate_finite_frame[tuple_nested]:
  markerLib.RESUME_TAC >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[Once evaluate_def, vyperTypeSystemTheory.well_typed_atarget_def,
      accesses_atarget_def, int_calls_atarget_def, AllCaseEqs(), raise_def] >>
  drule value_runtime_typed_tuple_components >> strip_tac >> gvs[] >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac
    >- first_assum ACCEPT_TAC >> simp[])) >>
  qexists_tac `env` >> qexists_tac `tys` >> simp[]
QED
Resume evaluate_finite_frame[tuple_list_nil]:
  markerLib.RESUME_TAC >> rpt gen_tac >> rpt strip_tac >>
  gvs[Once evaluate_def, return_def] >>
  qexists_tac `[]` >> simp[]
QED
(* TEMPORARILY CHEATED - unbounded return break count, round build-0016
Resume evaluate_finite_frame[tuple_list_cons]:
  markerLib.RESUME_TAC >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "tail_ih") (mk_asm "head_ih")) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[LIST_REL_CONS1, accesses_atarget_def, int_calls_atarget_def,
      safe_accesses_append] >>
  drule call_evaluation_safe_append_left >> strip_tac >>
  drule call_evaluation_safe_append_right >> strip_tac >>
  Cases_on `assign_tuple_targets cx g v st` >>
  rename1 `assign_tuple_targets cx g v st = (hr,hs)` >>
  `^frame cx A st hs` by
    (BETA_TAC >> asm "head_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> metis_tac[]) >>
  qpat_x_assum `^frame cx A st hs` (mk_asm "prefix") >>
  qpat_x_assum `assign_tuple_target_list _ _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, ignore_bind_def, bind_def] >>
  reverse (Cases_on `hr`)
  >- (simp[raise_def] >> strip_tac >> gvs[] >>
      asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >> gvs[] >>
  drule_all (cj 9 eval_scc_type_sound_results_mutual) >> strip_tac >>
  asm_x "tail_ih" drule >> disch_then (mk_asm "tail_frame") >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `hs` >>
  (conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  asm "tail_frame" (irule o BETA_RULE) >> goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac
    >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
  qexists_tac `env` >> metis_tac[]
QED
*)
Resume evaluate_finite_frame[tuple_list_cons]:
  cheat
QED
Resume evaluate_finite_frame[tuple_list_error]:
  markerLib.RESUME_TAC >> rpt gen_tac >> rpt strip_tac >>
  gvs[Once evaluate_def, raise_def] >>
  qexists_tac `[]` >> simp[]
QED

Resume evaluate_finite_frame[assert_custom]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!s tv t id positional kwargs tops params es. _` (mk_asm "args_ih") >>
  qpat_x_assum `!A R env st res st'. _` (mk_asm "condition_ih") >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def,
      accesses_assert_reason_def, int_calls_assert_reason_def] >>
  drule call_evaluation_safe_append_left >> strip_tac >>
  drule call_evaluation_safe_append_right >> strip_tac >>
  Cases_on `eval_expr cx e st` >> rename1 `eval_expr cx e st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >> asm "condition_ih" (irule o BETA_RULE) >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "condition_ih" kall_tac >>
  qpat_x_assum `eval_stmt _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, switch_BoolV_def, bind_def, raise_def, return_def] >>
  reverse (Cases_on `r1`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >>
  asm_x "args_ih" (drule o REWRITE_RULE [Once (GSYM AND_IMP_INTRO)]) >>
  disch_then (mk_asm "args_ih") >>
  gvs[AllCaseEqs()] >> imp_res_tac read_result_state >>
  gvs[COND_RATOR, AllCaseEqs(), return_def, raise_def]
  >- (gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE))
  >- (qspecl_then [`cx`,`e`] (drule_all o CONJUNCT1)
       (cj 5 eval_scc_type_sound_results_mutual) >> strip_tac >>
      gvs[] >> rename1 `eval_expr cx e st = (INL x,s1)` >>
      Cases_on `err` >>
      Cases_on `get_module_code cx (FST p)`
      >- (gvs[raise_def] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
      rename1 `get_module_code cx (FST p) = SOME tops` >>
      Cases_on `lookup_custom_error_args_in (SND p) tops`
      >- (gvs[raise_def] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
      rename1 `lookup_custom_error_args_in (SND p) tops = SOME params` >>
      Cases_on `order_custom_error_args params (CustomError p l l0)`
      >- (gvs[raise_def] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
      rename1 `order_custom_error_args params (CustomError p positional kwargs) = SOME es` >>
      `es = custom_error_exprs (CustomError p positional kwargs)` by
        (gvs[vyperASTTheory.order_custom_error_args_def,
             vyperASTTheory.custom_error_exprs_def, AllCaseEqs()] >>
         imp_res_tac vyperASTTheory.order_custom_error_kwargs_SOME >>
         gvs[listTheory.NULL_EQ]) >>
      Cases_on `eval_exprs cx es s1` >> rename1 `eval_exprs cx es s1 = (r2,s2)` >>
      `^frame cx A s1 s2` by
        (BETA_TAC >> asm "args_ih" (irule o BETA_RULE) >> simp[] >>
         qexistsl_tac [`R`,`env`,`r2`] >> simp[] >>
         (conj_tac >- asm "closure" (ACCEPT_TAC o SRULE [])) >>
         gvs[vyperTypeSystemTheory.well_typed_custom_error_def] >>
         metis_tac[]) >>
      qpat_x_assum `^frame cx A s1 s2` (mk_asm "suffix") >>
      asm_x "args_ih" kall_tac >>
      gvs[bind_def, lift_option_def, raise_def, return_def, AllCaseEqs()] >>
      gvs[option_CASE_rator, AllCaseEqs(), raise_def, return_def] >>
      irule (BETA_RULE finite_frame_trans) >> qexists_tac `s1` >>
      (conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
      asm "suffix" (ACCEPT_TAC o BETA_RULE)) >>
  gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)
QED
Resume evaluate_finite_frame[stmt_log]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  qpat_x_assum `!A R env st res st'. _` (mk_asm "args_ih") >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def,
      AllCaseEqs()] >>
  Cases_on `eval_exprs cx es st` >> rename1 `eval_exprs cx es st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >> asm "args_ih" (irule o BETA_RULE) >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     simp[] >> goal_assum (drule_at Any) >> metis_tac[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "args_ih" kall_tac >>
  qpat_x_assum `eval_stmt _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def, lift_option_def, raise_def, return_def,
       ignore_bind_def, check_not_static_def, check_def, assert_def, push_log_def,
       AllCaseEqs()] >>
  Cases_on `r1` >> simp[AllCaseEqs()] >> rpt strip_tac >>
  gvs[option_CASE_rator, AllCaseEqs(), raise_def, return_def] >>
  asm "prefix" mp_tac >> simp[oneline get_storage_def]
QED
Resume evaluate_finite_frame[stmt_annassign]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  qpat_x_assum `!tenv s0 tyv t. _` (mk_asm "expr_ih") >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def] >>
  qpat_x_assum `eval_stmt _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def, lift_option_type_def, raise_def, return_def] >>
  Cases_on `evaluate_type (get_tenv cx) typ` >> simp[raise_def, return_def]
  >- (strip_tac >> gvs[] >> qexists_tac `[]` >> simp[]) >>
  strip_tac >>
  asm_x "expr_ih" (qspecl_then [`get_tenv cx`,`st`,`x`,`st`] mp_tac) >>
  (impl_tac >- simp[lift_option_type_def, return_def]) >>
  disch_then (mk_asm "expr_ih") >>
  Cases_on `eval_expr cx e st` >> rename1 `eval_expr cx e st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >> asm "expr_ih" (irule o BETA_RULE) >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     simp[] >> goal_assum (drule_at Any) >> metis_tac[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "expr_ih" kall_tac >>
  gvs[AllCaseEqs()] >> imp_res_tac read_result_state >> gvs[] >>
  gvs[new_variable_def, bind_apply, ignore_bind_apply, get_scopes_def,
      type_check_def, assert_def, return_def, raise_def, set_scopes_def,
      list_CASE_rator, AllCaseEqs()] >>
  asm "prefix" mp_tac >> simp[oneline get_storage_def]
QED
Resume evaluate_finite_frame[stmt_if]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  qpat_x_assum `!s0 tv t s2 x t2. _ /\ push_scope s2 = (INL x,t2) ==> _`
    (mk_asm "then_ih") >>
  qpat_x_assum `!s0 tv t s2 x t2. _ /\ push_scope s2 = (INL x,t2) ==> _`
    (mk_asm "else_ih") >>
  qpat_x_assum `!A R env st res st'. _` (mk_asm "condition_ih") >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def] >>
  drule call_evaluation_safe_append_left >> strip_tac >>
  drule call_evaluation_safe_append_right >> strip_tac >>
  drule call_evaluation_safe_append_left >> strip_tac >>
  drule call_evaluation_safe_append_right >> strip_tac >>
  Cases_on `eval_expr cx e st` >> rename1 `eval_expr cx e st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >> asm "condition_ih" (irule o BETA_RULE) >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "condition_ih" kall_tac >>
  qpat_x_assum `eval_stmt _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def, push_scope_def, return_def] >>
  reverse (Cases_on `r1`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >>
  qspecl_then [`cx`,`e`] (drule_all o CONJUNCT1)
    (cj 5 eval_scc_type_sound_results_mutual) >> strip_tac >>
  `call_evaluation_safe cx (int_calls_stmts ss')` by
    metis_tac[call_evaluation_safe_append_right] >>
  gvs[ignore_bind_def, bind_def, push_scope_def, return_def] >>
  `push_scope s1 = (INL (),s1 with scopes updated_by CONS FEMPTY)` by
    simp[push_scope_def, return_def] >>
  asm_x "then_ih" (drule o REWRITE_RULE [Once (GSYM AND_IMP_INTRO)]) >>
  disch_then drule >> disch_then (mk_asm "then_ih") >>
  asm_x "else_ih" (drule o REWRITE_RULE [Once (GSYM AND_IMP_INTRO)]) >>
  disch_then drule >> disch_then (mk_asm "else_ih") >>
  `^typed_state env cx (s1 with scopes updated_by CONS FEMPTY)` by
    (simp[] >> metis_tac[vyperTypeStatePreservationTheory.push_scope_preserves_state_well_typed,
      vyperTypeEnvPreservationTheory.push_scope_env_consistent]) >>
  `!r s2. eval_stmts cx ss (s1 with scopes updated_by CONS FEMPTY) = (r,s2) ==>
     ^frame cx A (s1 with scopes updated_by CONS FEMPTY) s2` by
    (rpt strip_tac >> BETA_TAC >> asm "else_ih" (irule o BETA_RULE) >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     simp[] >> metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  `!r s2. eval_stmts cx ss' (s1 with scopes updated_by CONS FEMPTY) = (r,s2) ==>
     ^frame cx A (s1 with scopes updated_by CONS FEMPTY) s2` by
    (rpt strip_tac >> BETA_TAC >> asm "then_ih" (irule o BETA_RULE) >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     simp[] >> metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  asm_x "then_ih" kall_tac >> asm_x "else_ih" kall_tac >>
  `(s1 with scopes updated_by CONS FEMPTY) =
   (s1 with scopes := FEMPTY :: s1.scopes)` by
    simp[vyperStateTheory.evaluation_state_component_equality] >>
  fs[get_storage_scopes] >>
  gvs[finally_def, switch_BoolV_def, bind_def, AllCaseEqs()] >>
  imp_res_tac read_result_state >> gvs[] >>
  gvs[COND_RATOR, AllCaseEqs(), ignore_bind_def, bind_def,
      pop_scope_def, return_def, raise_def] >>
  imp_res_tac read_result_state >> gvs[] >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `s1` >>
  (conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  gvs[get_storage_scopes] >>
  IF (qpat_assum `EVERY _ ws` kall_tac)
    (qexists_tac `ws` >> simp[] >> rpt gen_tac >> first_assum MATCH_ACCEPT_TAC)
    (qexists_tac `[]` >> simp[])
QED
Resume evaluate_finite_frame[stmt_for]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  qpat_x_assum `!tenv s0 tyv t. _` (mk_asm "iterator_ih") >>
  qpat_x_assum `!tenv s0 tyv t s1 arr vs t1 s2 x t2. _` (mk_asm "loop_ih") >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def] >>
  drule call_evaluation_safe_append_left >> strip_tac >>
  drule call_evaluation_safe_append_right >> strip_tac >>
  Cases_on `evaluate_type (get_tenv cx) typ`
  >- (gvs[Once evaluate_def, lift_option_type_def, raise_def, bind_def] >>
      qexists_tac `[]` >> simp[]) >>
  rename1 `evaluate_type (get_tenv cx) typ = SOME tyv` >>
  `lift_option_type (evaluate_type (get_tenv cx) typ) "For evaluate_type" st =
   (INL tyv,st)` by simp[lift_option_type_def, return_def] >>
  asm_x "iterator_ih" (qspecl_then [`get_tenv cx`, `st`, `tyv`, `st`] mp_tac) >>
  simp[lift_option_type_def, return_def] >> disch_then (mk_asm "iterator_ih") >>
  Cases_on `eval_iterator cx it st` >> rename1 `eval_iterator cx it st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >> asm "iterator_ih" (irule o BETA_RULE) >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "iterator_ih" kall_tac >>
  qpat_x_assum `eval_stmt cx (For id typ it n body') st = _` mp_tac >>
  simp[Once evaluate_def, bind_def, lift_option_type_def, return_def] >>
  reverse (Cases_on `r1`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  rename1 `eval_iterator cx it st = (INL result,s1)` >>
  PairCases_on `result` >> simp[] >>
  rename1 `eval_iterator cx it st = (INL (arr,vs),s1)` >>
  Cases_on `compatible_bound (Dynamic n) (LENGTH vs)` >>
  simp[check_def, assert_def, return_def, raise_def, bind_def, ignore_bind_def]
  >- (strip_tac >>
      drule_all (cj 3 eval_scc_type_sound_results_mutual) >> strip_tac >>
      gvs[] >>
      `?source_ty source_tv.
         type_widens_to env.type_defs source_ty typ /\
         evaluate_type env.type_defs source_ty = SOME source_tv /\
         EVERY (iterator_result_typed source_tv) vs` by
        (qexistsl_tac [`sty`, `stv`] >> simp[]) >>
      `env.type_defs = get_tenv cx` by
        fs[env_consistent_def, env_context_consistent_def] >>
      gvs[] >>
      asm_x "loop_ih" (qspecl_then [`get_tenv cx`, `st`, `tyv`, `st`] mp_tac) >>
      simp[lift_option_type_def, return_def] >>
      disch_then (drule o REWRITE_RULE [Once (GSYM AND_IMP_INTRO)]) >>
      simp[check_def, assert_def, return_def] >>
      disch_then (mk_asm "loop_ih") >>
      `^frame cx A s1 st'` by
        (BETA_TAC >> asm "loop_ih" irule >>
         (conj_tac >- (qexists_tac `R` >> simp[] >>
           asm "closure" (ACCEPT_TAC o SRULE []))) >>
         simp[] >> metis_tac[optionTheory.IS_SOME_EXISTS]) >>
      irule (BETA_RULE finite_frame_trans) >> qexists_tac `s1` >>
      conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE) >>
      first_assum (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)
QED
Resume evaluate_finite_frame[stmt_expr]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def,
      Once evaluate_def, bind_def, return_def, type_check_def, assert_def,
      raise_def, AllCaseEqs()] >>
  imp_res_tac read_result_state >> gvs[] >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac
    >- first_assum ACCEPT_TAC >> simp[])) >>
  qexists_tac `env` >> simp[]
QED
Resume evaluate_finite_frame[stmts_nil]:
  rpt gen_tac >> simp[Once evaluate_def, return_def] >>
  rpt strip_tac >> gvs[] >> qexists_tac `[]` >> simp[]
QED
Resume evaluate_finite_frame[stmts_cons]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  qpat_x_assum `!s0 x t. eval_stmt cx s s0 = (INL x,t) ==> _` (mk_asm "tail_ih") >>
  qpat_x_assum `!A R env ret_ty env' st res st'. _` (mk_asm "head_ih") >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def,
      AllCaseEqs()] >>
  drule call_evaluation_safe_append_left >> strip_tac >>
  drule call_evaluation_safe_append_right >> strip_tac >>
  Cases_on `eval_stmt cx s st` >> rename1 `eval_stmt cx s st = (r1,s1)` >>
  `^safe_accesses A R (accesses_stmt s) (int_calls_stmt s)` by
    (simp[] >> metis_tac[]) >>
  `^safe_accesses A R (accesses_stmts ss) (int_calls_stmts ss)` by
    (simp[] >> metis_tac[]) >>
  `^frame cx A st s1` by
    (BETA_TAC >> asm "head_ih" (irule o BETA_RULE) >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     simp[] >> goal_assum (drule_at Any) >>
     metis_tac[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "head_ih" kall_tac >>
  qpat_x_assum `eval_stmts cx (s::ss) st = _` mp_tac >>
  simp[Once evaluate_def, ignore_bind_def, bind_def] >>
  reverse (Cases_on `r1`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >>
  drule_all (cj 1 eval_scc_type_sound_results_mutual) >> strip_tac >>
  `^typed_state env'' cx s1` by fs[] >>
  `^frame cx A s1 st'` by
    (BETA_TAC >> asm_x "tail_ih" (drule_then (irule o BETA_RULE)) >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     simp[] >> goal_assum (drule_at Any) >> metis_tac[]) >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `s1` >>
  conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE) >>
  first_assum (ACCEPT_TAC o BETA_RULE)

QED
Resume evaluate_finite_frame[iterator_array]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `expr_type e` >>
  gvs[vyperTypeSystemTheory.well_typed_iterator_def, accesses_iterator_def,
      int_calls_iterator_def, Once evaluate_def, bind_def, lift_option_type_def,
      raise_def, return_def, AllCaseEqs()] >>
  imp_res_tac array_iterator_results_state >> gvs[] >>
  gvs[option_CASE_rator, AllCaseEqs(), raise_def, return_def] >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac
    >- first_assum ACCEPT_TAC >> simp[])) >>
  qexists_tac `env` >> simp[]
QED
Resume evaluate_finite_frame[iterator_range]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  qpat_x_assum `!s0 tv1 t s2 v t2.
    eval_expr cx e s0 = (INL tv1,t) /\ read_result cx tv1 s2 = (INL v,t2) ==> _`
    (mk_asm "right_ih") >>
  qpat_x_assum `!A R env st res st'. _` (mk_asm "left_ih") >>
  gvs[vyperTypeSystemTheory.well_typed_iterator_def, accesses_iterator_def,
      int_calls_iterator_def] >>
  drule call_evaluation_safe_append_left >> strip_tac >>
  drule call_evaluation_safe_append_right >> strip_tac >>
  Cases_on `eval_expr cx e st` >> rename1 `eval_expr cx e st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >> asm "left_ih" (irule o BETA_RULE) >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     simp[] >> goal_assum (drule_at Any) >> metis_tac[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "left_ih" kall_tac >>
  qpat_x_assum `eval_iterator _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def] >>
  reverse (Cases_on `r1`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >>
  Cases_on `read_result cx x s1` >> rename1 `read_result cx x s1 = (rr,rs)` >>
  drule read_result_state >> strip_tac >> gvs[] >>
  reverse (Cases_on `rr`)
  >- (gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  gvs[] >>
  qspecl_then [`cx`,`e`] (drule_all o CONJUNCT1)
    (cj 5 eval_scc_type_sound_results_mutual) >> strip_tac >>
  asm_x "right_ih" (drule o REWRITE_RULE [Once (GSYM AND_IMP_INTRO)]) >>
  disch_then drule >> disch_then (mk_asm "right_ih") >>
  Cases_on `eval_expr cx e' rs` >> rename1 `eval_expr cx e' rs = (r2,s2)` >>
  `^frame cx A rs s2` by
    (BETA_TAC >> asm "right_ih" (irule o BETA_RULE) >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `^frame cx A rs s2` (mk_asm "suffix") >>
  asm_x "right_ih" kall_tac >>
  gvs[AllCaseEqs(), lift_sum_def, return_def, raise_def] >>
  imp_res_tac read_result_state >>
  gvs[vyperMiscTheory.sum_CASE_rator, AllCaseEqs(), return_def, raise_def] >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `rs` >>
  (conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  asm "suffix" (ACCEPT_TAC o BETA_RULE)
QED
Resume evaluate_finite_frame[for_nil]:
  rpt gen_tac >> simp[Once evaluate_def, return_def] >>
  rpt strip_tac >> gvs[] >> qexists_tac `[]` >> simp[]
QED
Resume evaluate_finite_frame[raise_custom]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  qpat_x_assum `!id positional kwargs tops params es. _` (mk_asm "args_ih") >>
  Cases_on `err` >>
  Cases_on `get_module_code cx (FST p)`
  >- (gvs[Once evaluate_def, raise_def] >> qexists_tac `[]` >> simp[]) >>
  rename1 `get_module_code cx (FST p) = SOME tops` >>
  Cases_on `lookup_custom_error_args_in (SND p) tops`
  >- (gvs[Once evaluate_def, raise_def] >> qexists_tac `[]` >> simp[]) >>
  rename1 `lookup_custom_error_args_in (SND p) tops = SOME params` >>
  Cases_on `order_custom_error_args params (CustomError p l l0)`
  >- (gvs[Once evaluate_def, raise_def] >> qexists_tac `[]` >> simp[]) >>
  rename1 `order_custom_error_args params (CustomError p positional kwargs) = SOME es` >>
  `es = custom_error_exprs (CustomError p positional kwargs)` by
    (gvs[vyperASTTheory.order_custom_error_args_def,
         vyperASTTheory.custom_error_exprs_def, AllCaseEqs()] >>
     imp_res_tac vyperASTTheory.order_custom_error_kwargs_SOME >>
     gvs[listTheory.NULL_EQ]) >>
  asm_x "args_ih" (qspecl_then [`p`,`positional`,`kwargs`,`tops`,`params`,`es`] mp_tac) >>
  (impl_tac >- simp[]) >> disch_then (mk_asm "args_ih") >>
  gvs[vyperTypeSystemTheory.type_stmt_def, vyperTypeSystemTheory.well_typed_custom_error_def,
      accesses_stmt_def, accesses_raise_reason_def, int_calls_stmt_def,
      int_calls_raise_reason_def] >>
  Cases_on `eval_exprs cx (custom_error_exprs (CustomError p positional kwargs)) st` >>
  rename1 `eval_exprs cx _ st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >>
     asm "args_ih" (qspecl_then [`A`,`R`,`env`]
       (qspecl_then [`st`,`r1`,`s1`] mp_tac) o BETA_RULE) >>
     simp[] >> (impl_tac >- asm "closure" (ACCEPT_TAC o SRULE [])) >> simp[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "args_ih" kall_tac >>
  gvs[Once evaluate_def, bind_def, lift_option_def, raise_def, return_def,
      AllCaseEqs()] >>
  gvs[option_CASE_rator, AllCaseEqs(), raise_def, return_def] >>
  asm "prefix" (ACCEPT_TAC o BETA_RULE)
QED

Resume evaluate_finite_frame[raise_reason]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def,
      accesses_raise_reason_def, int_calls_raise_reason_def] >>
  qpat_x_assum `eval_stmt _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def, raise_def, lift_option_type_def,
       return_def, AllCaseEqs()] >> strip_tac >>
  imp_res_tac read_result_state >>
  gvs[option_CASE_rator, AllCaseEqs(), raise_def, return_def] >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac
    >- first_assum ACCEPT_TAC >> simp[])) >>
  qexists_tac `env` >> simp[]
QED

Resume evaluate_finite_frame[assert_bare]:
  markerLib.RESUME_TAC >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def,
      accesses_assert_reason_def, int_calls_assert_reason_def] >>
  qpat_x_assum `eval_stmt _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, switch_BoolV_def, bind_def, raise_def,
       return_def, AllCaseEqs()] >> strip_tac >>
  imp_res_tac read_result_state >>
  gvs[COND_RATOR, AllCaseEqs(), return_def, raise_def] >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac
    >- first_assum ACCEPT_TAC >> simp[])) >>
  qexists_tac `env` >> simp[]
QED

Resume evaluate_finite_frame[assert_reason]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!s tv t. eval_expr cx e s = (INL tv,t) ==> _` (mk_asm "reason_ih") >>
  qpat_x_assum `!A R env st res st'. _` (mk_asm "condition_ih") >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[vyperTypeSystemTheory.type_stmt_def, accesses_stmt_def, int_calls_stmt_def,
      accesses_assert_reason_def, int_calls_assert_reason_def] >>
  drule call_evaluation_safe_append_left >> strip_tac >>
  drule call_evaluation_safe_append_right >> strip_tac >>
  Cases_on `eval_expr cx e st` >> rename1 `eval_expr cx e st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >>
     asm "condition_ih" (qspecl_then [`A`,`R`,`env`]
       (qspecl_then [`st`,`r1`,`s1`] mp_tac) o BETA_RULE) >>
     simp[] >> (impl_tac >- asm "closure" (ACCEPT_TAC o SRULE [])) >> simp[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "condition_ih" kall_tac >>
  qpat_x_assum `eval_stmt _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, switch_BoolV_def, bind_def, raise_def, return_def] >>
  reverse (Cases_on `r1`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >>
  asm_x "reason_ih" drule >> disch_then (mk_asm "reason_ih") >>
  gvs[AllCaseEqs()] >> imp_res_tac read_result_state >>
  gvs[COND_RATOR, AllCaseEqs(), return_def, raise_def]
  >>~- ([`read_result _ _ _ = (INL (BoolV F),_)`],
    qspecl_then [`cx`,`e`] (drule_all o CONJUNCT1)
      (cj 5 eval_scc_type_sound_results_mutual) >> strip_tac >>
    gvs[] >>
    rename1 `eval_expr cx e st = (INL x,s1)` >>
    Cases_on `eval_expr cx e' s1` >>
    rename1 `eval_expr cx e' s1 = (r2,s2)` >>
    `^frame cx A s1 s2` by
      (BETA_TAC >>
       asm "reason_ih" (qspecl_then [`A`,`R`,`env`]
         (qspecl_then [`s1`,`r2`,`s2`] mp_tac) o BETA_RULE) >>
       simp[] >> (impl_tac >- asm "closure" (ACCEPT_TAC o SRULE [])) >> simp[]) >>
    qpat_x_assum `^frame cx A s1 s2` (mk_asm "suffix") >>
    asm_x "reason_ih" kall_tac >>
    gvs[bind_def, lift_option_type_def, raise_def, return_def, AllCaseEqs()] >>
    imp_res_tac read_result_state >> gvs[] >>
    gvs[option_CASE_rator, AllCaseEqs(), raise_def, return_def] >>
    irule (BETA_RULE finite_frame_trans) >> qexists_tac `s1` >>
    (conj_tac >- asm "prefix" (ACCEPT_TAC o BETA_RULE)) >>
    asm "suffix" (ACCEPT_TAC o BETA_RULE)) >>
  asm "prefix" (ACCEPT_TAC o BETA_RULE)
QED

Resume evaluate_finite_frame[rawrevert]:
  rpt gen_tac >> disch_then (mk_asm "args_ih") >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[Once vyperTypeSystemTheory.well_typed_expr_def,
      accesses_expr_def, risky_call_target_def, int_calls_expr_def] >>
  gvs[Once evaluate_def, bind_def, ignore_bind_def, type_check_def, assert_def,
      lift_option_type_def, option_CASE_rator,
      return_def, raise_def, AllCaseEqs()] >>
  asm "args_ih" (irule o BETA_RULE) >> goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac
    >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
  qexists_tac `env` >> simp[]
QED

Resume evaluate_finite_frame[rawlog]:
  rpt gen_tac >> disch_then (mk_asm "args_ih") >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[Once vyperTypeSystemTheory.well_typed_expr_def,
      accesses_expr_def, risky_call_target_def, int_calls_expr_def] >>
  Cases_on `eval_exprs cx es st` >>
  rename1 `eval_exprs cx es st = (arg_res,arg_st)` >>
  `^frame cx A st arg_st` by
    (BETA_TAC >> asm "args_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def] >>
  qpat_x_assum `^frame cx A st arg_st`
    (fn th => POP_ASSUM_LIST (K ALL_TAC) >> assume_tac (BETA_RULE th)) >>
  Cases_on `arg_res` >>
  gvs[bind_def, ignore_bind_def, type_check_def, assert_def,
      return_def, raise_def, lift_option_type_def, check_not_static_def,
      push_log_def, AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[option_CASE_rator, AllCaseEqs(), return_def, raise_def, check_def] >>
  rpt strip_tac >> gvs[assert_def, return_def, raise_def, AllCaseEqs()] >>
  qexists_tac `ws` >> gvs[oneline get_storage_def] >> gvs[]
QED

Resume evaluate_finite_frame[selfdestruct]:
  rpt gen_tac >> disch_then (mk_asm "args_ih") >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[Once vyperTypeSystemTheory.well_typed_expr_def,
      accesses_expr_def, risky_call_target_def, int_calls_expr_def] >>
  Cases_on `eval_exprs cx es st` >>
  rename1 `eval_exprs cx es st = (arg_res,arg_st)` >>
  `^frame cx A st arg_st` by
    (BETA_TAC >> asm "args_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def] >>
  qpat_x_assum `^frame cx A st arg_st`
    (fn th => POP_ASSUM_LIST (K ALL_TAC) >> assume_tac (BETA_RULE th)) >>
  Cases_on `arg_res` >>
  gvs[bind_def, ignore_bind_def, type_check_def, assert_def,
      return_def, raise_def, lift_option_type_def, check_not_static_def,
      get_accounts_def, AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[option_CASE_rator, AllCaseEqs(), return_def, raise_def, check_def] >>
  rpt strip_tac >> gvs[assert_def, return_def, raise_def, AllCaseEqs()] >>
  qexists_tac `ws` >> simp[] >>
  gvs[transfer_value_def, COND_RATOR, bind_def, ignore_bind_def, get_accounts_def,
      check_def, assert_def, update_accounts_def, update_pending_deletions_def,
      return_def, raise_def,
      AllCaseEqs()] >>
  gvs[oneline get_storage_def, vfmStateTheory.update_account_def,
      vfmStateTheory.lookup_account_def, combinTheory.APPLY_UPDATE_THM] >>
  gvs[]
QED

Resume evaluate_finite_frame[target_place]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[vyperTypeSystemTheory.well_typed_target_def,
      Once evaluate_def, bind_def, AllCaseEqs()] >>
  imp_res_tac vyperPlaceFramesTheory.get_place_state >> gvs[] >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac
    >- first_assum ACCEPT_TAC >> simp[])) >>
  qexists_tac `env` >> simp[]
QED

Resume evaluate_finite_frame[exprs_nil]:
  rpt gen_tac >> simp[Once evaluate_def, return_def] >>
  rpt strip_tac >> gvs[] >> qexists_tac `[]` >> simp[]
QED

Resume evaluate_finite_frame[exprs_cons]:
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "tail_ih") (mk_asm "head_ih")) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[vyperTypeSystemTheory.well_typed_expr_def, accesses_expr_def, int_calls_expr_def] >>
  drule call_evaluation_safe_append_left >> strip_tac >>
  drule call_evaluation_safe_append_right >> strip_tac >>
  Cases_on `eval_expr cx e st` >> rename1 `eval_expr cx e st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >> asm "head_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "head_ih" kall_tac >>
  qpat_x_assum `eval_exprs _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def, return_def] >>
  reverse (Cases_on `r1`) >> simp[]
  >- (strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o SRULE [])) >>
  strip_tac >>
  Cases_on `read_result cx x s1` >> rename1 `read_result cx x s1 = (rr,sr)` >>
  drule read_result_state >> strip_tac >> gvs[] >>
  reverse (Cases_on `rr`) >> gvs[bind_def]
  >- asm "prefix" (ACCEPT_TAC o SRULE []) >>
  asm_x "tail_ih" drule >> disch_then drule >> disch_then (mk_asm "tail_ih") >>
  qspecl_then [`cx`,`e`] (drule_all o CONJUNCT1)
    (cj 5 eval_scc_type_sound_results_mutual) >> strip_tac >> gvs[] >>
  Cases_on `eval_exprs cx es s1` >> rename1 `eval_exprs cx es s1 = (r2,s2)` >>
  `^frame cx A s1 s2` by
    (BETA_TAC >> asm "tail_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A s1 s2` (mk_asm "suffix") >>
  gvs[AllCaseEqs(), return_def] >>
  irule (BETA_RULE finite_frame_trans) >> qexists_tac `s1` >>
  (conj_tac >- asm "prefix" (ACCEPT_TAC o SRULE [])) >>
  asm "suffix" (ACCEPT_TAC o SRULE [])
QED

Resume evaluate_finite_frame[base_name]:
  rpt gen_tac >> simp[Once evaluate_def, get_scopes_def, bind_def,
      type_check_def, ignore_bind_def, assert_def, return_def, raise_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> qexists_tac `[]` >> simp[]
QED

Resume evaluate_finite_frame[base_global]:
  rpt gen_tac >> strip_tac >>
  gvs[Once evaluate_def, bind_def, return_def, AllCaseEqs()] >>
  imp_res_tac lookup_global_state >> trace_subst_tac >>
  qexists_tac `[]` >> simp[]
QED

Resume evaluate_finite_frame[base_attr]:
  rpt gen_tac >> disch_then (mk_asm "base_ih") >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  gvs[vyperTypeEnvTheory.type_place_target_AttributeTarget, accesses_expr_def, int_calls_expr_def] >>
  Cases_on `eval_target_reference cx bt st` >>
  rename1 `eval_target_reference cx bt st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >> asm_x "base_ih" (irule o BETA_RULE) >>
     goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> conj_tac
       >- asm "closure" (ACCEPT_TAC o SRULE []) >> simp[])) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  gvs[Once evaluate_def, bind_def, return_def, pairTheory.UNCURRY, AllCaseEqs()] >>
  imp_res_tac vyperPlaceFramesTheory.extend_place_state >> trace_subst_tac >>
  simp[] >> asm "prefix" (ACCEPT_TAC o BETA_RULE)
QED

Resume evaluate_finite_frame[expr_name]:
  rpt gen_tac >> simp[Once evaluate_def, get_scopes_def, bind_def,
      type_check_def, ignore_bind_def, assert_def, return_def, raise_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> qexists_tac `[]` >> simp[]
QED

Resume evaluate_finite_frame[expr_global]:
  rpt gen_tac >> strip_tac >> gvs[Once evaluate_def] >>
  drule lookup_global_state >> disch_then SUBST1_TAC >>
  qexists_tac `[]` >> simp[]
QED

Resume evaluate_finite_frame[expr_flag]:
  rpt gen_tac >> strip_tac >> gvs[Once evaluate_def] >>
  drule lookup_flag_mem_state >> strip_tac >> gvs[] >>
  qexists_tac `[]` >> simp[]
QED

Resume evaluate_finite_frame[expr_literal]:
  rpt gen_tac >> simp[Once evaluate_def, return_def] >>
  rpt strip_tac >> gvs[] >> qexists_tac `[]` >> simp[]
QED

Resume evaluate_finite_frame[expr_attr]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[vyperTypeSystemTheory.well_typed_expr_def,
      accesses_expr_def, int_calls_expr_def,
      Once evaluate_def, bind_def, AllCaseEqs()] >>
  imp_res_tac vyperPlaceFramesTheory.select_result_state >> trace_subst_tac >> gvs[] >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac
    >- first_assum ACCEPT_TAC >> simp[])) >>
  qexists_tac `env` >> simp[]
QED

Resume evaluate_finite_frame[expr_struct]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `int_calls_exprs (MAP SND kes) = int_calls_named_exprs kes /\
   accesses_exprs (MAP SND kes) = accesses_named_exprs kes` by
    (POP_ASSUM_LIST (K all_tac) >> Induct_on `kes` >>
     simp[int_calls_expr_def, accesses_expr_def] >>
     gen_tac >> PairCases_on `h` >> simp[int_calls_expr_def, accesses_expr_def]) >>
  gvs[vyperTypeSystemTheory.well_typed_expr_def,
      accesses_expr_def, int_calls_expr_def,
      Once evaluate_def, bind_def, return_def, AllCaseEqs()] >>
  drule well_typed_named_exprs_MAP_SND_stmt >> strip_tac >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[] >>
  (conj_tac >- (qexists_tac `R` >> conj_tac
    >- first_assum ACCEPT_TAC >> simp[])) >>
  qexists_tac `env` >> simp[]
QED

Resume evaluate_finite_frame[expr_typebuiltin]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  qpat_x_assum `!s'' x t. _` (mk_asm "args_ih") >>
  gvs[vyperTypeSystemTheory.well_typed_expr_def,
      accesses_expr_def, int_calls_expr_def] >>
  Cases_on `type_builtin_args_length_ok tb (LENGTH es)`
  >- (Cases_on `eval_exprs cx es st` >>
      rename1 `eval_exprs cx es st = (r1,s1)` >>
      `^frame cx A st s1` by
        (BETA_TAC >>
         asm "args_ih" (qspecl_then [`st`,`()`,`st`] mp_tac) >>
         simp[type_check_def, assert_def, return_def] >>
         disch_then (irule o BETA_RULE) >> goal_assum (drule_at Any) >> simp[] >>
         (conj_tac >- (qexists_tac `R` >> simp[] >>
           asm "closure" (ACCEPT_TAC o SRULE []))) >>
         qexists_tac `env` >> simp[]) >>
      qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
      asm_x "args_ih" kall_tac >>
      gvs[Once evaluate_def, type_check_def, assert_def, return_def,
          ignore_bind_def, bind_def, raise_def, AllCaseEqs()] >>
      Cases_on `evaluate_type_builtin cx tb typ (MAP expr_type es) vs` >>
      gvs[lift_sum_def, return_def, raise_def] >>
      asm "prefix" (ACCEPT_TAC o SRULE [])) >>
  gvs[Once evaluate_def, type_check_def, assert_def, raise_def,
      ignore_bind_def, bind_def] >>
  qexists_tac `[]` >> simp[]
QED

Resume evaluate_finite_frame[expr_builtin]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `^callable_closed cx A R` (mk_asm "closure") >>
  qpat_x_assum `!s'' x t v ct a s3 tvs t'. _` (mk_asm "addr_ih") >>
  qpat_x_assum `!s'' x t v ct a. _` (mk_asm "tail_ih") >>
  qpat_x_assum `!s'' x t. _ /\ bt <> Len /\ bt <> Env MsgGas /\
                 code_slice_source bt es = NONE ==> _` (mk_asm "args_ih") >>
  qpat_x_assum `!s'' x t. _ /\ bt = Len ==> _` (mk_asm "len_ih") >>
  gvs[vyperTypeSystemTheory.well_typed_expr_def, accesses_expr_def, int_calls_expr_def] >>
  Cases_on `builtin_args_length_ok bt (LENGTH es)`
  >- (Cases_on `bt = Len`
      >- suspend "builtin_len" >>
      Cases_on `bt = Env MsgGas`
      >- suspend "builtin_gas" >>
      asm_x "len_ih" kall_tac >>
      Cases_on `code_slice_source bt es`
      >- suspend "builtin_args" >>
      suspend "builtin_slice") >>
  gvs[Once evaluate_def, type_check_def, assert_def, raise_def,
      ignore_bind_def, bind_def] >> qexists_tac `[]` >> simp[]
QED

Resume evaluate_finite_frame[builtin_args]:
  asm_x "tail_ih" kall_tac >> asm_x "addr_ih" kall_tac >>
  Cases_on `eval_exprs cx es st` >>
  rename1 `eval_exprs cx es st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >>
     asm "args_ih" (qspecl_then [`st`,`()`,`st`] mp_tac) >>
     simp[type_check_def, assert_def, return_def] >>
     disch_then (irule o BETA_RULE) >> goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "args_ih" kall_tac >>
  Cases_on `is_self_codesize bt es`
  >- (gvs[Once evaluate_def, type_check_def, assert_def, return_def,
          ignore_bind_def, bind_def, raise_def, get_accounts_def, AllCaseEqs()] >>
      Cases_on `evaluate_self_codesize cx vs` >>
      gvs[lift_sum_def, return_def, raise_def, AllCaseEqs()] >>
      imp_res_tac precompile_call_success_state >>
      gvs[return_def, raise_def, bind_def, oneline get_storage_def] >>
      asm "prefix" (ACCEPT_TAC o SRULE [oneline get_storage_def]))
  >- (
  gvs[Once evaluate_def, type_check_def, assert_def, return_def,
      ignore_bind_def, bind_def, raise_def, get_accounts_def, AllCaseEqs()] >>
  imp_res_tac precompile_call_success_state >>
  imp_res_tac lift_sum_state >>
  gvs[return_def, raise_def, bind_def, oneline get_storage_def] >>
  asm "prefix" (ACCEPT_TAC o SRULE [oneline get_storage_def]))
QED

Resume evaluate_finite_frame[builtin_slice]:
  asm_x "args_ih" kall_tac >>
  rename1 `code_slice_source bt es = SOME p` >> PairCases_on `p` >>
  drule_all code_slice_operand_typing >> strip_tac >>
  drule_all code_slice_operand_call_safe >> strip_tac >>
  `^safe_accesses A R (accesses_exprs (TL es)) (int_calls_exprs (TL es)) /\
   ^safe_accesses A R (accesses_exprs [p1]) (int_calls_exprs [p1])` by
    (asm_x "tail_ih" kall_tac >> asm_x "addr_ih" kall_tac >>
     asm_x "closure" kall_tac >>
     gvs[code_slice_source_SOME, accesses_expr_def, int_calls_expr_def,
         risky_builtin_def] >>
     rpt strip_tac >> metis_tac[]) >>
  qpat_x_assum `_ A R (accesses_exprs (TL es)) _` (strip_assume_tac o BETA_RULE) >>
  qpat_x_assum `_ A R (accesses_exprs [p1]) _` (strip_assume_tac o BETA_RULE) >>
  Cases_on `eval_exprs cx (TL es) st` >>
  rename1 `eval_exprs cx (TL es) st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >>
     asm "tail_ih" (qspecl_then [`st`,`()`,`st`,`(p0,p1)`,`p0`,`p1`] mp_tac) >>
     simp[type_check_def, assert_def, return_def] >>
     disch_then (irule o BETA_RULE) >> goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "tail_ih" kall_tac >>
  reverse (Cases_on `r1`)
  >- (asm_x "addr_ih" kall_tac >>
      qpat_x_assum `eval_expr _ (Builtin _ _ _) _ = _` mp_tac >>
      simp[Once evaluate_def, type_check_def, assert_def, return_def,
           ignore_bind_def, bind_def, raise_def] >>
      strip_tac >> gvs[] >> asm "prefix" (ACCEPT_TAC o SRULE [])) >>
  rename1 `eval_exprs cx (TL es) st = (INL tvs,s1)` >>
  qspecl_then [`cx`,`TL es`] (drule_all o CONJUNCT1)
    (cj 6 eval_scc_type_sound_results_mutual) >> strip_tac >>
  Cases_on `eval_exprs cx [p1] s1` >>
  rename1 `eval_exprs cx [p1] s1 = (r2,s2)` >>
  `^frame cx A s1 s2` by
    (BETA_TAC >>
     asm "addr_ih" (qspecl_then [`st`,`()`,`st`,`(p0,p1)`,`p0`,`p1`,
                                  `st`,`tvs`,`s1`] mp_tac) >>
     simp[type_check_def, assert_def, return_def] >>
     disch_then (irule o BETA_RULE) >> goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A s1 s2` (mk_asm "suffix") >>
  asm_x "addr_ih" kall_tac >>
  `^frame cx A st s2` by
    (BETA_TAC >> irule (SRULE [] finite_frame_trans) >> qexists_tac `s1` >>
     (conj_tac >- asm "prefix" (ACCEPT_TAC o SRULE [])) >>
     asm "suffix" (ACCEPT_TAC o SRULE [])) >>
  qpat_x_assum `^frame cx A st s2` (mk_asm "whole") >>
  asm_x "prefix" kall_tac >> asm_x "suffix" kall_tac >>
  qpat_x_assum `eval_expr _ (Builtin _ _ _) _ = _` mp_tac >>
  simp[Once evaluate_def, type_check_def, assert_def, return_def,
       ignore_bind_def, bind_def, raise_def, get_accounts_def, AllCaseEqs()] >>
  strip_tac >> gvs[is_self_codesize_def, code_slice_source_SOME] >>
  imp_res_tac precompile_call_success_state >>
  imp_res_tac lift_sum_state >>
  gvs[return_def, raise_def, bind_def, oneline get_storage_def] >>
  asm "whole" (ACCEPT_TAC o SRULE [oneline get_storage_def])
QED

Resume evaluate_finite_frame[builtin_len]:
  asm_x "args_ih" kall_tac >>
  asm_x "tail_ih" kall_tac >> asm_x "addr_ih" kall_tac >>
  Cases_on `es` >>
  gvs[vyperTypeSystemTheory.well_typed_builtin_app_def,
      vyperTypeSystemTheory.well_typed_expr_def,
      accesses_expr_def, int_calls_expr_def] >>
  Cases_on `eval_expr cx h st` >>
  rename1 `eval_expr cx h st = (r1,s1)` >>
  `^frame cx A st s1` by
    (BETA_TAC >>
     asm "len_ih" (qspecl_then [`st`,`()`,`st`] mp_tac) >>
     simp[type_check_def, assert_def, return_def] >>
     disch_then (irule o BETA_RULE) >> goal_assum (drule_at Any) >> simp[] >>
     (conj_tac >- (qexists_tac `R` >> simp[] >>
       asm "closure" (ACCEPT_TAC o SRULE []))) >>
     qexists_tac `env` >> simp[]) >>
  qpat_x_assum `^frame cx A st s1` (mk_asm "prefix") >>
  asm_x "len_ih" kall_tac >>
  gvs[Once evaluate_def, type_check_def, assert_def, return_def,
      ignore_bind_def, bind_def, raise_def, AllCaseEqs()] >>
  imp_res_tac result_array_length_state >>
  gvs[return_def, raise_def] >>
  asm "prefix" (ACCEPT_TAC o SRULE [])
QED

Resume evaluate_finite_frame[builtin_gas]:
  asm_x "args_ih" kall_tac >> asm_x "len_ih" kall_tac >>
  asm_x "tail_ih" kall_tac >> asm_x "addr_ih" kall_tac >>
  gvs[Once evaluate_def, type_check_def, assert_def, return_def,
      ignore_bind_def, bind_def, raise_def, AllCaseEqs()] >>
  imp_res_tac next_gas_reading_state >>
  gvs[return_def, raise_def, oneline get_storage_def] >>
  qexists_tac `[]` >> simp[]
QED

Finalise evaluate_finite_frame

Theorem eval_expr_unwritten_storage:
  !cx e st res st' env mods.
    eval_expr cx e st = (res,st') /\
    well_typed_expr env e /\ env_consistent env cx st /\
    state_well_typed st /\ context_well_typed cx /\
    accounts_well_typed st.accounts /\ functions_well_typed cx /\
    call_evaluation_safe cx (int_calls_expr e) /\
    (!src fn ts mut nr args dflts ret body.
       MEM (src,fn) (reached_functions mods e) /\
       get_module_code cx src = SOME ts /\
       lookup_callable_function cx.in_deploy fn ts =
         SOME (mut,nr,args,dflts,ret,body) ==>
       ALOOKUP mods src = SOME ts /\
       (find_function fn ts = SOME (dflts,body) \/
        (dflts = [] /\ body = []))) /\
    ~MEM RiskyAcc (expr_accesses mods e) ==>
    ?ws.
      EVERY (\(mid,n,subs).
               MEM (WriteAcc (StateRef (mid,n))) (expr_accesses mods e)) ws /\
      !tr k.
        (!mid n subs slot tv i.
           MEM (mid,n,subs) ws /\
           declared_storage_region cx mid n subs = SOME (tr,slot,tv) /\
           i < type_slot_size tv ==>
           k <> slot + n2w i) /\
        (tr ==> !lock. cx.nonreentrant_slot = SOME lock ==> k <> n2w lock) ==>
        lookup_storage k (get_storage cx st' tr) =
        lookup_storage k (get_storage cx st tr)
Proof
  rpt strip_tac >>
  drule_all callable_closed_initial >> strip_tac >>
  drule safe_accesses_expr_initial >> strip_tac >>
  qspecl_then [`cx`,`e`] (irule o BETA_RULE) (cj 5 evaluate_finite_frame) >>
  goal_assum (drule_at Any) >> simp[] >>
  qexists_tac `reached_functions mods e` >>
  qexistsl_tac [`e`,`env`,`res`] >> gvs[] >> first_assum ACCEPT_TAC
QED
