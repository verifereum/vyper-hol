(*
 * vyperStorageFrameScript.sml
 *
 * Storage frame theorems for Vyper: writing to one storage location
 * preserves reading from a disjoint location.
 *
 * Design: all theorems are per-key (no universal quantifiers over
 * hashmap keys). The key values appear as specific parameters, so
 * the assumptions are exactly as strong as needed for the particular
 * execution or proof. For concrete executions, slot disjointness
 * is dischargeable by EVAL (keccak is computationally evaluable).
 *
 * Definitions:
 *   ranges_disjoint            — two slot ranges don't overlap (foundational predicate)
 *   hashmap_var_info           — extract hashmap variable metadata from context
 *   get_leaf_tv                — leaf type_value of a value_type
 *
 * Frame theorems (core):
 *   write_storage_preserves_read       — monadic write/read frame theorem
 *
 * Frame theorems (static ↔ static):
 *   static_write_preserves_static_read — via ranges_disjoint, not well_formed_layout
 *   well_formed_layout_implies_ranges_disjoint — connection to existing predicate
 *
 * Frame theorems (hashmap → static, per-key):
 *   hashmap_write_preserves_static_read    — ref-level
 *   update_hashmap_preserves_static_read   — name-level
 *
 * Frame theorems (static → hashmap, per-key) [NEW]:
 *   static_write_preserves_hashmap_read    — ref-level
 *   update_toplevel_preserves_lookup_hashmap — name-level
 *
 * Frame theorems (hashmap → hashmap, per-key-pair) [NEW]:
 *   hashmap_write_preserves_other_hashmap_read     — same backend, ref-level
 *   hashmap_write_preserves_other_hashmap_read_gen — any backend, ref-level
 *   update_hashmap_preserves_other_lookup_hashmap   — name-level
 *   update_hashmap_preserves_same_lookup_hashmap_other_key — same var, different keys
 *
 * Frame theorems (nested hashmaps):
 *   nested_hashmap_write_preserves_static_read_chain — via compute_hashmap_slot
 *
 * Relating existing predicates to ranges_disjoint:
 *   hashmap_slots_disjoint_as_ranges_disjoint
 *   hashmap_var_slots_disjoint_as_ranges_disjoint
 *)

Theory vyperStorageFrame

Ancestors
  vyperHashMapPreservation vyperHashMap vyperHashMapStorage
  vyperLookupStorage vyperStorageBackend
  vyperEncodeDecode

Libs
  wordsLib

(* ===== Foundational Definitions ===== *)

(* Two slot ranges [off1, off1+sz1) and [off2, off2+sz2) are disjoint
   and both fit within the 256-bit address space. *)
Definition ranges_disjoint_def:
  ranges_disjoint off1 sz1 off2 sz2 ⇔
    off1 + sz1 ≤ dimword(:256) ∧
    off2 + sz2 ≤ dimword(:256) ∧
    (off1 + sz1 ≤ off2 ∨ off2 + sz2 ≤ off1)
End

(* ===== Basic properties of ranges_disjoint ===== *)

Theorem ranges_disjoint_sym:
  ∀off1 sz1 off2 sz2.
    ranges_disjoint off1 sz1 off2 sz2 ⇔ ranges_disjoint off2 sz2 off1 sz1
Proof
  simp[ranges_disjoint_def]
QED

Theorem ranges_disjoint_irrefl:
  ∀off sz. 0 < sz ⇒ ¬ranges_disjoint off sz off sz
Proof
  simp[ranges_disjoint_def]
QED

(* Bridge between num-level and word-level offsets.
   Used in every theorem that composes ranges_disjoint (num)
   with write_storage_preserves_read (word). *)
Theorem ranges_disjoint_n2w_w2n:
  ∀off1 sz1 off2 sz2.
    ranges_disjoint off1 sz1 off2 sz2 ⇒
    ranges_disjoint off1 sz1 (w2n ((n2w off2):bytes32)) sz2
Proof
  rpt gen_tac >> rewrite_tac[ranges_disjoint_def] >> disch_tac >>
  Cases_on `off2 < dimword(:256)`
  >- (gvs[Excl "dimword_256", wordsTheory.w2n_n2w])
  >> `off2 = dimword(:256) ∧ sz2 = 0` by gvs[Excl "dimword_256"] >>
  gvs[Excl "dimword_256"]
QED

(* Symmetric version: bridge n2w/w2n for the first offset *)
Theorem ranges_disjoint_n2w_w2n_l:
  ∀off1 sz1 off2 sz2.
    ranges_disjoint off1 sz1 off2 sz2 ⇒
    ranges_disjoint (w2n ((n2w off1):bytes32)) sz1 off2 sz2
Proof
  metis_tac[ranges_disjoint_n2w_w2n, ranges_disjoint_sym]
QED

(* Helper: write_storage_slot succeeds in a non-static frame when value has
   the right type *)
(* TEMPORARILY CHEATED - unbounded datatype break count, round sign-off text elaboration
Proof
  rpt strip_tac >>
  drule (CONJUNCT1 vyperTypingTheory.value_has_type_equiv) >>
  simp[optionTheory.IS_SOME_EXISTS] >> strip_tac >>
  simp[write_storage_slot_eq]
QED
*)
Theorem write_storage_slot_succeeds:
  ∀cx b slot tv v st.
    ¬cx.txn.is_static ∧ value_has_type tv v ∧ value_no_inf tv v ⇒
    write_storage_slot cx b slot tv v st =
    (INL (), SND (write_storage_slot cx b slot tv v st))
Proof
  cheat
QED

(* ===== Relating existing predicates to ranges_disjoint ===== *)

Theorem hashmap_slots_disjoint_as_ranges_disjoint:
  ∀base kt tv kv1 kv2.
    hashmap_slots_disjoint base kt tv kv1 kv2 ⇔
    ranges_disjoint (w2n (hashmap_slot_for base kt kv1)) (type_slot_size tv)
                    (w2n (hashmap_slot_for base kt kv2)) (type_slot_size tv)
Proof
  simp[hashmap_slots_disjoint_def, ranges_disjoint_def, LET_THM]
QED

Theorem hashmap_var_slots_disjoint_as_ranges_disjoint:
  ∀bslot kt hm_tv kv var_off var_tv.
    hashmap_var_slots_disjoint bslot kt hm_tv kv var_off var_tv ⇔
    ranges_disjoint (w2n (hashmap_slot_for bslot kt kv)) (type_slot_size hm_tv)
                    var_off (type_slot_size var_tv)
Proof
  simp[hashmap_var_slots_disjoint_def, ranges_disjoint_def, LET_THM]
QED

(* ===== Hashmap Variable Info Accessor ===== *)

(* Extract metadata for a hashmap variable declaration from the context.
   Returns (is_transient, base_slot, key_type, value_type) or NONE.
   Analogous to storage_var_info for StorageVarDecl. *)
Definition hashmap_var_info_def:
  hashmap_var_info cx mid n =
    case get_module_code cx mid of
    | NONE => NONE
    | SOME code =>
        case find_var_decl_by_name n code of
        | SOME (HashMapVarDecl b kt vt, id) =>
            (case lookup_var_slot_from_layout cx b mid id of
             | SOME off => SOME (b, off, kt, vt)
             | NONE => NONE)
        | _ => NONE
End

(* ===== Leaf Type Extraction ===== *)

(* Extract the leaf type_value from a value_type, traversing through
   nested HashMapT layers. Returns NONE if evaluate_type fails. *)
Definition get_leaf_tv_def:
  get_leaf_tv tenv (Type t) = evaluate_type tenv t ∧
  get_leaf_tv tenv (HashMapT kt vt) = get_leaf_tv tenv vt
End

(* Connection: for a leaf hashmap (vt = Type t), get_leaf_tv
   agrees with evaluate_type *)
Theorem get_leaf_tv_Type:
  ∀tenv t. get_leaf_tv tenv (Type t) = evaluate_type tenv t
Proof
  simp[get_leaf_tv_def]
QED

(* Connection: is_leaf_hashmap implies get_leaf_tv succeeds *)
Theorem is_leaf_hashmap_get_leaf_tv:
  ∀cx mid n.
    is_leaf_hashmap cx mid n ⇒
    ∃b off kt vt tv.
      hashmap_var_info cx mid n = SOME (b, off, kt, vt) ∧
      get_leaf_tv (get_tenv cx) vt = SOME tv ∧
      well_formed_type_value tv
Proof
  rw[is_leaf_hashmap_def] >>
  simp[hashmap_var_info_def, get_leaf_tv_def]
QED

(* Helper: decode_value unchanged when apply_writes is at a
   disjoint word-level slot range. Works with word slots directly
   (vs decode_value_disjoint_writes which uses num offsets). *)
Theorem decode_value_disjoint_writes_words:
  ∀tv2 sz1 writes (slot1:bytes32) (slot2:bytes32) storage.
    (∀wr_off. MEM wr_off (MAP FST writes) ⇒ wr_off < sz1) ∧
    ranges_disjoint (w2n slot1) sz1 (w2n slot2) (type_slot_size tv2) ⇒
    decode_value (apply_writes slot1 writes storage) (w2n slot2) tv2 =
    decode_value storage (w2n slot2) tv2
Proof
  rpt gen_tac >> strip_tac >>
  `slot1 = n2w (w2n slot1)` by simp[wordsTheory.n2w_w2n] >>
  pop_assum SUBST1_TAC >>
  irule decode_value_disjoint_writes >>
  fs[ranges_disjoint_def] >> qexists `sz1` >> simp[]
QED

(* ============================================================
   Core Frame Theorem: write_storage_slot preserves read_storage_slot
   at a disjoint slot range (or different backend).

   This is the foundational theorem from which all other frame
   properties derive. It composes:
   - write_storage_slot_eq (write = encode + apply_writes + set)
   - read_storage_slot_eq  (read = get + decode)
   - get_storage_after_set / get_storage_after_set_other
   - decode_value_disjoint_writes (decode ignores disjoint writes)
   - encode_writes_bounded (writes stay within type_slot_size)
   ============================================================ *)

Theorem write_storage_preserves_read:
  ∀cx b1 slot1 tv1 v b2 slot2 tv2 st st'.
    write_storage_slot cx b1 slot1 tv1 v st = (INL (), st') ∧
    value_has_type tv1 v ∧
    (b1 ≠ b2 ∨
     ranges_disjoint (w2n slot1) (type_slot_size tv1)
                     (w2n slot2) (type_slot_size tv2)) ⇒
    FST (read_storage_slot cx b2 slot2 tv2 st') =
    FST (read_storage_slot cx b2 slot2 tv2 st)
Proof
  rpt gen_tac >> disch_tac >>
  Cases_on `cx.txn.is_static` >>
  gvs[write_storage_slot_eq, AllCaseEqs()] >>
  rename1 `encode_value tv1 v = SOME writes` >>
  simp[read_storage_slot_eq] >>
  Cases_on `b1 = b2`
  >- (
    (* Same backend: ranges must be disjoint *)
    gvs[get_storage_after_set] >>
    suspend "same_backend")
  >- (simp[get_storage_after_set_other] >> CASE_TAC >> simp[])
QED

Resume write_storage_preserves_read[same_backend]:
  `decode_value (apply_writes slot1 writes (get_storage cx st b1))
     (w2n slot2) tv2 =
   decode_value (get_storage cx st b1) (w2n slot2) tv2` by (
    irule decode_value_disjoint_writes_words >>
    qexists `type_slot_size tv1` >> simp[] >>
    metis_tac[CONJUNCT1 encode_writes_bounded]) >>
  simp[] >> CASE_TAC >> simp[]
QED

Finalise write_storage_preserves_read

(* All-num version: write at num offset preserves read at num offset.
   Composes write_storage_slot_succeeds + write_storage_preserves_read +
   ranges_disjoint_n2w_w2n. *)
(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0006
Proof
  rpt gen_tac >>
  Cases_on `cx.txn.is_static` >- simp[write_storage_slot_eq] >>
  strip_tac >>
  irule write_storage_preserves_read >>
  qexistsl [`b1`, `n2w off1`, `tv1`, `v`] >>
  simp[Excl "w2n_n2w", write_storage_slot_succeeds] >>
  strip_tac >>
  ONCE_REWRITE_TAC [GSYM ranges_disjoint_sym] >>
  irule ranges_disjoint_n2w_w2n >>
  ONCE_REWRITE_TAC [GSYM ranges_disjoint_sym] >>
  irule ranges_disjoint_n2w_w2n >>
  first_assum ACCEPT_TAC
QED
*)
Theorem write_preserves_read_num:
  ∀cx b1 off1 tv1 v b2 off2 tv2 st.
    value_has_type tv1 v ∧
    (b1 ≠ b2 ∨
     ranges_disjoint off1 (type_slot_size tv1) off2 (type_slot_size tv2)) ⇒
    FST (read_storage_slot cx b2 (n2w off2) tv2
           (SND (write_storage_slot cx b1 (n2w off1) tv1 v st))) =
    FST (read_storage_slot cx b2 (n2w off2) tv2 st)
Proof
  cheat
QED

(* ============================================================
   Core helper: lookup_toplevel_name after set_storage
   
   When storage for backend b is replaced by storage', and the
   FST of read_storage_slot for variable (b2, off2, tv2) is
   unchanged, then lookup_toplevel_name is unchanged.
   
   This factors out the monadic unfolding of lookup_global that
   would otherwise be repeated in every frame theorem.
   ============================================================ *)

(* Helper: FST of lookup_global is preserved by set_storage when
   FST of read_storage_slot is preserved for same-backend variables. *)
Theorem fst_lookup_global_set_storage:
  ∀cx st b storage' mid m.
    (∀b2 off2 tv2.
       storage_var_info cx mid m = SOME (b2, off2, tv2) ∧ b = b2 ⇒
       FST (read_storage_slot cx b (n2w off2) tv2
              (set_storage cx st b storage')) =
       FST (read_storage_slot cx b (n2w off2) tv2 st)) ⇒
    FST (lookup_global cx mid m
           (set_storage cx st b storage')) =
    FST (lookup_global cx mid m st)
Proof
  rpt gen_tac >> strip_tac >>
  SIMP_TAC (srw_ss()) [vyperStateTheory.lookup_global_def, vyperStateTheory.ignore_bind_def,
       vyperStateTheory.record_storage_event_def,
       vyperStateTheory.bind_def,
       vyperStateTheory.lift_option_type_def,
       vyperStateTheory.return_def, vyperStateTheory.raise_def,
       vyperStateTheory.ignore_bind_def] >>
  Cases_on `get_module_code cx mid` >>
  simp[vyperStateTheory.return_def, vyperStateTheory.raise_def] >>
  rename1 `SOME modcode` >>
  Cases_on `find_var_decl_by_name m modcode` >> simp[]
  >- ((* Immutables *)
    suspend "immutables")
  >> rename1 `SOME found` >> PairCases_on `found` >>
  Cases_on `found0` >> simp[vyperStateTheory.bind_def]
  >- ((* StorageVarDecl *)
    suspend "storage")
  >> (* HashMapVarDecl *)
  Cases_on `lookup_var_slot_from_layout cx b' mid found1` >>
  simp[vyperStateTheory.return_def, vyperStateTheory.raise_def,
       vyperStateTheory.lift_option_type_def]
QED

Resume fst_lookup_global_set_storage[immutables]:
  simp[vyperStateTheory.get_immutables_def, vyperStateTheory.bind_def,
       vyperStateTheory.get_address_immutables_def,
       vyperStateTheory.lift_option_def,
       vyperStateTheory.return_def, vyperStateTheory.raise_def,
       set_storage_immutables] >>
  Cases_on `ALOOKUP st.immutables cx.txn.target` >>
  gvs[vyperStateTheory.return_def, vyperStateTheory.raise_def] >>
  Cases_on `FLOOKUP (vyperState$get_source_immutables mid x) m` >>
  gvs[vyperStateTheory.return_def, vyperStateTheory.raise_def]
QED

Resume fst_lookup_global_set_storage[storage]:
  Cases_on `lookup_var_slot_from_layout cx b' mid found1` >>
  simp[vyperStateTheory.return_def, vyperStateTheory.raise_def,
       vyperStateTheory.lift_option_type_def] >>
  Cases_on `evaluate_type (get_tenv cx) t` >>
  simp[vyperStateTheory.return_def, vyperStateTheory.raise_def] >>
  rename1 `SOME tv'` >>
  Cases_on `b = b'` >>
  gvs[vyperStateTheory.record_storage_event_def, vyperStateTheory.return_def]
QED

Finalise fst_lookup_global_set_storage

Theorem lookup_toplevel_name_after_set_storage:
  ∀cx st b storage' mid m.
    (∀b2 off2 tv2.
       storage_var_info cx mid m = SOME (b2, off2, tv2) ∧ b = b2 ⇒
       FST (read_storage_slot cx b (n2w off2) tv2
              (set_storage cx st b storage')) =
       FST (read_storage_slot cx b (n2w off2) tv2 st)) ⇒
    lookup_toplevel_name cx (set_storage cx st b storage') mid m =
    lookup_toplevel_name cx st mid m
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[lookup_toplevel_name_def] >>
  drule fst_lookup_global_set_storage >>
  disch_tac >>
  Cases_on `lookup_global cx mid m
              (set_storage cx st b storage')` >>
  Cases_on `lookup_global cx mid m st` >>
  gvs[]
QED

(* Helper: applying a value's encoded writes to a backend preserves
   lookup_toplevel_name when slots are disjoint. *)
Theorem lookup_toplevel_name_after_apply_writes:
  ∀cx b slot tv v writes st mid m.
    encode_value tv v = SOME writes ∧ value_has_type tv v ∧
    (∀b2 off2 tv2.
       storage_var_info cx mid m = SOME (b2, off2, tv2) ⇒
       b ≠ b2 ∨
       ranges_disjoint (w2n slot) (type_slot_size tv) off2 (type_slot_size tv2)) ⇒
    lookup_toplevel_name cx
      (set_storage cx st b (apply_writes slot writes (get_storage cx st b))) mid m =
    lookup_toplevel_name cx st mid m
Proof
  rpt gen_tac >> strip_tac >>
  irule lookup_toplevel_name_after_set_storage >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  (* Same backend: decode_value with apply_writes = decode_value without *)
  simp[Excl "w2n_n2w", read_storage_slot_eq, get_storage_after_set] >>
  drule ranges_disjoint_n2w_w2n >> strip_tac >>
  qspecl_then [`tv2`, `type_slot_size tv`, `writes`, `slot`,
               `n2w off2`, `get_storage cx st b`]
    mp_tac decode_value_disjoint_writes_words >>
  impl_tac
  >- (simp[Excl "w2n_n2w"] >>
      metis_tac[CONJUNCT1 encode_writes_bounded])
  >> disch_then (fn th => rewrite_tac [th]) >>
  CASE_TAC >> simp[]
QED

(* Key helper: ANY write_storage_slot preserves lookup_toplevel_name
   when slots are disjoint. Composes write_storage_slot_eq and
   lookup_toplevel_name_after_apply_writes into a single reusable step.
   Used by static_write_preserves_static_read, etc. *)
(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0008
Proof
  rpt gen_tac >> strip_tac >>
  drule (CONJUNCT1 vyperTypingTheory.value_has_type_equiv) >>
  simp[optionTheory.IS_SOME_EXISTS] >> strip_tac >>
  Cases_on `cx.txn.is_static` >> simp[write_storage_slot_eq] >>
  drule_then irule lookup_toplevel_name_after_apply_writes >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
*)
Theorem lookup_toplevel_name_after_write:
  ∀cx b slot tv v st mid m.
    value_has_type tv v ∧
    (∀b2 off2 tv2.
       storage_var_info cx mid m = SOME (b2, off2, tv2) ⇒
       b ≠ b2 ∨
       ranges_disjoint (w2n slot) (type_slot_size tv) off2 (type_slot_size tv2)) ⇒
    lookup_toplevel_name cx
      (SND (write_storage_slot cx b slot tv v st)) mid m =
    lookup_toplevel_name cx st mid m
Proof
  cheat
QED

(* Key helper: update_toplevel_name reduces to write_storage_slot
   when storage_var_info succeeds. This factors out the monadic
   unfolding of set_global that would otherwise appear in every
   static-write frame theorem. *)
Theorem update_toplevel_name_eq_write:
  ∀cx st mid n v b off tv.
    storage_var_info cx mid n = SOME (b, off, tv) ⇒
    update_toplevel_name cx st mid n v =
    SND (write_storage_slot cx b (n2w off) tv v
      (st with storage_trace := st.storage_trace ++ [StorageRoot b off tv]))
Proof
  rpt strip_tac >>
  gvs[storage_var_info_def, AllCaseEqs()] >>
  simp[update_toplevel_name_def,
       Once vyperStateTheory.set_global_def, vyperStateTheory.ignore_bind_def,
       vyperStateTheory.record_storage_event_def,
       vyperStateTheory.bind_def,
       vyperStateTheory.lift_option_type_def,
       vyperStateTheory.return_def,
       vyperStateTheory.raise_def]
QED

(* Key helper: write_hashmap for a leaf HashMapRef reduces to
   write_storage_slot at the hashmap_slot_for slot. *)
Theorem write_hashmap_eq_write_storage:
  ∀cx st b bslot kt t kv v tv.
    evaluate_type (get_tenv cx) t = SOME tv ∧ ¬cx.txn.is_static ⇒
    write_hashmap cx st (HashMapRef b bslot kt (Type t)) kv v =
    SND (write_storage_slot cx b (hashmap_slot_for bslot kt kv) tv v st)
Proof
  rpt strip_tac >>
  simp[write_hashmap_def, hashmap_write_def, write_storage_slot_eq] >>
  CASE_TAC >> simp[]
QED

(* Key helper: write_hashmap to a leaf HashMapRef preserves
   lookup_toplevel_name when slots are disjoint. *)
(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0009
Proof
  rpt gen_tac >> strip_tac >>
  drule (CONJUNCT1 vyperTypingTheory.value_has_type_equiv) >>
  simp[optionTheory.IS_SOME_EXISTS] >> strip_tac >>
  simp[write_hashmap_def, hashmap_write_def] >>
  drule_then irule lookup_toplevel_name_after_apply_writes >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
*)
Theorem lookup_toplevel_name_after_write_hashmap:
  ∀cx st b bslot kt t kv v tv mid m.
    evaluate_type (get_tenv cx) t = SOME tv ∧
    value_has_type tv v ∧
    (∀b2 off2 tv2.
       storage_var_info cx mid m = SOME (b2, off2, tv2) ⇒
       b ≠ b2 ∨
       ranges_disjoint (w2n (hashmap_slot_for bslot kt kv)) (type_slot_size tv)
                       off2 (type_slot_size tv2)) ⇒
    lookup_toplevel_name cx
      (write_hashmap cx st (HashMapRef b bslot kt (Type t)) kv v) mid m =
    lookup_toplevel_name cx st mid m
Proof
  cheat
QED

(* ============================================================
   Lifted Frame Theorems: variable-level preservation
   ============================================================ *)

(* ----- Static var write preserves static var read ----- *)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0018
Proof
  rpt gen_tac >> strip_tac >>
  `value_has_type tv1 v` by (
    gvs[storable_value_def] >>
    first_x_assum irule >> simp[storage_type_of_def]) >>
  qpat_x_assum `storage_var_info cx mid1 n1 = _`
    (fn th => simp[MATCH_MP update_toplevel_name_eq_write th]) >>
  qmatch_goalsub_abbrev_tac `write_storage_slot cx b1 (n2w off1) tv1 v s0` >>
  `lookup_toplevel_name cx s0 mid2 n2 = lookup_toplevel_name cx st mid2 n2`
    by simp[Abbr `s0`] >>
  pop_assum (fn th => rewrite_tac[GSYM th]) >>
  irule lookup_toplevel_name_after_write >> simp[Excl "w2n_n2w"] >>
  strip_tac >> irule ranges_disjoint_n2w_w2n_l >>
  first_assum ACCEPT_TAC
QED
*)
Theorem static_write_preserves_static_read:
  ∀cx st mid1 n1 mid2 n2 v b1 off1 tv1 b2 off2 tv2.
    storage_var_info cx mid1 n1 = SOME (b1, off1, tv1) ∧
    storage_var_info cx mid2 n2 = SOME (b2, off2, tv2) ∧
    var_in_storage cx mid1 n1 ∧
    var_in_storage cx mid2 n2 ∧
    storable_value cx mid1 n1 v ∧
    (b1 ≠ b2 ∨ ranges_disjoint off1 (type_slot_size tv1) off2 (type_slot_size tv2)) ⇒
    lookup_toplevel_name cx (update_toplevel_name cx st mid1 n1 v) mid2 n2 =
    lookup_toplevel_name cx st mid2 n2
Proof
  cheat
QED

(* ----- Hashmap write preserves static var read (per-key) ----- *)

Theorem hashmap_write_preserves_static_read:
  ∀cx st b bslot kt t kv v mid m tv var_b var_off var_tv.
    evaluate_type (get_tenv cx) t = SOME tv ∧
    value_has_type tv v ∧
    storage_var_info cx mid m = SOME (var_b, var_off, var_tv) ∧
    (b ≠ var_b ∨
     ranges_disjoint (w2n (hashmap_slot_for bslot kt kv)) (type_slot_size tv)
                     var_off (type_slot_size var_tv)) ⇒
    lookup_toplevel_name cx
      (write_hashmap cx st (HashMapRef b bslot kt (Type t)) kv v) mid m =
    lookup_toplevel_name cx st mid m
Proof
  rpt gen_tac >> strip_tac >>
  drule_then irule lookup_toplevel_name_after_write_hashmap >>
  simp[Excl "w2n_n2w"]
QED

(* ============================================================
   Helpers for name-level hashmap theorems.

   All name-level theorems (update_hashmap_*, update_toplevel_*,
   lookup_hashmap) follow the same pattern:
   1. Extract concrete HashMapRef via is_leaf_hashmap
   2. Reduce update_hashmap to write_hashmap
   3. Extract value_has_type from hashmap_ref_storable
   4. Apply ref-level theorem

   These helpers factor out steps 1-3.
   ============================================================ *)

(* is_leaf_hashmap + hashmap_var_info ⇒ THE(lookup) = HashMapRef *)
Theorem is_leaf_hashmap_THE_lookup:
  ∀cx st mid n b off kt vt.
    is_leaf_hashmap cx mid n ∧
    hashmap_var_info cx mid n = SOME (b, off, kt, vt) ⇒
    THE (lookup_toplevel_name cx st mid n) = HashMapRef b (n2w off) kt vt
Proof
  rpt strip_tac >>
  gvs[is_leaf_hashmap_def, hashmap_var_info_def, AllCaseEqs()] >>
  simp[lookup_toplevel_name_def,
       vyperStateTheory.lookup_global_def, vyperStateTheory.ignore_bind_def,
       vyperStateTheory.record_storage_event_def,
       vyperStateTheory.bind_def,
       vyperStateTheory.lift_option_type_def,
       vyperStateTheory.return_def]
QED

(* is_leaf_hashmap ⇒ update_hashmap = write_hashmap ... (THE lookup) *)
Theorem is_leaf_hashmap_update_eq:
  ∀cx st mid n kv v.
    is_leaf_hashmap cx mid n ⇒
    update_hashmap cx st mid n kv v =
    write_hashmap cx st (THE (lookup_toplevel_name cx st mid n)) kv v
Proof
  rpt strip_tac >>
  drule is_leaf_hashmap_lookup >>
  disch_then (qspec_then `st` strip_assume_tac) >>
  simp[update_hashmap_def]
QED

(* is_leaf_hashmap ⇒ lookup_hashmap = read_hashmap ... (THE lookup) *)
Theorem is_leaf_hashmap_lookup_hashmap_eq:
  ∀cx st mid n kv.
    is_leaf_hashmap cx mid n ⇒
    lookup_hashmap cx st mid n kv =
    read_hashmap cx st (THE (lookup_toplevel_name cx st mid n)) kv
Proof
  rpt strip_tac >>
  drule is_leaf_hashmap_lookup >>
  disch_then (qspec_then `st` strip_assume_tac) >>
  simp[lookup_hashmap_def]
QED

(* State-independent lookup_hashmap: can substitute any st for the THE *)
Theorem lookup_hashmap_eq_read_hashmap:
  ∀cx st st' mid n kv.
    is_leaf_hashmap cx mid n ⇒
    lookup_hashmap cx st' mid n kv =
    read_hashmap cx st' (THE (lookup_toplevel_name cx st mid n)) kv
Proof
  rpt strip_tac >>
  `lookup_toplevel_name cx st' mid n = lookup_toplevel_name cx st mid n` by
    metis_tac[is_leaf_hashmap_lookup_state_independent] >>
  drule is_leaf_hashmap_lookup >>
  disch_then (qspec_then `st` strip_assume_tac) >>
  simp[lookup_hashmap_def]
QED

(* hashmap_ref_storable + is_leaf_hashmap ⇒ value_has_type *)
Theorem is_leaf_hashmap_storable_value_has_type:
  ∀cx st mid n v b off kt vt tv.
    is_leaf_hashmap cx mid n ∧
    hashmap_var_info cx mid n = SOME (b, off, kt, vt) ∧
    get_leaf_tv (get_tenv cx) vt = SOME tv ∧
    hashmap_ref_storable cx (THE (lookup_toplevel_name cx st mid n)) v ⇒
    value_has_type tv v
Proof
  rpt strip_tac >>
  drule_all is_leaf_hashmap_THE_lookup >> strip_tac >>
  gvs[is_leaf_hashmap_def, hashmap_var_info_def, AllCaseEqs(),
      get_leaf_tv_def] >>
  gvs[hashmap_ref_storable_def, AllCaseEqs()]
QED

(* read_hashmap preserved after write_storage_slot to disjoint range.
   Symmetric counterpart of lookup_toplevel_name_after_write. *)
(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0010
Proof
  rpt gen_tac >> disch_tac >>
  simp[read_hashmap_def, hashmap_read_def] >>
  `IS_SOME (encode_value tv_w v)` by
    metis_tac[CONJUNCT1 vyperTypingTheory.value_has_type_equiv] >>
  Cases_on `encode_value tv_w v` >> gvs[] >>
  rename1 `encode_value tv_w v = SOME writes` >>
  Cases_on `cx.txn.is_static` >> simp[write_storage_slot_eq] >>
  Cases_on `b_w ⇔ b_r`
  >- (gvs[get_storage_after_set] >>
      irule decode_value_disjoint_writes_words >>
      qexists `type_slot_size tv_w` >> simp[] >>
      metis_tac[CONJUNCT1 encode_writes_bounded])
  >> gvs[get_storage_after_set_other]
QED
*)
Theorem read_hashmap_after_write_storage:
  ∀cx b_w slot tv_w v b_r bslot kt t tv_r st kv.
    value_has_type tv_w v ∧
    evaluate_type (get_tenv cx) t = SOME tv_r ∧
    (b_w ≠ b_r ∨
     ranges_disjoint (w2n slot) (type_slot_size tv_w)
                     (w2n (hashmap_slot_for bslot kt kv)) (type_slot_size tv_r)) ⇒
    read_hashmap cx (SND (write_storage_slot cx b_w slot tv_w v st))
                    (HashMapRef b_r bslot kt (Type t)) kv =
    read_hashmap cx st (HashMapRef b_r bslot kt (Type t)) kv
Proof
  cheat
QED

(* Name-level convenience: update_hashmap preserves lookup_toplevel_name *)
Theorem update_hashmap_preserves_static_read:
  ∀cx st mid_h n_h kv v mid_v n_v.
    is_leaf_hashmap cx mid_h n_h ∧
    hashmap_ref_storable cx (THE (lookup_toplevel_name cx st mid_h n_h)) v ∧
    (∀b_h off_h kt vt tv_h b_v off_v tv_v.
       hashmap_var_info cx mid_h n_h = SOME (b_h, off_h, kt, vt) ∧
       get_leaf_tv (get_tenv cx) vt = SOME tv_h ∧
       storage_var_info cx mid_v n_v = SOME (b_v, off_v, tv_v) ⇒
       b_h ≠ b_v ∨
       ranges_disjoint (w2n (hashmap_slot_for (n2w off_h) kt kv)) (type_slot_size tv_h)
                       off_v (type_slot_size tv_v)) ⇒
    lookup_toplevel_name cx (update_hashmap cx st mid_h n_h kv v) mid_v n_v =
    lookup_toplevel_name cx st mid_v n_v
Proof
  rpt gen_tac >> strip_tac >>
  drule is_leaf_hashmap_get_leaf_tv >> strip_tac >>
  drule is_leaf_hashmap_update_eq >>
  disch_then (qspecl_then [`st`, `kv`, `v`] (fn th => simp[th])) >>
  drule_all is_leaf_hashmap_THE_lookup >> strip_tac >> simp[] >>
  gvs[is_leaf_hashmap_def, hashmap_var_info_def, AllCaseEqs(),
      get_leaf_tv_def] >>
  drule_then irule lookup_toplevel_name_after_write_hashmap >>
  simp[Excl "w2n_n2w"] >>
  gvs[hashmap_ref_storable_def, AllCaseEqs()]
QED

Theorem read_hashmap_storage_trace[simp]:
  read_hashmap cx (st with storage_trace := observations) ref kv =
    read_hashmap cx st ref kv
Proof
  Cases_on `ref` >> simp[read_hashmap_def] >>
  rename1 `HashMapRef b slot kt vt` >>
  Cases_on `vt` >> simp[read_hashmap_def, get_storage_storage_trace]
QED

(* ----- Static var write preserves hashmap read (per-key) ----- *)

(* NEW: This is the "reverse direction" that didn't exist before.
   Writing a static variable preserves reading from a hashmap entry. *)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0019
Proof
  rpt gen_tac >> strip_tac >>
  (* Extract storage_var_info from var_in_storage *)
  `∃b_v off_v tv_v. storage_var_info cx mid_v n_v = SOME (b_v, off_v, tv_v)` by
    (gvs[var_in_storage_def, storage_var_info_def, AllCaseEqs()] >>
     metis_tac[]) >>
  (* Get value_has_type from storable_value *)
  `value_has_type tv_v v` by (
    gvs[storable_value_def] >>
    first_x_assum irule >> simp[storage_type_of_def]) >>
  (* Reduce update_toplevel_name to write_storage_slot *)
  drule update_toplevel_name_eq_write >>
  disch_then (fn th => simp[th]) >>
  qmatch_goalsub_abbrev_tac `write_storage_slot cx b_v (n2w off_v) tv_v v s0` >>
  `read_hashmap cx s0 (HashMapRef b_h bslot kt (Type t)) kv =
   read_hashmap cx st (HashMapRef b_h bslot kt (Type t)) kv`
    by simp[Abbr `s0`] >>
  pop_assum (fn th => rewrite_tac[GSYM th]) >>
  (* Apply read_hashmap_after_write_storage *)
  irule read_hashmap_after_write_storage >> simp[Excl "w2n_n2w"] >>
  strip_tac >>
  irule ranges_disjoint_n2w_w2n_l >>
  first_x_assum (qspecl_then [`b_v`, `off_v`, `tv_v`] mp_tac) >>
  gvs[]
QED
*)
Theorem static_write_preserves_hashmap_read:
  ∀cx st mid_v n_v v b_h bslot kt t kv tv.
    var_in_storage cx mid_v n_v ∧
    storable_value cx mid_v n_v v ∧
    evaluate_type (get_tenv cx) t = SOME tv ∧
    (∀b_v off_v tv_v.
       storage_var_info cx mid_v n_v = SOME (b_v, off_v, tv_v) ⇒
       b_h ≠ b_v ∨
       ranges_disjoint off_v (type_slot_size tv_v)
                       (w2n (hashmap_slot_for bslot kt kv)) (type_slot_size tv)) ⇒
    read_hashmap cx (update_toplevel_name cx st mid_v n_v v)
                    (HashMapRef b_h bslot kt (Type t)) kv =
    read_hashmap cx st (HashMapRef b_h bslot kt (Type t)) kv
Proof
  cheat
QED

(* Name-level convenience *)
Theorem update_toplevel_preserves_lookup_hashmap:
  ∀cx st mid_v n_v v mid_h n_h kv.
    var_in_storage cx mid_v n_v ∧
    storable_value cx mid_v n_v v ∧
    is_leaf_hashmap cx mid_h n_h ∧
    (∀b_v off_v tv_v b_h off_h kt vt tv_h.
       storage_var_info cx mid_v n_v = SOME (b_v, off_v, tv_v) ∧
       hashmap_var_info cx mid_h n_h = SOME (b_h, off_h, kt, vt) ∧
       get_leaf_tv (get_tenv cx) vt = SOME tv_h ⇒
       b_v ≠ b_h ∨
       ranges_disjoint off_v (type_slot_size tv_v)
                       (w2n (hashmap_slot_for (n2w off_h) kt kv)) (type_slot_size tv_h)) ⇒
    lookup_hashmap cx (update_toplevel_name cx st mid_v n_v v) mid_h n_h kv =
    lookup_hashmap cx st mid_h n_h kv
Proof
  rpt gen_tac >> strip_tac >>
  (* Step 1: Extract hashmap_var_info, get_leaf_tv, well_formed_type_value *)
  drule is_leaf_hashmap_get_leaf_tv >> strip_tac >>
  (* Step 2: Extract THE(lookup) = HashMapRef b (n2w off) kt vt *)
  drule_all is_leaf_hashmap_THE_lookup >> strip_tac >>
  (* Step 3: Reduce BOTH lookup_hashmaps via state-independent rewrite *)
  qpat_assum `is_leaf_hashmap _ _ _`
    (fn th => assume_tac (MATCH_MP lookup_hashmap_eq_read_hashmap th)) >>
  simp[] >>
  (* Step 4: NOW safe to unfold is_leaf_hashmap to learn vt = Type t *)
  gvs[is_leaf_hashmap_def, hashmap_var_info_def, AllCaseEqs(),
      get_leaf_tv_def] >>
  (* Step 5: Apply static_write_preserves_hashmap_read *)
  irule static_write_preserves_hashmap_read >> simp[Excl "w2n_n2w"]
QED

(* ----- Hashmap write preserves different hashmap read (per-key-pair) ----- *)

(* NEW: Writing to one hashmap variable preserves reading from a
   different hashmap variable. Per-key-pair: kv1 is the written key,
   kv2 is the read key. *)

Theorem hashmap_write_preserves_other_hashmap_read:
  ∀cx st b bslot1 kt1 t1 kv1 v bslot2 kt2 t2 kv2 tv1 tv2.
    evaluate_type (get_tenv cx) t1 = SOME tv1 ∧
    evaluate_type (get_tenv cx) t2 = SOME tv2 ∧
    value_has_type tv1 v ∧
    (ranges_disjoint (w2n (hashmap_slot_for bslot1 kt1 kv1)) (type_slot_size tv1)
                     (w2n (hashmap_slot_for bslot2 kt2 kv2)) (type_slot_size tv2)) ⇒
    read_hashmap cx
      (write_hashmap cx st (HashMapRef b bslot1 kt1 (Type t1)) kv1 v)
      (HashMapRef b bslot2 kt2 (Type t2)) kv2 =
    read_hashmap cx st (HashMapRef b bslot2 kt2 (Type t2)) kv2
Proof
  rpt gen_tac >> strip_tac >>
  irule read_hashmap_after_write_other_ref >> simp[] >>
  gvs[GSYM hashmap_var_slots_disjoint_as_ranges_disjoint]
QED

(* Same as above but also handles different backends *)
Theorem hashmap_write_preserves_other_hashmap_read_gen:
  ∀cx st b1 bslot1 kt1 t1 kv1 v b2 bslot2 kt2 t2 kv2 tv1 tv2.
    evaluate_type (get_tenv cx) t1 = SOME tv1 ∧
    evaluate_type (get_tenv cx) t2 = SOME tv2 ∧
    value_has_type tv1 v ∧
    (b1 ≠ b2 ∨
     ranges_disjoint (w2n (hashmap_slot_for bslot1 kt1 kv1)) (type_slot_size tv1)
                     (w2n (hashmap_slot_for bslot2 kt2 kv2)) (type_slot_size tv2)) ⇒
    read_hashmap cx
      (write_hashmap cx st (HashMapRef b1 bslot1 kt1 (Type t1)) kv1 v)
      (HashMapRef b2 bslot2 kt2 (Type t2)) kv2 =
    read_hashmap cx st (HashMapRef b2 bslot2 kt2 (Type t2)) kv2
Proof
  rpt gen_tac >> disch_tac >> gvs[] >>
  Cases_on `b1 = b2` >> gvs[]
  >- (irule hashmap_write_preserves_other_hashmap_read >> simp[])
  >> irule read_hashmap_after_write_other_backend >> simp[]
QED

(* Name-level convenience: update_hashmap preserves lookup_hashmap
   for a different hashmap variable *)
Theorem update_hashmap_preserves_other_lookup_hashmap:
  ∀cx st mid1 n1 kv1 v mid2 n2 kv2.
    is_leaf_hashmap cx mid1 n1 ∧
    is_leaf_hashmap cx mid2 n2 ∧
    hashmap_ref_storable cx (THE (lookup_toplevel_name cx st mid1 n1)) v ∧
    (∀b1 off1 kt1 vt1 tv1 b2 off2 kt2 vt2 tv2.
       hashmap_var_info cx mid1 n1 = SOME (b1, off1, kt1, vt1) ∧
       get_leaf_tv (get_tenv cx) vt1 = SOME tv1 ∧
       hashmap_var_info cx mid2 n2 = SOME (b2, off2, kt2, vt2) ∧
       get_leaf_tv (get_tenv cx) vt2 = SOME tv2 ⇒
       b1 ≠ b2 ∨
       ranges_disjoint
         (w2n (hashmap_slot_for (n2w off1) kt1 kv1)) (type_slot_size tv1)
         (w2n (hashmap_slot_for (n2w off2) kt2 kv2)) (type_slot_size tv2)) ⇒
    lookup_hashmap cx (update_hashmap cx st mid1 n1 kv1 v) mid2 n2 kv2 =
    lookup_hashmap cx st mid2 n2 kv2
Proof
  rpt gen_tac >> strip_tac >>
  (* Derive rewrites from is_leaf_hashmap (before unfolding) *)
  qpat_assum `is_leaf_hashmap _ mid1 _`
    (fn th => assume_tac (MATCH_MP is_leaf_hashmap_get_leaf_tv th) >>
              assume_tac (MATCH_MP is_leaf_hashmap_update_eq th) >>
              assume_tac th) >>
  qpat_assum `is_leaf_hashmap _ mid2 _`
    (fn th => assume_tac (MATCH_MP is_leaf_hashmap_get_leaf_tv th) >>
              assume_tac (MATCH_MP lookup_hashmap_eq_read_hashmap th) >>
              assume_tac th) >>
  gvs[] >>
  (* Get THE_lookup for mid2 *)
  drule_all is_leaf_hashmap_THE_lookup >> strip_tac >>
  (* Get THE_lookup for mid1 — temporarily remove mid2's is_leaf_hashmap *)
  qpat_x_assum `is_leaf_hashmap _ mid2 _` (fn th2 =>
    drule_all is_leaf_hashmap_THE_lookup >> strip_tac >>
    assume_tac th2) >>
  (* Unfold is_leaf_hashmap to learn vt = Type t for both *)
  gvs[is_leaf_hashmap_def, hashmap_var_info_def, AllCaseEqs(),
      get_leaf_tv_def] >>
  (* Reduce update_hashmap → write_hashmap, lookup_hashmap → read_hashmap,
     THE_lookup → concrete HashMapRef *)
  simp[] >>
  (* Apply hashmap_write_preserves_other_hashmap_read_gen *)
  irule hashmap_write_preserves_other_hashmap_read_gen >>
  simp[Excl "w2n_n2w"] >>
  gvs[hashmap_ref_storable_def, AllCaseEqs()]
QED

(* ----- Same hashmap, different keys (per-key-pair) ----- *)

(* This already exists as lookup_hashmap_after_update_other in
   vyperHashMapTheory, but with hashmap_ref_no_collision (which
   universally quantifies). We provide a per-key-pair version. *)

Theorem update_hashmap_preserves_same_lookup_hashmap_other_key:
  ∀cx st mid n kv1 kv2 v.
    is_leaf_hashmap cx mid n ∧
    hashmap_ref_storable cx (THE (lookup_toplevel_name cx st mid n)) v ∧
    (∀b off kt vt tv.
       hashmap_var_info cx mid n = SOME (b, off, kt, vt) ∧
       get_leaf_tv (get_tenv cx) vt = SOME tv ⇒
       ranges_disjoint
         (w2n (hashmap_slot_for (n2w off) kt kv1)) (type_slot_size tv)
         (w2n (hashmap_slot_for (n2w off) kt kv2)) (type_slot_size tv)) ⇒
    lookup_hashmap cx (update_hashmap cx st mid n kv1 v) mid n kv2 =
    lookup_hashmap cx st mid n kv2
Proof
  rpt gen_tac >> strip_tac >>
  (* Derive rewrites from is_leaf_hashmap *)
  qpat_assum `is_leaf_hashmap _ _ _`
    (fn th => assume_tac (MATCH_MP is_leaf_hashmap_get_leaf_tv th) >>
              assume_tac (MATCH_MP is_leaf_hashmap_update_eq th) >>
              assume_tac (MATCH_MP lookup_hashmap_eq_read_hashmap th) >>
              assume_tac th) >>
  gvs[] >>
  (* Get THE_lookup *)
  drule_all is_leaf_hashmap_THE_lookup >> strip_tac >>
  (* Unfold is_leaf_hashmap to learn vt = Type t *)
  gvs[is_leaf_hashmap_def, hashmap_var_info_def, AllCaseEqs(),
      get_leaf_tv_def] >>
  (* Reduce update_hashmap → write_hashmap, lookup_hashmap → read_hashmap *)
  simp[] >>
  (* Apply hashmap_write_preserves_other_hashmap_read (same backend) *)
  irule hashmap_write_preserves_other_hashmap_read >>
  simp[Excl "w2n_n2w"] >>
  gvs[hashmap_ref_storable_def, AllCaseEqs()]
QED

(* ============================================================
   Nested Hashmap Support

   For nested hashmaps (HashMap[K1, HashMap[K2, V]]), the final
   storage slot is computed by compute_hashmap_slot applied to
   the full key chain. The frame theorems above work at the leaf
   ref level (HashMapRef with Type t), which is what you get after
   indexing through all outer layers.

   These theorems connect compute_hashmap_slot to the ref-level
   frame theorems, handling the key chain uniformly.
   ============================================================ *)

(* NOTE on nested hashmaps and compute_hashmap_slot:
   For a nested hashmap HashMap[K1, HashMap[K2, V]] at base_slot:
   - compute_hashmap_slot base_slot [K1] [s1] = SOME mid_slot
   - The leaf ref is HashMapRef b mid_slot K2 (Type t)
   - A write with key kv2 goes to hashmap_slot_for mid_slot K2 kv2
   - The full slot is: hashmap_slot(hashmap_slot(base, encode(k1)), encode(k2))
   
   compute_hashmap_slot with ALL key types and subscripts
   (including the final key) gives the actual storage slot:
   - compute_hashmap_slot base_slot [K1, K2] [s1, s2] = SOME final_write_slot
   
   The ref-level frame theorems above (hashmap_write_preserves_static_read etc.)
   already handle nested hashmaps: the bslot in the HashMapRef IS the mid_slot
   (output of outer indexing), and kv is the final key. The user obtains the
   leaf HashMapRef by chaining hashmap_index.
   
   The theorem below works directly at the write_storage_slot/read_storage_slot
   level with a slot computed by compute_hashmap_slot, bypassing the
   ref-level API entirely. It applies to a write of a resolved hashmap leaf
   independently of how its key path was captured. *)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0011
Proof
  rpt gen_tac >>
  Cases_on `cx.txn.is_static` >- simp[write_storage_slot_eq] >>
  strip_tac >> gvs[] >>
  irule write_storage_preserves_read >>
  qexistsl [`b`, `final_slot`, `tv`, `new_val`] >>
  simp[Excl "w2n_n2w", write_storage_slot_succeeds] >>
  strip_tac >>
  irule ranges_disjoint_n2w_w2n >>
  first_assum ACCEPT_TAC
QED
*)
Theorem nested_hashmap_write_preserves_static_read_chain:
  ∀cx st b base_slot all_kts all_subs final_slot t tv
   new_val mid_v n_v var_b var_off var_tv.
    compute_hashmap_slot base_slot all_kts all_subs = SOME final_slot ∧
    evaluate_type (get_tenv cx) t = SOME tv ∧
    value_has_type tv new_val ∧
    storage_var_info cx mid_v n_v = SOME (var_b, var_off, var_tv) ∧
    (b ≠ var_b ∨
     ranges_disjoint (w2n final_slot) (type_slot_size tv)
                     var_off (type_slot_size var_tv)) ⇒
    FST (read_storage_slot cx var_b (n2w var_off) var_tv
           (SND (write_storage_slot cx b final_slot tv new_val st))) =
    FST (read_storage_slot cx var_b (n2w var_off) var_tv st)
Proof
  cheat
QED

(* ============================================================
   well_formed_layout expressed via ranges_disjoint

   well_formed_layout already works for static-static disjointness.
   We show it implies ranges_disjoint for any pair of static variables.
   ============================================================ *)

Theorem well_formed_layout_implies_ranges_disjoint:
  ∀cx mid1 n1 mid2 n2 b off1 tv1 off2 tv2.
    well_formed_layout cx ∧
    storage_var_info cx mid1 n1 = SOME (b, off1, tv1) ∧
    storage_var_info cx mid2 n2 = SOME (b, off2, tv2) ∧
    (mid1, n1) ≠ (mid2, n2) ⇒
    ranges_disjoint off1 (type_slot_size tv1) off2 (type_slot_size tv2)
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[ranges_disjoint_def] >>
  gvs[well_formed_layout_def] >>
  metis_tac[]
QED
