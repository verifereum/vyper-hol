Theory bodyFullExtendSlotsDecode
Ancestors
  storageDecodeAgree storageCopyLive placeStoreStorage exprSimAggregateEncoding
  vyperEncodeDecode vyperTyping vyperStorage vfmState valueEncodingProps
  accountsRelProps venomState arithmetic list rich_list words

Triviality extend_decode_dyn_indexed:
  !vs st off tv n.
    decode_dyn_array st off tv n = SOME vs <=>
    n = LENGTH vs /\
    !i. i < LENGTH vs ==>
      decode_value st (off+i*type_slot_size tv) tv = SOME (EL i vs)
Proof
  Induct
  >- (rpt gen_tac >> Cases_on `n` >>
      simp[Once decode_value_def, AllCaseEqs()]) >>
  rpt gen_tac >> Cases_on `n`
  >- simp[Once decode_value_def] >>
  simp[Once decode_value_def, AllCaseEqs()] >>
  eq_tac
  >- (strip_tac >> simp[] >> rpt strip_tac >> Cases_on `i` >>
      fs[MULT_CLAUSES, AC ADD_ASSOC ADD_COMM]) >>
  strip_tac >> simp[] >> conj_tac
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  rpt strip_tac >> first_x_assum (qspec_then `SUC i` mp_tac) >>
  simp[MULT_CLAUSES, AC ADD_ASSOC ADD_COMM]
QED

Triviality extend_decode_dynamic_indexed:
  decode_value st off (ArrayTV tv (Dynamic cap)) = SOME (ArrayV (DynArrayV vs)) <=>
  w2n (read_slot st off) = LENGTH vs /\ LENGTH vs <= cap /\
  !i. i < LENGTH vs ==>
    decode_value st (off+1+i*type_slot_size tv) tv = SOME (EL i vs)
Proof
  simp[Once decode_value_def, AllCaseEqs(), extend_decode_dyn_indexed] >>
  Cases_on `w2n (read_slot st off) <= cap` >>
  simp[MIN_ALT] >>
  metis_tac[]
QED

Theorem extend_apply_writes_payload:
  !ks st. apply_writes dw (MAP (\j. (q+j,rd j)) ks) st =
    FOLDL (\u j. update_storage (dw+n2w (q+j)) (rd j) u) st ks
Proof
  simp[place_store_apply_writes_fold, FOLDL_MAP]
QED

Theorem extend_bounded_support:
  EVERY (value_has_type tv) ys /\
  (!k. MEM k ks <=> ?i writes j. i < LENGTH ys /\
    encode_value tv (EL i ys) = SOME writes /\ MEM j (MAP FST writes) /\
    k = i*type_slot_size tv+j) ==>
  !k. MEM k ks ==> k < LENGTH ys*type_slot_size tv
Proof
  strip_tac >> rpt strip_tac >> gvs[EVERY_EL] >>
  `j < type_slot_size tv` by
    (drule (CONJUNCT1 encode_writes_bounded) >> simp[]) >>
  `i * type_slot_size tv + type_slot_size tv <= LENGTH ys * type_slot_size tv` by
    (qpat_assum `i < LENGTH ys` (mp_tac o MATCH_MP array_element_slot_bound) >>
     disch_then (qspecl_then [`type_slot_size tv`, `0`] mp_tac) >> simp[]) >>
  decide_tac
QED

Triviality extend_slots_prefix_frame:
  (!j. MEM j ks ==> j < n) /\
  0 < q /\ w2n dw+q+n <= dimword (:256) /\
  w2n dw < off /\ off+type_slot_size tv <= w2n dw+q ==>
  decode_value (update_storage dw len
    (FOLDL (\u j. update_storage (dw+n2w (q+j)) (rd j) u) st ks)) off tv =
  decode_value st off tv
Proof
  strip_tac >>
  `update_storage dw len = apply_writes (n2w (w2n dw)) [(0,len)]` by
    simp[FUN_EQ_THM, apply_writes_def] >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  irule EQ_TRANS >>
  qexists_tac `decode_value (FOLDL (\u j. update_storage
    (dw+n2w (q+j)) (rd j) u) st ks) off tv` >>
  conj_tac
  >- (irule (Q.INST [`sz` |-> `1`] (SPEC_ALL decode_value_disjoint_writes)) >>
      simp[] >> decide_tac) >>
  rewrite_tac[GSYM extend_apply_writes_payload] >>
  `apply_writes dw (MAP (\j. (q+j,rd j)) ks) st =
     apply_writes (n2w (w2n dw+q)) (MAP (\j. (j,rd j)) ks) st` by
    (simp[place_store_apply_writes_fold, FOLDL_MAP, GSYM word_add_n2w,
          WORD_ADD_ASSOC]) >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  irule decode_value_disjoint_writes >>
  `off + type_slot_size tv <= dimword (:256)` by decide_tac >>
  simp[MAP_MAP_o, combinTheory.o_DEF, MEM_MAP] >>
  qexists_tac `n` >> conj_tac >- metis_tac[pairTheory.FST] >> decide_tac
QED

(* All writes to a given key have the same value, so the lookup is
   independent of the order or multiplicity of the support list. *)
Theorem extend_storage_lookup_update:
  lookup_storage k (update_storage a w st) =
  if k = a then w else lookup_storage k st
Proof
  simp[lookup_storage_def, update_storage_def, combinTheory.APPLY_UPDATE_THM] >>
  metis_tac[]
QED

Triviality extend_slots_lookup_hit:
  !ks st. (!j:num. MEM j ks /\ addr j = addr p ==> j = p) ==>
  lookup_storage (addr p)
    (FOLDL (\u j. update_storage (addr j) (rd j) u) st ks) =
    if MEM p ks then rd p else lookup_storage (addr p) st
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `update_storage (addr h) (rd h) st` mp_tac) >>
  (impl_tac >- metis_tac[]) >> disch_then SUBST1_TAC >>
  simp[extend_storage_lookup_update] >> metis_tac[]
QED

Theorem extend_slots_fold_slot:
  p < n /\ (!j. MEM j ks ==> j < n) /\ 0 < q /\
  w2n dw+q+n <= dimword (:256) ==>
  lookup_storage (n2w (w2n dw+q+p))
    (update_storage dw len
      (FOLDL (\u j. update_storage (dw+n2w (q+j)) (rd j) u) st ks)) =
  if MEM p ks then rd p else lookup_storage (n2w (w2n dw+q+p)) st
Proof
  strip_tac >>
  `w2n dw < w2n dw+q+p /\ w2n dw+q+p < dimword (:256)` by decide_tac >>
  `n2w (w2n dw+q+p):bytes32 <> dw` by
    (once_rewrite_tac[GSYM w2n_11] >> simp[Excl "w2n_11", w2n_n2w, LESS_MOD]) >>
  simp[extend_storage_lookup_update] >>
  `n2w (p+(q+w2n dw)):bytes32 = dw+n2w (p+q)` by
    simp_tac bool_ss [GSYM word_add_n2w, n2w_w2n, AC WORD_ADD_ASSOC WORD_ADD_COMM] >>
  pop_assum SUBST1_TAC >>
  qspecl_then [`ks`, `st`] mp_tac
    (Q.INST [`addr` |-> `\j. dw+n2w (j+q)`] extend_slots_lookup_hit) >>
  asm_simp_tac bool_ss [] >> disch_then irule >>
  rpt strip_tac >>
  `j < n` by simp[] >>
  `j+q < dimword (:256) /\ p+q < dimword (:256)` by decide_tac >>
  fs[WORD_EQ_ADD_LCANCEL, LESS_MOD]
QED

(* Compare against a canonical encoding of this element written over the
   resulting bank. Unwritten slots therefore need no memory agreement. *)
Triviality extend_decode_written_element:
  well_formed_type_value tv /\ value_has_type tv v /\
  val_in_memory tv v off s.vs_memory /\ encode_value tv v = SOME writes /\
  (bslot:num) + type_slot_size tv <= dimword (:256) /\
  (!j. MEM j (MAP FST writes) ==>
    lookup_storage (n2w (bslot+j)) st = mload (off+32*j) s) ==>
  decode_value st bslot tv = SOME v
Proof
  strip_tac >>
  `decode_value (apply_writes (n2w bslot) writes st) bslot tv = SOME v` by
    metis_tac[encode_decode_roundtrip_all, encode_decode_roundtrip_ok_def] >>
  Cases_on `type_slot_size tv = 0`
  >- (`writes = []` by
        (Cases_on `writes` >> gvs[] >>
         drule (CONJUNCT1 encode_writes_bounded) >> simp[] >>
         qexists_tac `FST h` >> simp[]) >>
      fs[apply_writes_def]) >>
  `w2n (n2w bslot : bytes32) = bslot` by
    (`bslot < dimword (:256)` by decide_tac >> simp[w2n_n2w, LESS_MOD]) >>
  `storage_range_agree (apply_writes (n2w bslot) writes st) st (n2w bslot) tv` suffices_by
    metis_tac[decode_value_storage_range_agree] >>
  simp[storage_range_agree_def] >> rpt strip_tac >>
  `w2n k = bslot + (w2n k - bslot) /\ w2n k - bslot < type_slot_size tv` by decide_tac >>
  qabbrev_tac `j = w2n k - bslot` >>
  `k = n2w (bslot+j)` by metis_tac[n2w_w2n] >>
  Cases_on `MEM j (MAP FST writes)`
  >- (qpat_assum `!j. MEM j _ ==> lookup_storage _ _ = _` drule >> strip_tac >>
      asm_simp_tac bool_ss [GSYM mem_word_at_eq_mload] >> sym_tac >>
      drule encode_value_memory_live >>
      disch_then drule >> disch_then drule >> disch_then drule >>
      disch_then (qspecl_then [`n2w bslot`, `st`, `j`, `b`] mp_tac) >>
      asm_simp_tac bool_ss [] >> metis_tac[]) >>
  `lookup_storage (n2w (bslot+j)) (apply_writes (n2w bslot) writes st) =
   lookup_storage (n2w (bslot+j)) st` by
    (irule apply_writes_lookup_miss_num >> rpt strip_tac >>
     `off' < type_slot_size tv` by
       (drule (CONJUNCT1 encode_writes_bounded) >> simp[]) >>
     `bslot+off' < dimword (:256) /\ bslot+j < dimword (:256)` by decide_tac >>
     qpat_x_assum `n2w _ = n2w _` mp_tac >>
     asm_simp_tac bool_ss [n2w_11, LESS_MOD] >>
     `off' <> j` by metis_tac[] >> decide_tac) >>
  metis_tac[]
QED

Triviality extend_slots_suffix_element:
  well_formed_type_value tv /\ value_has_type tv v /\
  val_in_memory tv v (src+32*(i*type_slot_size tv)) s.vs_memory /\
  encode_value tv v = SOME writes /\
  (!j. MEM j (MAP FST writes) ==> MEM (i*type_slot_size tv+j) ks) /\
  (!j. MEM j ks ==> j < n) /\ 0 < q /\
  w2n dw+q+n <= dimword (:256) /\ i*type_slot_size tv+type_slot_size tv <= n ==>
  decode_value (update_storage dw len
    (FOLDL (\u j. update_storage (dw+n2w (q+j)) (mload (src+32*j) s) u) st ks))
    (w2n dw+q+i*type_slot_size tv) tv = SOME v
Proof
  strip_tac >> irule extend_decode_written_element >>
  `w2n dw+q+i*type_slot_size tv+type_slot_size tv <= dimword (:256)` by decide_tac >>
  asm_simp_tac bool_ss [] >>
  qexistsl_tac [`src+32*(i*type_slot_size tv)`, `s`, `writes`] >>
  asm_simp_tac bool_ss [] >> rpt strip_tac >>
  `MEM (i*type_slot_size tv+j) ks` by simp[] >>
  `i*type_slot_size tv+j < n` by simp[] >>
  drule_all extend_slots_fold_slot >>
  disch_then (qspecl_then [`st`, `\p. mload (src+32*p) s`, `len`] mp_tac) >>
  asm_simp_tac bool_ss [LEFT_ADD_DISTRIB, AC ADD_ASSOC ADD_COMM]
QED

Theorem extend_slots_fold_decode:
  decode_value st (w2n dw) (ArrayTV tv (Dynamic cap)) = SOME (ArrayV (DynArrayV xs)) /\
  cap < dimword (:256) /\ LENGTH xs + LENGTH ys <= cap /\
  w2n dw+1+(LENGTH xs+LENGTH ys)*type_slot_size tv <= dimword (:256) /\
  evaluate_type tenv elem = SOME tv /\
  well_formed_type_value tv /\ EVERY (value_has_type tv) ys /\
  val_in_memory (ArrayTV tv (Dynamic source_cap)) (ArrayV (DynArrayV ys))
    (w2n (old:bytes32)) s.vs_memory /\
  (!k. MEM k ks <=> ?i writes j. i < LENGTH ys /\
    encode_value tv (EL i ys) = SOME writes /\ MEM j (MAP FST writes) /\
    k = i*type_slot_size tv+j) ==>
  decode_value (update_storage dw (n2w (LENGTH xs+LENGTH ys))
    (FOLDL (\u j. update_storage (dw+n2w (1+LENGTH xs*type_slot_size tv+j))
      (mload (w2n old+32+32*j) s) u) st ks))
    (w2n dw) (ArrayTV tv (Dynamic cap)) = SOME (ArrayV (DynArrayV (xs ++ ys)))
Proof
  strip_tac >>
  `!j. MEM j ks ==> j < LENGTH ys*type_slot_size tv` by
    (mp_tac (Q.INST [`tv` |-> `tv`, `ys` |-> `ys`, `ks` |-> `ks`]
       extend_bounded_support) >> asm_simp_tac bool_ss []) >>
  qabbrev_tac `q = 1+LENGTH xs*type_slot_size tv` >>
  `0 < q /\ w2n dw+q+LENGTH ys*type_slot_size tv <= dimword (:256)` by
    (fs[Abbr `q`, RIGHT_ADD_DISTRIB] >> decide_tac) >>
  `LENGTH xs+LENGTH ys < dimword (:256)` by decide_tac >>
  qpat_x_assum `decode_value _ _ _ = _` mp_tac >>
  simp_tac bool_ss [extend_decode_dynamic_indexed] >> strip_tac >>
  simp[extend_decode_dynamic_indexed, read_slot_def, extend_storage_lookup_update,
       w2n_n2w, LESS_MOD, EL_APPEND_EQN] >>
  rpt strip_tac >> Cases_on `i < LENGTH xs` >> simp[]
  >- (`w2n dw+1+i*type_slot_size tv+type_slot_size tv <= w2n dw+q` by
        (qpat_assum `i < LENGTH xs` (mp_tac o MATCH_MP array_element_slot_bound) >>
         disch_then (qspecl_then [`type_slot_size tv`, `w2n dw+1`] mp_tac) >>
         simp_tac bool_ss [Abbr `q`, ADD_ASSOC]) >>
      `w2n dw < w2n dw+1+i*type_slot_size tv` by decide_tac >>
      drule_all extend_slots_prefix_frame >>
      disch_then (qspecl_then [`st`, `\p. mload (w2n old+32+32*p) s`,
        `n2w (LENGTH xs+LENGTH ys)`] mp_tac) >>
      qpat_assum `!i. i < LENGTH xs ==> _` (qspec_then `i` mp_tac) >>
      asm_simp_tac bool_ss [AC ADD_ASSOC ADD_COMM]) >>
  qabbrev_tac `k = i - LENGTH xs` >>
  `k < LENGTH ys /\ i = LENGTH xs+k` by (fs[Abbr `k`] >> decide_tac) >>
  `w2n dw+1+i*type_slot_size tv = w2n dw+q+k*type_slot_size tv` by
    (simp[Abbr `q`, RIGHT_ADD_DISTRIB] >> decide_tac) >>
  `decode_value (update_storage dw (n2w (LENGTH xs+LENGTH ys))
     (FOLDL (\u j. update_storage (dw+n2w (q+j)) (mload (w2n old+32+32*j) s) u) st ks))
     (w2n dw+q+k*type_slot_size tv) tv = SOME (EL k ys)` suffices_by
    (pop_assum mp_tac >> simp_tac bool_ss [AC ADD_ASSOC ADD_COMM] >> metis_tac[]) >>
  `value_has_type tv (EL k ys)` by fs[EVERY_EL] >>
  `val_in_memory tv (EL k ys) (w2n old+32+32*(k*type_slot_size tv)) s.vs_memory` by
    (fs[val_in_memory_dynarray] >>
     drule_all elems_in_memory_EL >>
     simp_tac bool_ss [type_memory_size_slots, AC MULT_ASSOC MULT_COMM,
                       AC ADD_ASSOC ADD_COMM]) >>
  `value_no_inf tv (EL k ys)` by
    metis_tac[valueInfMemoryTheory.evaluated_typed_memory_no_inf] >>
  `?writes. encode_value tv (EL k ys) = SOME writes` by
    metis_tac[CONJUNCT1 value_has_type_equiv, optionTheory.IS_SOME_EXISTS] >>
  irule extend_slots_suffix_element >> asm_simp_tac bool_ss [] >> conj_tac
  >- (qexists_tac `LENGTH ys * type_slot_size tv` >> asm_simp_tac bool_ss [] >>
      qpat_assum `k < LENGTH ys` (mp_tac o MATCH_MP array_element_slot_bound) >>
      disch_then (qspecl_then [`type_slot_size tv`, `0`] mp_tac) >>
      simp_tac bool_ss [ADD_CLAUSES]) >>
  qexists_tac `writes` >> asm_simp_tac bool_ss [] >> rpt strip_tac >>
  qpat_assum `!p. MEM p ks <=> _`
    (qspec_then `k*type_slot_size tv+j` (fn th => PURE_REWRITE_TAC [th])) >>
  qexistsl_tac [`k`, `writes`, `j`] >> asm_rewrite_tac[]
QED
