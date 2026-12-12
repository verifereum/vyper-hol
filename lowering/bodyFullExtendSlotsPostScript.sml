Theory bodyFullExtendSlotsPost
Ancestors
  accountsRelProps bodyFullAppendLocalFrames bodyFullAppendNestedFrames
  bodyFullExtendSlotsDecode bodyFullStoreSlotsStatic placeStoreStorage loweringStateRelDefs bodyPtrDefs ptrDiscipline keyUpdateFold pred_set valueEncodingProps exprSimAggregateEncoding
  vyperEncodeDecode vyperLookupStorage vyperStorageAccessFrame vyperStoragePlaceRegion
  fragExecMem vyperValue vyperStorage vfmState words arithmetic list

Triviality extend_apply_writes_lookup_cong:
  !ws addr left right key.
    lookup_storage key left = lookup_storage key right ==>
    lookup_storage key (apply_writes addr ws left) =
    lookup_storage key (apply_writes addr ws right)
Proof
  Induct >> simp[apply_writes_def] >>
  rpt gen_tac >> PairCases_on `h` >> disch_tac >>
  simp_tac bool_ss [apply_writes_def,LET_THM] >> first_assum irule >>
  fs[lookup_storage_def,update_storage_def,combinTheory.APPLY_UPDATE_THM]
QED

Triviality extend_apply_writes_outside:
  (!i. MEM i (MAP FST ws) ==> i < stride) /\
  a + stride <= dimword (:256) /\
  (w2n key < a \/ a + stride <= w2n key) ==>
  lookup_storage key (apply_writes (n2w a) ws st) = lookup_storage key st
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule apply_writes_word_frame >> qx_gen_tac `i` >> rpt strip_tac >>
  `i < stride` by simp[] >>
  qpat_x_assum `key = _` (mp_tac o Q.AP_TERM `w2n`) >>
  PURE_REWRITE_TAC[word_add_n2w,w2n_n2w] >>
  `a+i < dimword (:256)` by decide_tac >> simp[LESS_MOD] >> decide_tac
QED

Triviality extend_payload_outside:
  !payload a st.
    EVERY (\ws. !j. MEM j (MAP FST ws) ==> j < stride) payload /\
    a + LENGTH payload * stride <= dimword (:256) ==>
    !key. w2n key < a \/ a + LENGTH payload * stride <= w2n key ==>
      lookup_storage key
        (FST (FOLDL (\(q,k) ws. (apply_writes k ws q,k+n2w stride))
           (st,n2w a) payload)) = lookup_storage key st
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  qx_gen_tac `key` >> disch_tac >>
  fs[arithmeticTheory.MULT_CLAUSES] >>
  `a + stride <= dimword (:256) /\
   (a+stride) + LENGTH payload * stride <= dimword (:256)` by
    (simp[] >> decide_tac) >>
  `w2n key < a+stride \/ (a+stride) + LENGTH payload * stride <= w2n key` by
    (simp[] >> decide_tac) >>
  `w2n key < a \/ a + stride <= w2n key` by decide_tac >>
  simp[FOLDL,word_add_n2w] >>
  irule extend_apply_writes_outside >> qexists_tac `stride` >> asm_rewrite_tac[]
QED

Triviality extend_payload_element:
  !payload a st.
    EVERY (\ws. !j. MEM j (MAP FST ws) ==> j < stride) payload /\
    a + LENGTH payload * stride <= dimword (:256) ==>
    !i key. i < LENGTH payload /\
      a+i*stride <= w2n key /\ w2n key < a+i*stride+stride ==>
      lookup_storage key
        (FST (FOLDL (\(q,k) ws. (apply_writes k ws q,k+n2w stride))
          (st,n2w a) payload)) =
      lookup_storage key (apply_writes (n2w (a+i*stride)) (EL i payload) st)
Proof
  Induct >> simp[] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  fs[arithmeticTheory.MULT_CLAUSES] >>
  `a + stride <= dimword (:256) /\
   (a+stride) + LENGTH payload * stride <= dimword (:256)` by
    (simp[] >> decide_tac) >>
  qx_genl_tac [`i`,`key`] >> Cases_on `i`
  >- (simp[extend_payload_outside,FOLDL,word_add_n2w] >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      irule extend_payload_outside >> simp[]) >>
  simp_tac bool_ss [EL,TL,FOLDL,pairTheory.UNCURRY,word_add_n2w,
    arithmeticTheory.MULT_CLAUSES,arithmeticTheory.ADD_ASSOC] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `n < LENGTH (payload:(num # bytes32) list list)` by decide_tac >>
  `a+stride+n*stride <= w2n key /\ w2n key < a+stride+n*stride+stride` by decide_tac >>
  `lookup_storage key
     (FST (FOLDL (\(q,k) ws. (apply_writes k ws q,k+n2w stride))
       (apply_writes (n2w a) h st,n2w (a+stride)) payload)) =
   lookup_storage key
      (apply_writes (n2w (a+stride+n*stride)) (EL n payload)
        (apply_writes (n2w a) h st))` by
    (qpat_assum `!a st. _ ==> !i key. _ ==> _`
       (qspecl_then [`a+stride`,`apply_writes (n2w a) h st`] mp_tac) >>
     simp[] >> disch_then (qspecl_then [`n`,`key`] mp_tac) >> simp[]) >>
  asm_simp_tac bool_ss [AC ADD_ASSOC ADD_COMM] >>
  irule extend_apply_writes_lookup_cong >>
  irule extend_apply_writes_outside >> qexists_tac `stride` >>
  simp[] >> decide_tac
QED

Triviality extend_machine_outside:
  (!j. MEM j ks ==> j < n) /\ w2n dw+slot_offset+n <= dimword (:256) /\
  (w2n key < w2n dw+slot_offset \/ w2n dw+slot_offset+n <= w2n key) ==>
  lookup_storage key
    (FOLDL (\u j. update_storage (dw+n2w (slot_offset+j)) (rd j) u) st ks) =
  lookup_storage key st
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rewrite_tac[GSYM extend_apply_writes_payload] >>
  irule apply_writes_word_frame >>
  simp[MAP_MAP_o,combinTheory.o_DEF,MEM_MAP,PULL_EXISTS] >>
  qx_gen_tac `j` >> rpt strip_tac >>
  `j < n` by simp[] >>
  qpat_x_assum `key = _` (mp_tac o Q.AP_TERM `w2n`) >>
  PURE_REWRITE_TAC[word_add_def,w2n_n2w] >>
  `w2n dw+(slot_offset+j) < dimword (:256)` by decide_tac >>
  simp[LESS_MOD,AC ADD_ASSOC ADD_COMM] >> decide_tac
QED

Triviality extend_payload_bound:
  LIST_REL (\y ws. encode_value tv y = SOME ws) ys payload /\
  EVERY (value_has_type tv) ys ==>
  LENGTH payload = LENGTH ys /\
  EVERY (\ws. !j. MEM j (MAP FST ws) ==> j < type_slot_size tv) payload
Proof
  qid_spec_tac `payload` >> Induct_on `ys` >> gen_tac >> Cases_on `payload` >> simp[] >>
  metis_tac[cj 1 encode_writes_bounded]
QED

Triviality extend_payload_index:
  LIST_REL (\y ws. encode_value tv y = SOME ws) ys payload /\
  i < LENGTH ys ==> encode_value tv (EL i ys) = SOME (EL i payload)
Proof
  simp[LIST_REL_EL_EQN]
QED

Triviality extend_payload_source_element:
  LIST_REL (\y ws. encode_value tv y = SOME ws) ys payload /\
  EVERY (value_has_type tv) ys /\
  w2n (slot:bytes32) < a /\ a + LENGTH ys * type_slot_size tv <= dimword (:256) /\
  i < LENGTH ys /\ start = a+i*type_slot_size tv /\
  one_bank = apply_writes (n2w start) (EL i payload) st /\
  st' = update_storage slot len
    (FST (FOLDL (\(q,k) ws. (apply_writes k ws q,k+n2w (type_slot_size tv)))
      (st,n2w a) payload)) ==>
    (!k. start <= k /\ k < start+type_slot_size tv ==>
      lookup_storage (n2w k) st' = lookup_storage (n2w k) one_bank) /\
    (!k b. dead_bytes st' start tv k b <=> dead_bytes one_bank start tv k b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then (map_every assume_tac o CONJUNCTS) extend_payload_bound >>
  `start + type_slot_size tv <= a + LENGTH ys * type_slot_size tv` by
    (qpat_assum `start = _` (PURE_ONCE_REWRITE_TAC o single) >>
     irule array_element_slot_bound >> simp[]) >>
  `!k. start <= k /\ k < start+type_slot_size tv ==>
      lookup_storage (n2w k) st' =
      lookup_storage (n2w k) (apply_writes (n2w start) (EL i payload) st)` by
    (qx_gen_tac `k` >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `w2n slot < k /\ k < dimword (:256)` by decide_tac >>
     `n2w k:bytes32 <> slot` by
       (once_rewrite_tac[GSYM w2n_11] >> simp[Excl "w2n_11",LESS_MOD]) >>
     qpat_assum `st' = update_storage _ _ _` (PURE_ONCE_REWRITE_TAC o single) >>
     asm_simp_tac bool_ss [extend_storage_lookup_update] >>
     qspecl_then [`payload`,`a`,`st`] mp_tac
       (Q.INST [`stride` |-> `type_slot_size tv`] extend_payload_element) >>
     simp[] >> disch_then (qspecl_then [`i`,`n2w k:bytes32`] mp_tac) >>
     simp[LESS_MOD]) >>
  qpat_assum `one_bank = _` (PURE_ONCE_REWRITE_TAC o single) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> irule (cj 1 dead_bytes_frame) >> first_assum ACCEPT_TAC
QED

Triviality extend_slots_offset_element:
  0 < stride /\ p < n*stride ==>
  ?i j. i < n /\ j < stride /\ p = i*stride+j
Proof
  strip_tac >>
  drule DIVISION >> disch_then (qspec_then `p` strip_assume_tac) >>
  qexistsl_tac [`p DIV stride`,`p MOD stride`] >>
  asm_simp_tac bool_ss [] >>
  CCONTR_TAC >>
  `n*stride <= (p DIV stride)*stride` by simp[LE_MULT_RCANCEL] >>
  decide_tac
QED

Triviality extend_slots_offset_unique:
  j < stride /\ j' < stride /\ i*stride+j = i'*stride+j' ==>
  i = i' /\ j = j'
Proof
  strip_tac >>
  Cases_on `i < i'`
  >- (drule_then (qspec_then `stride` assume_tac) array_index_element_end_bound >>
      decide_tac) >>
  Cases_on `i' < i`
  >- (drule_then (qspec_then `stride` assume_tac) array_index_element_end_bound >>
      decide_tac) >>
  `i = i'` by decide_tac >>
  fs[]
QED

Triviality extend_source_lookup_outside:
  LIST_REL (\y ws. encode_value tv y = SOME ws) ys payload /\
  EVERY (value_has_type tv) ys /\
  a + LENGTH ys * type_slot_size tv <= dimword (:256) /\ key <> slot /\
  (w2n key < a \/ a + LENGTH ys * type_slot_size tv <= w2n key) ==>
  lookup_storage key
    (update_storage slot len
      (FST (FOLDL (\(q,k) ws. (apply_writes k ws q,k+n2w (type_slot_size tv)))
         (st,n2w a) payload))) = lookup_storage key st
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac extend_payload_bound >>
  asm_simp_tac bool_ss [extend_storage_lookup_update] >>
  qspecl_then [`payload`,`a`,`st`] mp_tac
    (Q.INST [`stride` |-> `type_slot_size tv`] extend_payload_outside) >>
  simp[] >> disch_then irule >> first_assum ACCEPT_TAC
QED

Triviality extend_old_dead_inside:
  a = array_base + 1 + len*type_slot_size tv /\
  hi = array_base + 1 + (len+n)*type_slot_size tv /\
  array_base + type_slot_size (ArrayTV tv (Dynamic cap)) <= dimword (:256) /\
  (!q. w2n q <> array_base /\ (w2n q < a \/ hi <= w2n q) ==>
       lookup_storage q st' = lookup_storage q st) /\
  (k < a \/ hi <= k) ==>
  dead_bytes st array_base (ArrayTV tv (Dynamic cap)) k b ==>
  dead_bytes st' array_base (ArrayTV tv (Dynamic cap)) k b
Proof
  simp_tac bool_ss [Once dead_bytes_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >> strip_tac >>
  rename1 `dead_bytes st (array_base+1+i*type_slot_size tv) tv k b` >>
  drule_then strip_assume_tac (cj 1 dead_bytes_range) >>
  `i < len \/ len+n <= i` by
    (CCONTR_TAC >>
     `len*type_slot_size tv <= i*type_slot_size tv` by simp[LE_MULT_RCANCEL] >>
     `i*type_slot_size tv+type_slot_size tv <= (len+n)*type_slot_size tv` by
       (irule array_index_element_end_bound >> decide_tac) >>
     decide_tac) >>
  `array_base+1+i*type_slot_size tv+type_slot_size tv <= dimword (:256)` by
    (`i*type_slot_size tv+type_slot_size tv <= cap*type_slot_size tv` by
       (irule array_index_element_end_bound >> first_assum ACCEPT_TAC) >>
     fs[type_slot_size_def] >> decide_tac) >>
  `dead_bytes st' (array_base+1+i*type_slot_size tv) tv k b =
   dead_bytes st (array_base+1+i*type_slot_size tv) tv k b` by
    (irule (cj 1 dead_bytes_frame) >> qx_gen_tac `q` >> strip_tac >>
     qpat_assum `!q. w2n q <> array_base /\ _ ==> _` irule >>
     `q < dimword (:256)` by decide_tac >>
     `w2n (n2w q:bytes32) = q` by simp[LESS_MOD] >>
     pop_assum (PURE_ONCE_REWRITE_TAC o single) >>
     conj_tac >- decide_tac >>
     Cases_on `i < len`
     >- (disj1_tac >>
         `i*type_slot_size tv+type_slot_size tv <= len*type_slot_size tv` by
           (irule array_index_element_end_bound >> first_assum ACCEPT_TAC) >>
         qpat_assum `a = _` mp_tac >>
         qpat_assum `q < array_base+1+i*type_slot_size tv+type_slot_size tv` mp_tac >>
         qpat_assum `i*type_slot_size tv+type_slot_size tv <= len*type_slot_size tv` mp_tac >>
         POP_ASSUM_LIST kall_tac >> decide_tac) >>
     disj2_tac >>
     `(len+n)*type_slot_size tv <= i*type_slot_size tv` by
       simp[LE_MULT_RCANCEL] >>
     qpat_assum `hi = _` mp_tac >>
     qpat_assum `array_base+1+i*type_slot_size tv <= q` mp_tac >>
     qpat_assum `(len+n)*type_slot_size tv <= i*type_slot_size tv` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  PURE_ONCE_REWRITE_TAC[dead_bytes_def] >> qexists_tac `i` >> asm_rewrite_tac[]
QED
Triviality extend_slots_support:
  EVERY (value_has_type tv) ys /\
  (!p. MEM p ks <=> ?i ws j. i < LENGTH ys /\
    encode_value tv (EL i ys) = SOME ws /\ MEM j (MAP FST ws) /\
    p = i*type_slot_size tv+j) ==>
  (!p. MEM p ks ==> p < LENGTH ys*type_slot_size tv) /\
  (!i ws j. i < LENGTH ys /\ j < type_slot_size tv /\
    encode_value tv (EL i ys) = SOME ws ==>
    (MEM (i*type_slot_size tv+j) ks <=> MEM j (MAP FST ws)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!i ws j. i < LENGTH ys /\ encode_value tv (EL i ys) = SOME ws /\
      MEM j (MAP FST ws) ==> j < type_slot_size tv` by
    (rpt strip_tac >>
     irule (cj 1 encode_writes_bounded) >>
     qexistsl_tac [`EL i ys`,`ws`] >> fs[EVERY_EL]) >>
  conj_tac
  >- (qx_gen_tac `p` >>
      qpat_assum `!p. MEM p ks <=> _` (qspec_then `p` (PURE_ONCE_REWRITE_TAC o single)) >>
      disch_then (qx_choosel_then [`i`,`ws`,`j`] (map_every assume_tac o CONJUNCTS)) >>
      `j < type_slot_size tv` by metis_tac[] >>
      `i*type_slot_size tv+type_slot_size tv <= LENGTH ys*type_slot_size tv` by
        (irule array_index_element_end_bound >> first_assum ACCEPT_TAC) >>
      decide_tac) >>
  qx_genl_tac [`i`,`ws`,`j`] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!p. MEM p ks <=> _` (PURE_ONCE_REWRITE_TAC o single) >>
  eq_tac
  >- (disch_then (qx_choosel_then [`i'`,`ws'`,`j'`] (map_every assume_tac o CONJUNCTS)) >>
      `j' < type_slot_size tv` by metis_tac[] >>
      drule_all_then strip_assume_tac extend_slots_offset_unique >> gvs[]) >>
  strip_tac >> qexistsl_tac [`i`,`ws`,`j`] >> asm_rewrite_tac[]
QED

Triviality extend_slots_dead_outside:
  MEM (tr,rootk,root) (FST H) /\ regions_consistent (FST H) /\
  storage_locks_separated (FST H) (SND H) /\
  storage_subregion root path delta (ArrayTV tv (Dynamic cap)) /\
  w2n slot = w2n rootk + delta /\
  w2n slot + type_slot_size (ArrayTV tv (Dynamic cap)) <= dimword (:256) /\
  len+n_new <= cap /\
  a = w2n slot+1+len*type_slot_size tv /\
  hi = w2n slot+1+(len+n_new)*type_slot_size tv /\
  (!q. q <> slot /\ (w2n q < a \/ hi <= w2n q) ==>
       lookup_storage q st' = lookup_storage q st) /\
  (pos < a \/ hi <= pos) /\ storage_dead H tr st pos b ==>
  storage_dead H tr st' pos b
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `w2n slot <= pos /\ pos < w2n slot+type_slot_size (ArrayTV tv (Dynamic cap))`
  >- (pop_assum (map_every assume_tac o CONJUNCTS) >>
      `!raw. storage_dead H tr raw pos b <=>
         dead_bytes raw (w2n slot) (ArrayTV tv (Dynamic cap)) pos b` by
        (qx_gen_tac `raw` >>
         mp_tac (Q.INST [`start` |-> `w2n (slot:bytes32)`, `tv` |-> `ArrayTV tv (Dynamic cap)`,
            `j` |-> `pos`, `st` |-> `raw`]
            bodyFullStoreSlotsStaticTheory.store_slots_subregion_dead_iff) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms]) >>
      pop_assum (fn iff => RULE_ASSUM_TAC (PURE_REWRITE_RULE [iff]) >> PURE_REWRITE_TAC[iff]) >>
      irule extend_old_dead_inside >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`a`,`hi`,`len`,`n_new`,`st`] >>
      asm_rewrite_tac[] >>
      qx_gen_tac `q` >> disch_then (map_every assume_tac o CONJUNCTS) >>
      qpat_assum `!q. q <> slot /\ _ ==> _` irule >>
      conj_tac >- (strip_tac >> gvs[]) >> asm_rewrite_tac[]) >>
  `!q. ~(w2n slot <= w2n q /\
    w2n q < w2n slot + type_slot_size (ArrayTV tv (Dynamic cap))) ==>
    lookup_storage q st' = lookup_storage q st` by
    (qx_gen_tac `q` >> disch_tac >>
     `(len+n_new)*type_slot_size tv <= cap*type_slot_size tv` by simp[LE_MULT_RCANCEL] >>
     qpat_assum `!q. q <> slot /\ _ ==> _` irule >>
     conj_tac
     >- (strip_tac >> pop_assum SUBST_ALL_TAC >> fs[type_slot_size_def]) >>
     qpat_assum `~(w2n slot <= w2n q /\ _)` mp_tac >>
     qpat_assum `a = _` mp_tac >>
     qpat_assum `hi = _` mp_tac >>
     qpat_assum `(len+n_new)*type_slot_size tv <= cap*type_slot_size tv` mp_tac >>
     POP_ASSUM_LIST kall_tac >> PURE_REWRITE_TAC[type_slot_size_def] >> decide_tac) >>
  qspecl_then [`H`,`tr`,`rootk`,`root`,`path`,`delta`,`ArrayTV tv (Dynamic cap)`,
    `st`,`st'`,`pos`,`b`] mp_tac place_store_storage_dead_subregion_frame >>
  qpat_assum `w2n slot = _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[type_slot_size_def]) >>
  simp[NoAsms]
QED

Triviality extend_slots_element_live:
  MEM (tr,rootk,root) (FST H) /\ regions_consistent (FST H) /\
  storage_locks_separated (FST H) (SND H) /\
  storage_subregion root path delta (ArrayTV tv (Dynamic cap)) /\
  w2n (slot:bytes32) = w2n rootk + delta /\
  w2n rootk + type_slot_size root <= dimword (:256) /\
  0 < type_slot_size tv /\ len+LENGTH ys <= cap /\
  LIST_REL (\y ws. encode_value tv y = SOME ws) ys payload /\
  EVERY (value_has_type tv) ys /\ well_formed_type_value tv /\
  a = w2n slot+1+len*type_slot_size tv /\
  a+LENGTH ys*type_slot_size tv <= dimword (:256) /\
  st' = update_storage slot h
    (FST (FOLDL (\(q,k) ws. (apply_writes k ws q,k+n2w (type_slot_size tv)))
         (st,n2w a) payload)) /\
  i < LENGTH ys /\ j < type_slot_size tv /\
  start = a+i*type_slot_size tv /\
  encode_value tv (EL i ys) = SOME writes /\
  (!m. mem_agree_outside M s.vs_memory m ==>
    val_in_memory tv (EL i ys) off m) /\
  b < 32 /\ ~storage_dead H tr st' (start+j) b ==>
  if MEM j (MAP FST writes) then
    EL b (word_to_bytes (lookup_storage (n2w (start+j)) st') T) =
      EL b (word_to_bytes (mload (off+32*j) s) T) /\
    off+32*j+b NOTIN M
  else
    lookup_storage (n2w (start+j)) st' = lookup_storage (n2w (start+j)) st /\
    ~storage_dead H tr st (start+j) b
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `len+i < cap` by decide_tac >>
  `start = w2n slot+(1+(len+i)*type_slot_size tv)` by
    (qpat_assum `start = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `a = _` (PURE_ONCE_REWRITE_TAC o single) >>
     PURE_REWRITE_TAC[LEFT_ADD_DISTRIB] >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `w2n ((n2w start):bytes32) = start /\ start < dimword (:256)` by
    (`i*type_slot_size tv+type_slot_size tv <= LENGTH ys*type_slot_size tv` by
       (irule array_index_element_end_bound >> first_assum ACCEPT_TAC) >>
     `start < dimword (:256)` by decide_tac >> simp[LESS_MOD]) >>
  `(n2w start:bytes32) = slot+n2w (1+(len+i)*type_slot_size tv)` by
    (qpat_assum `start = w2n slot+_` (PURE_ONCE_REWRITE_TAC o single) >>
     simp_tac bool_ss [GSYM word_add_n2w,n2w_w2n]) >>
  mp_tac (Q.INST [`len` |-> `len+i`, `k` |-> `(n2w start):bytes32`]
    append_observed_child) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `w2n (n2w start:bytes32) = start` (PURE_REWRITE_TAC o single) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!raw. storage_dead H tr raw (start+j) b <=> dead_bytes raw start tv (start+j) b` by
    (qx_gen_tac `raw` >>
     mp_tac (Q.INST [`path` |-> `path ++ [ValueSubscript (IntV (&(len+i)))]`,
       `delta` |-> `delta+(1+(len+i)*type_slot_size tv)`,
       `j` |-> `start+j`, `st` |-> `raw`]
       bodyFullStoreSlotsStaticTheory.store_slots_subregion_dead_iff) >>
     impl_tac >- (rpt conj_tac >~ [`start <= start+j`] >- simp[NoAsms]
       >~ [`start+j < start+type_slot_size tv`] >- (qpat_assum `j < type_slot_size tv` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
       first_assum ACCEPT_TAC) >> simp[NoAsms]) >>
  `EL i payload = writes /\ value_has_type tv (EL i ys)` by
    (drule_all_then assume_tac extend_payload_index >> fs[EVERY_EL]) >>
  qabbrev_tac `one_bank = apply_writes (n2w start) writes st` >>
  mp_tac (Q.INST [`one_bank` |-> `one_bank`, `len` |-> `h:bytes32`]
    extend_payload_source_element) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- decide_tac >> simp[Abbr `one_bank`]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `lookup_storage (n2w (start+j)) st' = lookup_storage (n2w (start+j)) one_bank` by
    (qpat_assum `!k. start <= k /\ _ ==> _` irule >>
     qpat_assum `j < type_slot_size tv` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `~dead_bytes one_bank start tv (start+j) b` by
    (qpat_assum `!k b. dead_bytes st' start tv k b <=> _`
       (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `!raw. storage_dead H tr raw (start+j) b <=> _`
       (PURE_ONCE_REWRITE_TAC o single o GSYM) >> first_assum ACCEPT_TAC) >>
  `~dead_bytes (apply_writes (n2w start) writes st) start tv (start+j) b` by
    (qpat_assum `~dead_bytes one_bank _ _ _ _` mp_tac >> simp[Abbr `one_bank`]) >>
  Cases_on `MEM j (MAP FST writes)` >>
  pop_assum (fn th => assume_tac th >> simp_tac bool_ss [th])
  >- (`val_in_memory tv (EL i ys) off s.vs_memory` by
        (first_assum irule >> simp[mem_agree_outside_def]) >>
      qpat_assum `lookup_storage (n2w (start+j)) st' = _` (PURE_ONCE_REWRITE_TAC o single) >>
      conj_tac
      >- (simp_tac bool_ss [Abbr `one_bank`] >>
          mp_tac (Q.INST [`v` |-> `EL i (ys:value list)`, `i` |-> `j`]
            place_store_memory_live_at) >>
          impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms]) >>
      qspecl_then [`tv`,`EL i ys`,`off`,`s.vs_memory`,`M`,
        `n2w start:bytes32`,`writes`,`st`,`j`,`b`] mp_tac append_encoded_live_byte_clean >>
      qpat_assum `w2n (n2w start:bytes32) = start` (PURE_REWRITE_TAC o single) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms]) >>
  conj_tac
  >- (qpat_assum `lookup_storage (n2w (start+j)) st' = _` (PURE_ONCE_REWRITE_TAC o single) >>
      simp_tac bool_ss [Abbr `one_bank`] >>
      irule apply_writes_lookup_miss_num >> qx_gen_tac `j'` >> strip_tac >>
      `j' < type_slot_size tv` by
        (irule (cj 1 encode_writes_bounded) >>
         qexistsl_tac [`EL i ys`,`writes`] >> asm_rewrite_tac[]) >>
      `start+j < dimword (:256) /\ start+j' < dimword (:256)` by decide_tac >>
      simp[n2w_11,LESS_MOD] >> strip_tac >> `j = j'` by decide_tac >> fs[]) >>
  qpat_assum `!raw. storage_dead _ _ _ _ _ <=> _` (PURE_REWRITE_TAC o single) >>
  qspecl_then [`tv`,`EL i ys`,`writes`,`st`,`start`,`j`,`b`]
    mp_tac placeStoreSlotsTheory.place_store_unwritten_live_preserved >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms]
QED

Theorem extend_slots_live_copy:
  MEM (tr,rootk,root) (FST H) /\ regions_consistent (FST H) /\
  storage_locks_separated (FST H) (SND H) /\
  storage_subregion root path delta (ArrayTV tv (Dynamic cap)) /\
  w2n (slot:bytes32) = w2n rootk + delta /\
  w2n rootk + type_slot_size root <= dimword (:256) /\
  w2n slot + type_slot_size (ArrayTV tv (Dynamic cap)) <= dimword (:256) /\
  0 < type_slot_size tv /\ len+LENGTH ys <= cap /\
  LIST_REL (\y ws. encode_value tv y = SOME ws) ys payload /\
  EVERY (value_has_type tv) ys /\ well_formed_type_value tv /\
  (!m. mem_agree_outside M s.vs_memory m ==>
    elems_in_memory ys src tv m) /\
  offset = 1+len*type_slot_size tv /\ a = w2n slot+offset /\
  st' = update_storage slot h
    (FST (FOLDL (\(q,k) ws. (apply_writes k ws q,k+n2w (type_slot_size tv)))
         (st,n2w a) payload)) /\
  low' = update_storage slot h
    (FOLDL (\u p. update_storage (slot+n2w (offset+p)) (mload (src+32*p) s) u) low ks) /\
  (!p. MEM p ks <=> ?i ws j. i < LENGTH ys /\
    encode_value tv (EL i ys) = SOME ws /\ MEM j (MAP FST ws) /\
    p = i*type_slot_size tv+j) /\
  storage_agree (storage_dead H tr st) st low /\
  X SUBSET {(q,b) | storage_dead H tr st (w2n q) b} ==>
  storage_agree (storage_dead H tr st') st' low' /\
  key_update
    (FOLDL (\Y p. key_update Y (slot+n2w (offset+p)) (mem_word_taint M (src+32*p))) X ks)
    slot {} SUBSET {(q,b) | storage_dead H tr st' (w2n q) b}
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then (map_every assume_tac o CONJUNCTS) extend_slots_support >>
  qabbrev_tac `n = LENGTH ys*type_slot_size tv` >>
  `a+n = w2n slot+1+(len+LENGTH ys)*type_slot_size tv` by
    (map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
       [`a = _`,`offset = _`] >> simp_tac bool_ss [Abbr `n`,RIGHT_ADD_DISTRIB,ADD_ASSOC]) >>
  `a+n <= dimword (:256)` by
    (`(len+LENGTH ys)*type_slot_size tv <= cap*type_slot_size tv` by simp[LE_MULT_RCANCEL] >>
     qpat_assum `a+n = _` mp_tac >>
     qpat_assum `w2n slot + type_slot_size (ArrayTV tv (Dynamic cap)) <= dimword (:256)` mp_tac >>
     qpat_assum `(len+LENGTH ys)*type_slot_size tv <= cap*type_slot_size tv` mp_tac >>
     POP_ASSUM_LIST kall_tac >> PURE_REWRITE_TAC[type_slot_size_def] >> decide_tac) >>
  `w2n slot < a /\ 0 < offset /\ w2n slot+offset+n <= dimword (:256)` by decide_tac >>
  `!p. MEM p ks ==> p < n` by simp[Abbr `n`] >>
  `!p. p < n ==> w2n (slot+n2w (offset+p)) = a+p` by
    (qx_gen_tac `p` >> disch_tac >>
     `w2n slot+(offset+p) < dimword (:256)` by decide_tac >>
     `offset+p < dimword (:256)` by decide_tac >>
     simp_tac bool_ss [word_add_def,w2n_n2w] >>
     qpat_assum `w2n slot+(offset+p) < dimword (:256)` (fn outer =>
       qpat_assum `offset+p < dimword (:256)` (fn inner =>
         simp_tac bool_ss [LESS_MOD,outer,inner])) >>
     qpat_assum `a = _` (PURE_ONCE_REWRITE_TAC o single) >> simp_tac bool_ss [ADD_ASSOC]) >>
  `!q. q <> slot /\ (w2n q < a \/ a+n <= w2n q) ==>
    lookup_storage q st' = lookup_storage q st /\ lookup_storage q low' = lookup_storage q low` by
    (qx_gen_tac `q` >> disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
     >- (qpat_assum `st' = update_storage _ _ _` (PURE_ONCE_REWRITE_TAC o single) >>
         qunabbrev_tac `n` >> mp_tac (Q.INST [`key` |-> `q:bytes32`,
           `len` |-> `h:bytes32`] extend_source_lookup_outside) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms])
     >> qpat_assum `low' = update_storage _ _ _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `q <> slot` (fn neq => simp_tac bool_ss [extend_storage_lookup_update,neq]) >>
     mp_tac (Q.INST [`rd` |-> `\p. mload (src+32*p) s`, `slot_offset` |-> `offset`,
       `dw` |-> `slot:bytes32`, `st` |-> `low`, `key` |-> `q:bytes32`] extend_machine_outside
       |> BETA_RULE) >>
     qpat_assum `a = _` (PURE_REWRITE_TAC o single o SYM) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms]) >>
  `!k b. b < 32 /\ ~storage_dead H tr st' (w2n k) b ==>
    EL b (word_to_bytes (lookup_storage k st') T) =
      EL b (word_to_bytes (lookup_storage k low') T) /\
    (k <> slot ==>
      (~storage_dead H tr st (w2n k) b \/
       ?p. MEM p ks /\ k = slot+n2w (offset+p)) /\
      !p. MEM p ks /\ k = slot+n2w (offset+p) ==> src+32*p+b NOTIN M)` by
    (qx_genl_tac [`k`,`b`] >> disch_then (map_every assume_tac o CONJUNCTS) >>
     Cases_on `k = slot`
     >- (map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
          [`k = slot`,`st' = update_storage _ _ _`,`low' = update_storage _ _ _`] >>
         simp[extend_storage_lookup_update]) >>
     Cases_on `a <= w2n k /\ w2n k < a+n`
     >- (pop_assum (map_every assume_tac o CONJUNCTS) >>
         suspend "inside") >>
     suspend "outside") >>
  conj_tac
  >- (rewrite_tac[storage_agree_def] >>
      qx_genl_tac [`k`,`b`] >> disch_then (fn live =>
        qpat_assum `!k b. b < 32 /\ _ ==> _`
          (qspecl_then [`k`,`b`] (ACCEPT_TAC o cj 1 o C MATCH_MP live)))) >>
  suspend "taint"
QED

Resume extend_slots_live_copy[inside]:
  qabbrev_tac `p = w2n k-a` >>
  `w2n k = a+p /\ p < n` by (simp_tac bool_ss [Abbr `p`] >> decide_tac) >>
  `p < LENGTH ys*type_slot_size tv` by (qunabbrev_tac `n` >> first_assum ACCEPT_TAC) >>
  drule_all_then (qx_choosel_then [`i`,`j`] (map_every assume_tac o CONJUNCTS))
    extend_slots_offset_element >>
  `?ws. encode_value tv (EL i ys) = SOME ws` by
    (qexists_tac `EL i payload` >> drule_all_then ACCEPT_TAC extend_payload_index) >>
  qabbrev_tac `start = a+i*type_slot_size tv` >>
  qabbrev_tac `src_elem = src+i*type_memory_size tv` >>
  `w2n k = start+j /\ src_elem+32*j = src+32*p` by
    (simp_tac bool_ss [Abbr `start`,Abbr `src_elem`,type_memory_size_slots] >>
     qpat_assum `p = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `w2n k = a+p` mp_tac >>
     qpat_assum `p = _` (PURE_ONCE_REWRITE_TAC o single) >>
     POP_ASSUM_LIST kall_tac >>
     simp_tac bool_ss [LEFT_ADD_DISTRIB,RIGHT_ADD_DISTRIB,AC ADD_ASSOC ADD_COMM,AC MULT_ASSOC MULT_COMM]) >>
  `k = n2w (w2n k)` by simp[] >>
  `!m. mem_agree_outside M s.vs_memory m ==> val_in_memory tv (EL i ys) src_elem m` by
    (qx_gen_tac `m` >> disch_then (fn agree =>
       qpat_assum `!m. mem_agree_outside M s.vs_memory m ==> _`
         (qspec_then `m` (assume_tac o C MATCH_MP agree))) >>
     simp_tac bool_ss [Abbr `src_elem`] >>
     irule elems_in_memory_EL >> asm_rewrite_tac[]) >>
  `MEM p ks <=> MEM j (MAP FST ws)` by
    (qpat_assum `p = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `!i ws j. i < LENGTH ys /\ _ ==> _`
       (qspecl_then [`i`,`ws`,`j`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms]) >>
  `lookup_storage k low' = if MEM p ks then mload (src+32*p) s else lookup_storage k low` by
    (qpat_assum `low' = update_storage _ _ _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `k = n2w (w2n k)` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `w2n k = a+p` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `a = _` (PURE_ONCE_REWRITE_TAC o single) >>
     mp_tac (Q.INST [`rd` |-> `\p. mload (src+32*p) s`, `q` |-> `offset`,
       `dw` |-> `slot:bytes32`, `st` |-> `low`, `len` |-> `h:bytes32`] extend_slots_fold_slot
       |> BETA_RULE) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms]) >>
  `k = slot+n2w (offset+p)` by
    (ONCE_REWRITE_TAC[GSYM w2n_11] >>
     qpat_assum `!p. p < n ==> w2n (slot+n2w (offset+p)) = _` (qspec_then `p` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `!z. MEM z ks /\ k = slot+n2w (offset+z) ==> z = p` by
    (qx_gen_tac `z` >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `z < n` by simp[] >>
     `w2n k = a+z` by
       (qpat_assum `k = slot+n2w (offset+z)` (PURE_ONCE_REWRITE_TAC o single) >>
        first_assum irule >> first_assum ACCEPT_TAC) >>
     decide_tac) >>
  `a = w2n slot+1+len*type_slot_size tv` by
    (map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
       [`a = _`,`offset = _`] >> simp_tac bool_ss [ADD_ASSOC]) >>
  `a+LENGTH ys*type_slot_size tv <= dimword (:256)` by
    (qunabbrev_tac `n` >> first_assum ACCEPT_TAC) >>
  `start = a+i*type_slot_size tv` by simp_tac bool_ss [Abbr `start`] >>
  `~storage_dead H tr st' (start+j) b` by
    (qpat_assum `w2n k = start+j` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`off` |-> `src_elem`, `writes` |-> `ws`] extend_slots_element_live) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `MEM p ks <=> MEM j (MAP FST ws)` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  qpat_assum `src_elem+32*j = src+32*p` (PURE_ONCE_REWRITE_TAC o single) >>
  `(n2w (start+j):bytes32) = k` by
    (qpat_assum `w2n k = start+j` (PURE_ONCE_REWRITE_TAC o single o SYM) >> simp[]) >>
  pop_assum (PURE_ONCE_REWRITE_TAC o single) >>
  qpat_assum `w2n k = start+j` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  qpat_assum `lookup_storage k low' = _` (PURE_ONCE_REWRITE_TAC o single) >>
  Cases_on `MEM p ks` >>
  pop_assum (fn th => assume_tac th >> simp_tac bool_ss [th]) >>
  disch_then (map_every assume_tac o CONJUNCTS)
  >- (disch_tac >> conj_tac
      >- (disj2_tac >> qexists_tac `p` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qx_gen_tac `z` >> disch_then (fn hit =>
        qpat_assum `!z. MEM z ks /\ _ ==> _`
          (qspec_then `z` (SUBST1_TAC o C MATCH_MP hit))) >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (qpat_assum `lookup_storage k st' = _` (PURE_ONCE_REWRITE_TAC o single) >>
      qpat_assum `storage_agree _ st low` (mp_tac o PURE_REWRITE_RULE [storage_agree_def]) >>
      disch_then (qspecl_then [`k`,`b`] irule) >> asm_rewrite_tac[]) >>
  disch_tac >>
  qx_gen_tac `z` >> disch_then (fn hit =>
    qpat_assum `!z. MEM z ks /\ _ ==> _` (qspec_then `z` (assume_tac o C MATCH_MP hit)) >>
    assume_tac (cj 1 hit)) >>
  qpat_assum `z = p` (fn eq =>
    qpat_assum `MEM z ks` (mp_tac o PURE_REWRITE_RULE [eq])) >>
  qpat_assum `~MEM p ks` (fn th => simp_tac bool_ss [th])
QED

Resume extend_slots_live_copy[outside]:
  `w2n k < a \/ a+n <= w2n k` suffices_by (disch_tac >> suspend "outside_frame") >>
  decide_tac
QED

Resume extend_slots_live_copy[outside_frame]:
  `~storage_dead H tr st (w2n k) b` by
    (`a = w2n slot+1+len*type_slot_size tv` by
       (map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
          [`a = _`,`offset = _`] >> simp_tac bool_ss [ADD_ASSOC]) >>
     `!q. q <> slot /\ (w2n q < a \/ a+n <= w2n q) ==>
       lookup_storage q st' = lookup_storage q st` by
       (qx_gen_tac `q` >> disch_then (fn outside =>
         qpat_assum `!q. q <> slot /\ _ ==> _ /\ _`
           (qspec_then `q` (ACCEPT_TAC o cj 1 o C MATCH_MP outside)))) >>
     strip_tac >>
     mp_tac (Q.INST [`hi` |-> `a+n`, `n_new` |-> `LENGTH (ys:value list)`,
       `pos` |-> `w2n (k:bytes32)`] extend_slots_dead_outside) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp_tac bool_ss [] >> first_assum ACCEPT_TAC) >>
  qpat_assum `!q. q <> slot /\ _ ==> _ /\ _` (qspec_then `k` mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac
  >- (qpat_assum `storage_agree _ st low` (mp_tac o PURE_REWRITE_RULE [storage_agree_def]) >>
      disch_then (qspecl_then [`k`,`b`] mp_tac) >> asm_simp_tac bool_ss []) >>
  strip_tac >> conj_tac >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `z` >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `z < n` by simp[] >>
  `w2n k = a+z` by
    (qpat_assum `k = slot+n2w (offset+z)` (PURE_ONCE_REWRITE_TAC o single) >>
     first_assum irule >> first_assum ACCEPT_TAC) >>
  decide_tac
QED

Resume extend_slots_live_copy[taint]:
  simp_tac (srw_ss()) [SUBSET_DEF,pairTheory.FORALL_PROD,Once key_update_def] >>
  qx_genl_tac [`k`,`b`] >> strip_tac >> CCONTR_TAC >>
  qspecl_then [`\p. slot+n2w (offset+p)`, `\p. mem_word_taint M (src+32*p)`]
    (drule_then strip_assume_tac o BETA_RULE) key_update_fold_cases
  >- suspend "retained_taint" >> suspend "copied_taint"
QED

Resume extend_slots_live_copy[retained_taint]:
  `storage_dead H tr st (w2n k) b` by
    (qpat_assum `X SUBSET _` (mp_tac o PURE_REWRITE_RULE [SUBSET_DEF]) >>
     disch_then (qspec_then `(k,b)` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> simp[NoAsms]) >>
  `b < 32` by
    (qpat_assum `storage_dead H tr st (w2n k) b` mp_tac >>
     simp_tac (srw_ss()) [storage_dead_def] >>
     strip_tac >> drule_then strip_assume_tac (cj 1 dead_bytes_range) >> first_assum ACCEPT_TAC) >>
  qpat_assum `!k b. b < 32 /\ _ ==> _` (qspecl_then [`k`,`b`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (mp_tac o cj 2) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (mp_tac o cj 1) >>
  disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- (qpat_assum `~storage_dead H tr st (w2n k) b` mp_tac >>
      qpat_assum `storage_dead H tr st (w2n k) b` (fn th => simp_tac bool_ss [th])) >>
  rename1 `MEM j ks` >>
  qpat_assum `!j. MEM j ks ==> k <> _` (qspec_then `j` mp_tac) >>
  qpat_assum `MEM j ks` (fn th => simp_tac bool_ss [th]) >>
  qpat_assum `k = slot+n2w (offset+j)` (fn th => simp_tac bool_ss [th])
QED

Resume extend_slots_live_copy[copied_taint]:
  rename1 `MEM j ks` >>
  qpat_assum `b IN mem_word_taint M _`
    (mp_tac o SIMP_RULE (srw_ss()) [mem_word_taint_def]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!k b. b < 32 /\ _ ==> _` (qspecl_then [`k`,`b`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (mp_tac o cj 2) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `j` mp_tac o cj 2) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `src + 32*j + b IN M` (fn th => simp_tac (srw_ss()) [th])
QED
Finalise extend_slots_live_copy
