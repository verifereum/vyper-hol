Theory storageDecodeAgree
Ancestors
  accountsRelProps arithmetic byte list rich_list loweringStateRelDefs
  storageDecodeMemory valueTypingMemoryProps vfmConstants vfmState vyperStorage vyperValue words

(* Natural offsets also cover empty children at the end of the slot space. *)
Definition live_slots_agree_def[local]:
  live_slots_agree st rt off n dead <=>
    !j b. off <= j /\ j < off + n /\ b < 32 /\ ~dead j b ==>
      EL b (word_to_bytes (read_slot st j) T) =
      EL b (word_to_bytes (read_slot rt j) T)
End

Theorem live_slots_agree_cong[local]:
  !st rt off n m left right.
    n = m /\ (!j b. left j b = right j b) ==>
    (live_slots_agree st rt off n left <=> live_slots_agree st rt off m right)
Proof
  rpt gen_tac >> strip_tac >>
  `left = right` by simp[FUN_EQ_THM] >> simp[]
QED

Theorem live_slots_agree_head[local]:
  !st rt off n dead.
    live_slots_agree st rt off n dead /\ 0 < n /\ (!b. ~dead off b) ==>
    read_slot st off = read_slot rt off
Proof
  rw[live_slots_agree_def] >> irule word_to_bytes_EL_eq >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

Theorem live_slots_agree_split[local]:
  !st rt off n m left right.
    live_slots_agree st rt off (n + m) (\j b. left j b \/ right j b) /\
    (!j b. left j b ==> j < off + n) /\
    (!j b. right j b ==> off + n <= j) ==>
    live_slots_agree st rt off n left /\
    live_slots_agree st rt (off + n) m right
Proof
  simp[live_slots_agree_def] >> rpt strip_tac >>
  qpat_x_assum `!j b. _ /\ _ /\ _ /\ _ ==> _` irule >>
  simp[] >> rpt strip_tac >> res_tac >> decide_tac
QED

Theorem live_slots_agree_fields[local]:
  (!st rt off tv tvs.
    live_slots_agree st rt off (type_slot_size_list (tv::tvs))
      (dead_bytes_list st off (tv::tvs)) ==>
    live_slots_agree st rt off (type_slot_size tv) (dead_bytes st off tv) /\
    live_slots_agree st rt (off + type_slot_size tv) (type_slot_size_list tvs)
      (dead_bytes_list st (off + type_slot_size tv) tvs)) /\
  (!st rt off name tv fs.
    live_slots_agree st rt off (type_slot_size_fields ((name,tv)::fs))
      (dead_bytes_fields st off ((name,tv)::fs)) ==>
    live_slots_agree st rt off (type_slot_size tv) (dead_bytes st off tv) /\
    live_slots_agree st rt (off + type_slot_size tv) (type_slot_size_fields fs)
      (dead_bytes_fields st (off + type_slot_size tv) fs))
Proof
  rewrite_tac[type_slot_size_def] >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> irule live_slots_agree_split >>
  rpt conj_tac >>
  fs[live_slots_agree_def, Once dead_bytes_def] >>
  rpt strip_tac >> imp_res_tac dead_bytes_range >> decide_tac
QED

Theorem live_slots_agree_array_element[local]:
  !st rt off start tv n i.
    live_slots_agree st rt off (start + n * type_slot_size tv)
      (\j b. ?k. k < n /\
        dead_bytes st (off + start + k * type_slot_size tv) tv j b) /\
    i < n ==>
    live_slots_agree st rt (off + start + i * type_slot_size tv)
      (type_slot_size tv) (dead_bytes st (off + start + i * type_slot_size tv) tv)
Proof
  rewrite_tac[live_slots_agree_def] >> rpt strip_tac >>
  `off + start + i * type_slot_size tv + type_slot_size tv <=
    off + start + n * type_slot_size tv` by
    (irule array_element_slot_bound >> simp[]) >>
  qpat_x_assum `!j b. _ /\ _ /\ _ /\ _ ==> _`
    (qspecl_then [`j`, `b`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac
      >- decide_tac
      >- decide_tac
      >- simp[] >>
      spose_not_then strip_assume_tac >>
      qpat_x_assum `~dead_bytes _ _ _ _ _` mp_tac >>
      simp_tac bool_ss [] >> irule dead_bytes_array_selected >>
      asm_rewrite_tac[] >> qexistsl_tac [`n`, `k`] >> simp[]) >>
  simp[]
QED

Theorem live_slots_agree_array_cons[local]:
  !st rt off tv n.
    (!i. i < SUC n ==>
      live_slots_agree st rt (off + i * type_slot_size tv)
        (type_slot_size tv) (dead_bytes st (off + i * type_slot_size tv) tv)) ==>
    live_slots_agree st rt off (type_slot_size tv) (dead_bytes st off tv) /\
    (!i. i < n ==>
      live_slots_agree st rt (off + type_slot_size tv + i * type_slot_size tv)
        (type_slot_size tv)
        (dead_bytes st (off + type_slot_size tv + i * type_slot_size tv) tv))
Proof
  rpt strip_tac
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  first_x_assum (qspec_then `SUC i` mp_tac) >>
  simp[MULT_CLAUSES, AC ADD_ASSOC ADD_COMM]
QED

Theorem live_slots_agree_bytes[local]:
  !st rt off max.
    live_slots_agree st rt off (1 + word_size max) (dyn_bytes_dead st off max) ==>
    decode_dyn_bytes st off max = decode_dyn_bytes rt off max
Proof
  rpt strip_tac >>
  `read_slot st off = read_slot rt off` by
    (irule live_slots_agree_head >> goal_assum (drule_at Any) >>
     simp[dyn_bytes_dead_def]) >>
  `IS_SOME (decode_dyn_bytes st off max) =
    IS_SOME (decode_dyn_bytes rt off max)` by
    simp[decode_dyn_bytes_def, GSYM read_slot_def] >>
  Cases_on `decode_dyn_bytes st off max` >>
  Cases_on `decode_dyn_bytes rt off max` >> fs[] >>
  imp_res_tac decode_dyn_bytes_observations >>
  irule LIST_EQ >> simp[] >> qx_gen_tac `k` >> strip_tac >>
  `k DIV 32 < word_size max` by
    (simp[DIV_LT_X] >> mp_tac (Q.SPEC `max` word_size_capacity) >> decide_tac) >>
  `k = 32 * (k DIV 32) + k MOD 32` by
    (qspec_then `32` mp_tac DIVISION >> simp[] >>
     disch_then (qspec_then `k` mp_tac) >> decide_tac) >>
  qpat_x_assum `live_slots_agree _ _ _ _ _` mp_tac >>
  simp[live_slots_agree_def] >>
  disch_then (qspecl_then [`off + 1 + k DIV 32`, `k MOD 32`] mp_tac) >>
  asm_simp_tac bool_ss [dyn_bytes_dead_def, GSYM read_slot_def,
    AC ADD_ASSOC ADD_COMM] >>
  impl_tac >-
    (`off + (1 + k DIV 32) - (off + 1) = k DIV 32` by decide_tac >>
     simp[] >> decide_tac) >>
  simp[]
QED

Theorem live_slots_agree_single[local]:
  !st rt off.
    live_slots_agree st rt off 1 (\j b. F) <=>
    read_slot st off = read_slot rt off
Proof
  rpt gen_tac >> eq_tac
  >- (strip_tac >> irule live_slots_agree_head >> goal_assum (drule_at Any) >>
      simp[]) >>
  simp[live_slots_agree_def] >> rpt strip_tac >>
  `j = off` by decide_tac >> simp[]
QED

Theorem decode_live_slots_agree[local]:
  (!st off tv rt.
    live_slots_agree st rt off (type_slot_size tv) (dead_bytes st off tv) ==>
    decode_value st off tv = decode_value rt off tv) /\
  (!st off tvs rt.
    live_slots_agree st rt off (type_slot_size_list tvs) (dead_bytes_list st off tvs) ==>
    decode_tuple st off tvs = decode_tuple rt off tvs) /\
  (!st off tv n rt.
    (!i. i < n ==> live_slots_agree st rt (off + i * type_slot_size tv)
      (type_slot_size tv) (dead_bytes st (off + i * type_slot_size tv) tv)) ==>
    decode_static_array st off tv n = decode_static_array rt off tv n) /\
  (!st off tv n rt.
    (!i. i < n ==> live_slots_agree st rt (off + i * type_slot_size tv)
      (type_slot_size tv) (dead_bytes st (off + i * type_slot_size tv) tv)) ==>
    decode_dyn_array st off tv n = decode_dyn_array rt off tv n) /\
  (!st off fs rt.
    live_slots_agree st rt off (type_slot_size_fields fs) (dead_bytes_fields st off fs) ==>
    decode_struct st off fs = decode_struct rt off fs)
Proof
  ho_match_mp_tac decode_value_ind >> rpt conj_tac >> rpt gen_tac >>
  once_rewrite_tac[decode_value_def] >>
  simp_tac bool_ss [Cong live_slots_agree_cong, type_slot_size_def,
    dead_bytes_def, ETA_THM, live_slots_agree_single] >>
  rpt strip_tac >> asm_rewrite_tac[]
  >- (drule live_slots_agree_bytes >> simp[])
  >- (drule live_slots_agree_bytes >> simp[])
  >- (first_x_assum (drule_then SUBST1_TAC) >> simp[])
  >- (rename1 `decode_static_array st off tv n = _` >>
      `decode_static_array st off tv n = decode_static_array rt off tv n`
        suffices_by simp[] >>
      first_x_assum irule >> rpt strip_tac >>
      irule (SIMP_RULE bool_ss [ADD_CLAUSES]
        (Q.SPECL [`st`, `rt`, `off`, `0`] live_slots_agree_array_element)) >>
      qexists_tac `n` >> simp[])
  >- (rename1 `live_slots_agree st rt off (1 + max * type_slot_size tv) _` >>
      `read_slot rt off = read_slot st off` by
        (once_rewrite_tac[EQ_SYM_EQ] >>
         irule live_slots_agree_head >> goal_assum (drule_at Any) >>
         simp[] >> rpt strip_tac >> spose_not_then strip_assume_tac >>
         drule (cj 1 dead_bytes_range) >> decide_tac) >>
      asm_rewrite_tac[LET_THM] >> BETA_TAC >>
      Cases_on `w2n (read_slot st off) <= max` >> asm_rewrite_tac[] >>
      qpat_x_assum `_ <= _ ==> _` (drule_then (qspec_then `rt` mp_tac)) >>
      impl_tac >-
        (rpt strip_tac >>
         irule (Q.SPECL [`st`, `rt`, `off`, `1`] live_slots_agree_array_element) >>
         qexists_tac `max` >> fs[MIN_DEF]) >>
      disch_then SUBST1_TAC >> simp[])
  >- (first_x_assum (drule_then SUBST1_TAC) >> simp[])
  >| [drule_then strip_assume_tac
        (SIMP_RULE bool_ss [Cong live_slots_agree_cong, type_slot_size_def,
          dead_bytes_def] (cj 1 live_slots_agree_fields)),
      drule_then strip_assume_tac live_slots_agree_array_cons,
      drule_then strip_assume_tac live_slots_agree_array_cons,
      drule_then strip_assume_tac
        (SIMP_RULE bool_ss [Cong live_slots_agree_cong, type_slot_size_def,
          dead_bytes_def] (cj 2 live_slots_agree_fields))] >>
  qpat_x_assum `!rt. live_slots_agree _ _ _ _ _ ==> decode_value _ _ _ = _`
    (drule_then (SUBST1_TAC o SYM)) >>
  rename1 `case decode_value st off tv of _ => _` >>
  Cases_on `decode_value st off tv` >> fs[] >>
  first_x_assum (drule_then SUBST1_TAC) >> simp[]
QED

Theorem decode_value_storage_range_agree:
  !st rt w tv.
    storage_range_agree st rt w tv ==>
    decode_value st (w2n w) tv = decode_value rt (w2n w) tv
Proof
  rpt strip_tac >> irule (cj 1 decode_live_slots_agree) >>
  gvs[storage_range_agree_def, live_slots_agree_def] >> rpt strip_tac >>
  qpat_x_assum `!k b. _ ==> _`
    (qspecl_then [`n2w j`, `b`] mp_tac) >>
  `j < dimword(:256)` by decide_tac >>
  simp[read_slot_def, w2n_n2w, LESS_MOD]
QED

Theorem decode_value_storage_agree_live:
  !H tr st rt w tv.
    storage_agree (storage_dead H tr st) st rt /\
    storage_read_live H tr st w tv /\
    w2n w + type_slot_size tv <= dimword(:256) ==>
    decode_value st (w2n w) tv = decode_value rt (w2n w) tv
Proof
  rpt strip_tac >> irule decode_value_storage_range_agree >>
  drule_all storage_range_agree_of_live >> simp[]
QED
