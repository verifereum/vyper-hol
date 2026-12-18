Theory dftPacketReservedMask
Ancestors
  alist list rich_list sorting option pair arithmetic

Triviality materialized_slots:
  !keys. MAP (λ(key,slot). (key,THE slot))
    (FILTER (λ(key,slot). IS_SOME slot) (ZIP (keys,MAP f keys))) =
  MAP (λkey. (key,THE (f key))) (FILTER (λkey. IS_SOME (f key)) keys)
Proof
  Induct >> simp[] >> gen_tac >> Cases_on ‘f h’ >> simp[]
QED

Triviality materialized_slot_values:
  !keys. MAP SND (MAP (λ(key,slot). (key,THE slot))
    (FILTER (λ(key,slot). IS_SOME slot) (ZIP (keys,MAP f keys)))) =
  MAP THE (FILTER IS_SOME (MAP f keys))
Proof
  Induct >> simp[] >> gen_tac >> Cases_on ‘f h’ >> simp[]
QED

Triviality materialized_lookup_perm:
  ALL_DISTINCT keys /\ ALL_DISTINCT (MAP FST a) /\
  EVERY (λkv. MEM (FST kv) keys) a ==>
  PERM (MAP (λ(key,slot). (key,THE slot))
    (FILTER (λ(key,slot). IS_SOME slot) (ZIP (keys,MAP (ALOOKUP a) keys)))) a
Proof
  strip_tac >>
  rewrite_tac[materialized_slots] >>
  ‘ALL_DISTINCT (MAP (λkey. (key,THE (ALOOKUP a key)))
      (FILTER (λkey. IS_SOME (ALOOKUP a key)) keys))’ by
    (irule ALL_DISTINCT_MAP_INJ >> simp[FILTER_ALL_DISTINCT]) >>
  ‘ALL_DISTINCT a’ by metis_tac[ALL_DISTINCT_MAP] >>
  irule PERM_ALL_DISTINCT >>
  simp[FORALL_PROD, MEM_MAP, MEM_FILTER] >>
  rpt gen_tac >> eq_tac
  >- (rpt strip_tac >> gvs[] >> Cases_on ‘ALOOKUP a p_1’ >> gvs[ALOOKUP_MEM]) >>
  rpt strip_tac >> drule_all ALOOKUP_ALL_DISTINCT_MEM >> strip_tac >>
  simp[] >> fs[EVERY_MEM] >> first_x_assum (qspec_then ‘(p_1,p_2)’ mp_tac) >> simp[]
QED

Theorem reserved_fill_packet_fill:
  !obs resv keys raw.
    LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
      (MAP (ALOOKUP (obs ++ resv)) keys) raw ==>
    LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
      (MAP (ALOOKUP obs) keys) raw
Proof
  rpt gen_tac >> simp[LIST_REL_EL_EQN, EL_MAP] >> strip_tac >>
  rpt strip_tac >> first_x_assum (qspec_then `n` mp_tac) >>
  simp[ALOOKUP_APPEND] >> Cases_on `ALOOKUP obs (EL n keys)` >> simp[]
QED

Theorem reserved_mask:
  ALL_DISTINCT keys /\ ALL_DISTINCT (MAP FST obs) /\
  raw_slots = MAP (ALOOKUP obs) keys /\
  PERM (MAP (\(key,slot). (key,THE slot))
    (FILTER (\(key,slot). IS_SOME slot) (ZIP (keys,raw_slots)))) obs /\
  ALL_DISTINCT wkeys /\ EVERY (\key. ~MEM key (MAP FST obs) /\ MEM key keys) wkeys /\
  n = MIN (LENGTH wkeys) (LENGTH unused) /\
  resv = ZIP (TAKE n wkeys,TAKE n unused) /\
  slots = MAP (ALOOKUP (obs ++ resv)) keys ==>
  LENGTH slots = LENGTH raw_slots /\
  ALL_DISTINCT (MAP FST (obs ++ resv)) /\
  PERM (MAP (\(key,slot). (key,THE slot))
    (FILTER (\(key,slot). IS_SOME slot) (ZIP (keys,slots)))) (obs ++ resv) /\
  PERM (MAP THE (FILTER IS_SOME slots) ++ DROP n unused)
       (MAP THE (FILTER IS_SOME raw_slots) ++ unused) /\
  !raw. LIST_REL (\slot w. slot = NONE \/ slot = SOME w) slots raw ==>
    LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw /\
    !key. ALOOKUP (obs ++ ZIP (keys,raw)) key =
          ALOOKUP (obs ++ resv ++ ZIP (keys,raw)) key
Proof
  strip_tac >>
  ‘n <= LENGTH wkeys /\ n <= LENGTH unused’ by fs[MIN_DEF] >>
  ‘MAP FST resv = TAKE n wkeys /\ MAP SND resv = TAKE n unused’ by simp[MAP_ZIP] >>
  ‘!key. MEM key (MAP FST resv) ==> ~MEM key (MAP FST obs) /\ MEM key keys’ by
    (rw[] >> fs[EVERY_MEM] >> metis_tac[MEM_TAKE]) >>
  ‘EVERY (λkv. MEM (FST kv) keys) obs’ by
    (qpat_x_assum ‘raw_slots = _’ SUBST_ALL_TAC >>
     qpat_x_assum ‘PERM _ obs’
       (assume_tac o MATCH_MP PERM_MEM_EQ o REWRITE_RULE [materialized_slots]) >>
     simp[EVERY_MEM] >> qx_gen_tac ‘kv’ >> strip_tac >>
     qpat_x_assum ‘!x. MEM x _ <=> MEM x obs’
       (fn th => drule_then (strip_assume_tac o REWRITE_RULE [MEM_MAP, MEM_FILTER])
         (iffRL (Q.SPEC ‘kv’ th))) >> simp[]) >>
  ‘ALL_DISTINCT (MAP FST (obs ++ resv))’ by
    (simp[ALL_DISTINCT_APPEND, ALL_DISTINCT_TAKE] >> metis_tac[]) >>
  ‘EVERY (λkv. MEM (FST kv) keys) (obs ++ resv)’ by
    (PURE_REWRITE_TAC [EVERY_APPEND] >> conj_tac >- first_assum ACCEPT_TAC >>
     PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >> rpt strip_tac >>
     metis_tac[MEM_MAP]) >>
  conj_tac >- simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  ‘PERM (MAP (λ(key,slot). (key,THE slot))
    (FILTER (λ(key,slot). IS_SOME slot) (ZIP (keys,slots)))) (obs ++ resv)’ by
    (qpat_assum ‘slots = _’ SUBST1_TAC >>
     match_mp_tac materialized_lookup_perm >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (map_every (fn pat => qpat_x_assum pat SUBST_ALL_TAC) [‘raw_slots = _’,‘slots = _’] >>
      qpat_x_assum ‘PERM _ (obs ++ resv)’ (mp_tac o Q.SPEC ‘SND’ o MATCH_MP PERM_MAP) >>
      qpat_x_assum ‘PERM _ obs’ (mp_tac o Q.SPEC ‘SND’ o MATCH_MP PERM_MAP) >>
      PURE_REWRITE_TAC [materialized_slot_values, MAP_APPEND] >>
      rpt strip_tac >>
      irule PERM_TRANS >>
      qexists_tac ‘(MAP SND obs ++ TAKE n unused) ++ DROP n unused’ >>
      conj_tac >-
        (PURE_REWRITE_TAC [PERM_APPEND_IFF] >>
         qpat_assum ‘MAP SND resv = _’ (fn th => PURE_REWRITE_TAC [GSYM th]) >>
         first_assum ACCEPT_TAC) >>
      PURE_REWRITE_TAC [GSYM APPEND_ASSOC, TAKE_DROP, PERM_APPEND_IFF] >>
      ONCE_REWRITE_TAC [PERM_SYM] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum ‘resv = _’ kall_tac >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (map_every (fn pat => qpat_x_assum pat SUBST_ALL_TAC) [‘raw_slots = _’, ‘slots = _’] >>
      qpat_assum ‘LIST_REL _ (MAP (ALOOKUP (obs ++ resv)) keys) raw’
        (ACCEPT_TAC o MATCH_MP reserved_fill_packet_fill)) >>
  qpat_x_assum ‘LIST_REL _ slots raw’ mp_tac >>
  simp[LIST_REL_EL_EQN, EL_MAP] >> strip_tac >>
  gen_tac >> simp[ALOOKUP_APPEND] >>
  Cases_on ‘ALOOKUP obs key’ >> simp[] >>
  Cases_on ‘ALOOKUP resv key’ >> simp[] >>
  rename1 ‘ALOOKUP resv key = SOME w’ >>
  ‘MEM key keys’ by metis_tac[ALOOKUP_MEM, MEM_MAP, FST] >>
  qpat_x_assum ‘MEM key keys’ (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qpat_x_assum ‘!n. n < LENGTH keys ==> _’ drule >>
  simp[ALOOKUP_APPEND] >> strip_tac >>
  irule ALOOKUP_ALL_DISTINCT_MEM >> simp[MAP_ZIP, MEM_ZIP] >>
  qexists_tac ‘n'’ >> gvs[]
QED
