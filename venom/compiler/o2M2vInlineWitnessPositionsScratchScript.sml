(* Exact occurrence positions in the caller-label projection of a path. *)
Theory o2M2vInlineWitnessPositionsScratch
Ancestors arithmetic[qualified,ignore_grammar]
  list rich_list passSharedProps

Theorem witness_filter_index[local]:
  !path (keep : 'a -> bool) n. n < LENGTH (FILTER keep path) ==>
    ?i. i < LENGTH path /\ keep (EL i path) /\
        LENGTH (FILTER keep (TAKE i path)) = n
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `keep h` >> simp[]
  >- (Cases_on `n` >> simp[]
      >- (qexists_tac `0` >> simp[]) >>
      strip_tac >> first_x_assum drule >> strip_tac >>
      qexists_tac `SUC i` >> simp[]) >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `SUC i` >> simp[]
QED

Theorem witness_filter_rank_mono[local]:
  !path (keep : 'a -> bool) i j. i <= j ==>
    LENGTH (FILTER keep (TAKE i path)) <= LENGTH (FILTER keep (TAKE j path))
Proof
  rpt strip_tac >>
  `TAKE i path ++ TAKE (j - i) (DROP i path) = TAKE j path` by
    simp[take_drop_partition] >>
  pop_assum (SUBST1_TAC o SYM) >> simp[FILTER_APPEND_DISTRIB]
QED

Theorem witness_filter_rank_lt[local]:
  !path (keep : 'a -> bool) i j. i < j /\ i < LENGTH path /\ keep (EL i path) ==>
    LENGTH (FILTER keep (TAKE i path)) < LENGTH (FILTER keep (TAKE j path))
Proof
  rpt strip_tac >>
  `SUC i <= j` by decide_tac >>
  drule witness_filter_rank_mono >>
  disch_then (qspecl_then [`path`, `keep`] mp_tac) >>
  drule_all filter_take_keep >> simp[]
QED

Theorem witness_filter_no_middle[local]:
  u < LENGTH path /\ v < LENGTH path /\ keep (EL u path) /\ keep (EL v path) /\
  LENGTH (FILTER keep (TAKE v path)) = SUC (LENGTH (FILTER keep (TAKE u path))) ==>
  u < v /\ (!j. u < j /\ j < v ==> ~keep (EL j path))
Proof
  strip_tac >>
  `u < v` by
    (CCONTR_TAC >> `v <= u` by decide_tac >>
     drule witness_filter_rank_mono >> disch_then (qspecl_then [`path`, `keep`] mp_tac) >>
     simp[]) >>
  simp[] >> rpt strip_tac >>
  `j < LENGTH path` by decide_tac >>
  `LENGTH (FILTER keep (TAKE u path)) < LENGTH (FILTER keep (TAKE j path))` by
    (irule witness_filter_rank_lt >> simp[]) >>
  `LENGTH (FILTER keep (TAKE j path)) < LENGTH (FILTER keep (TAKE v path))` by
    (irule witness_filter_rank_lt >> simp[]) >>
  decide_tac
QED

(* The last edge of a completed gap is necessarily its return edge. *)
Theorem witness_gap_predecessor[local]:
  u < v /\ v < LENGTH path /\ keep (EL u path) /\ keep (EL v path) /\
  (!j. u < j /\ j < v ==> ~keep (EL j path)) /\
  (!i. SUC i < LENGTH path ==>
    (keep (EL i path) /\ EL i path <> cut ==> keep (EL (SUC i) path)) /\
    (EL i path = cut ==> ~keep (EL (SUC i) path)) /\
    (~keep (EL i path) /\ keep (EL (SUC i) path) ==> EL i path = r)) ==>
  (if EL u path = cut then u < v - 1 /\ EL (v - 1) path = r
   else u = v - 1)
Proof
  strip_tac >>
  `SUC u < LENGTH path` by decide_tac >>
  `SUC (v - 1) = v` by decide_tac >>
  `SUC (v - 1) < LENGTH path` by simp[] >>
  qpat_x_assum `!i. SUC i < LENGTH path ==> _`
    (fn th => qspec_then `u` mp_tac th >> qspec_then `v - 1` mp_tac th) >>
  simp[] >> rpt strip_tac >>
  Cases_on `EL u path = cut` >> simp[]
  >- (`u < v - 1` by (CCONTR_TAC >> `SUC u = v` by decide_tac >> metis_tac[]) >>
      `v - 1 < v` by decide_tac >> metis_tac[]) >>
  CCONTR_TAC >> `SUC u < v` by decide_tac >> gvs[]
QED

Theorem witness_filtered_predecessor[local]:
  (!n. n < LENGTH (FILTER keep path) ==>
       pos n < LENGTH path /\ keep (EL (pos n) path) /\
       LENGTH (FILTER keep (TAKE (pos n) path)) = n) /\
  (!i. SUC i < LENGTH path ==>
    (keep (EL i path) /\ EL i path <> cut ==> keep (EL (SUC i) path)) /\
    (EL i path = cut ==> ~keep (EL (SUC i) path)) /\
    (~keep (EL i path) /\ keep (EL (SUC i) path) ==> EL i path = r)) /\
  SUC n < LENGTH (FILTER keep path) ==>
  pos n < pos (SUC n) /\
  EL (pos (SUC n) - 1) path = (if EL n (FILTER keep path) = cut then r
                               else EL n (FILTER keep path)) /\
  (EL n (FILTER keep path) <> cut ==> pos n = pos (SUC n) - 1)
Proof
  strip_tac >>
  `n < LENGTH (FILTER keep path)` by decide_tac >>
  qpat_x_assum `!n. n < LENGTH _ ==> _`
    (fn th => qspec_then `n` mp_tac th >> qspec_then `SUC n` mp_tac th) >>
  simp[] >> ntac 2 (disch_then strip_assume_tac) >>
  `EL n (FILTER keep path) = EL (pos n) path` by
    (drule_all filter_take_el >> simp[]) >>
  `pos n < pos (SUC n) /\
   (!j. pos n < j /\ j < pos (SUC n) ==> ~keep (EL j path))` by
    (irule witness_filter_no_middle >> simp[]) >>
  simp[] >>
  drule_all witness_gap_predecessor >>
  Cases_on `EL (pos n) path = cut` >> simp[]
QED

Theorem witness_filtered_last[local]:
  path <> [] /\ FILTER keep path <> [] /\
  (!i. SUC i < LENGTH path ==>
    (keep (EL i path) /\ EL i path <> cut ==> keep (EL (SUC i) path))) ==>
  LAST (FILTER keep path) = if keep (LAST path) then LAST path else cut
Proof
  strip_tac >> Cases_on `keep (LAST path)` >> simp[]
  >- (`FILTER keep (FRONT path ++ [LAST path]) = FILTER keep path` by
        simp[APPEND_FRONT_LAST] >>
      pop_assum (SUBST1_TAC o SYM) >> simp[FILTER_APPEND_DISTRIB]) >>
  `LENGTH (FILTER keep path) - 1 < LENGTH (FILTER keep path)` by
    (Cases_on `FILTER keep path` >> gvs[]) >>
  drule witness_filter_index >> strip_tac >>
  `LAST (FILTER keep path) = EL i path` by
    (simp[LAST_EL, arithmeticTheory.PRE_SUB1] >> metis_tac[filter_take_el]) >>
  `i <> LENGTH path - 1` by
    (strip_tac >> metis_tac[LAST_EL, arithmeticTheory.PRE_SUB1]) >>
  `SUC i < LENGTH path` by decide_tac >>
  `~keep (EL (SUC i) path)` by
    (strip_tac >>
     `LENGTH (FILTER keep (TAKE (SUC i) path)) < LENGTH (FILTER keep path)` by
       (irule filter_take_lt >> simp[]) >>
     `LENGTH (FILTER keep (TAKE (SUC i) path)) =
      SUC (LENGTH (FILTER keep (TAKE i path)))` by
       (irule filter_take_keep >> simp[]) >>
     decide_tac) >>
  simp[] >> metis_tac[]
QED

Theorem witness_mem_front_el[local]:
  path <> [] ==>
  (MEM l (FRONT path) <=> ?i. i < LENGTH path - 1 /\ l = EL i path)
Proof
  strip_tac >> simp[Once MEM_EL, listTheory.LENGTH_FRONT] >>
  metis_tac[FRONT_EL, listTheory.LENGTH_FRONT]
QED

Theorem m2v_inline_filtered_positions:
  !keep path cut r.
    path <> [] /\ keep (HD path) /\ keep cut /\ ~keep r /\
    (!i. SUC i < LENGTH path ==>
      (keep (EL i path) /\ EL i path <> cut ==> keep (EL (SUC i) path)) /\
      (EL i path = cut ==> ~keep (EL (SUC i) path)) /\
      (~keep (EL i path) /\ keep (EL (SUC i) path) ==> EL i path = r)) ==>
    let cp = FILTER keep path in
    cp <> [] /\
    LAST cp = (if keep (LAST path) then LAST path else cut) /\
    (!l. MEM l (FRONT cp) ==>
         MEM l (FRONT path) /\ (l = cut ==> MEM r (FRONT path))) /\
    (!n. n < LENGTH cp - 1 ==>
      ?t. t < LENGTH path - 1 /\
          EL t path = (if EL n cp = cut then r else EL n cp) /\
          (0 < n /\ EL n cp <> cut ==>
             0 < t /\ EL (t - 1) path =
                       (if EL (n - 1) cp = cut then r else EL (n - 1) cp)))
Proof
  rpt gen_tac >> simp[LET_THM] >> strip_tac >>
  `FILTER keep path <> []` by (Cases_on `path` >> gvs[]) >>
  simp[] >> conj_tac
  >- (irule witness_filtered_last >> metis_tac[]) >>
  `?pos. !n. n < LENGTH (FILTER keep path) ==>
        pos n < LENGTH path /\ keep (EL (pos n) path) /\
        LENGTH (FILTER keep (TAKE (pos n) path)) = n` by
    (simp[GSYM SKOLEM_THM, RIGHT_EXISTS_IMP_THM] >>
     metis_tac[witness_filter_index]) >>
  `!n. n < LENGTH (FILTER keep path) ==> EL n (FILTER keep path) = EL (pos n) path` by
    (rpt strip_tac >> first_x_assum drule >> strip_tac >>
     drule_all filter_take_el >> simp[]) >>
  `!n. SUC n < LENGTH (FILTER keep path) ==>
     pos n < pos (SUC n) /\
     EL (pos (SUC n) - 1) path = (if EL n (FILTER keep path) = cut then r
                                 else EL n (FILTER keep path)) /\
     (EL n (FILTER keep path) <> cut ==> pos n = pos (SUC n) - 1)` by
    (gen_tac >> disch_tac >> drule_all witness_filtered_predecessor >> simp[]) >>
  conj_tac
  >- (gen_tac >> simp[Once witness_mem_front_el] >> strip_tac >>
      rename1 `n < LENGTH (FILTER keep path) - 1` >>
      `SUC n < LENGTH (FILTER keep path) /\ n < LENGTH (FILTER keep path)` by decide_tac >>
      `pos n < pos (SUC n) /\ pos (SUC n) < LENGTH path` by metis_tac[] >>
      conj_tac
      >- (simp[witness_mem_front_el] >>
          qexists_tac `pos n` >> conj_tac >- decide_tac >> metis_tac[]) >>
      strip_tac >> simp[witness_mem_front_el] >>
      qexists_tac `pos (SUC n) - 1` >>
      conj_tac >- decide_tac >>
      metis_tac[]) >>
  rpt strip_tac >>
  `SUC n < LENGTH (FILTER keep path)` by decide_tac >>
  `pos n < pos (SUC n) /\ pos (SUC n) < LENGTH path` by metis_tac[] >>
  qexists_tac `pos (SUC n) - 1` >>
  conj_tac >- decide_tac >>
  conj_tac >- metis_tac[] >>
  strip_tac >>
  `pos (SUC n) - 1 = pos n` by metis_tac[] >>
  `SUC (n - 1) = n /\ SUC (n - 1) < LENGTH (FILTER keep path)` by decide_tac >>
  `pos (n - 1) < pos n /\
   EL (pos n - 1) path = (if EL (n - 1) (FILTER keep path) = cut then r
                         else EL (n - 1) (FILTER keep path))` by metis_tac[] >>
  qpat_x_assum `pos (SUC n) - 1 = pos n` SUBST1_TAC >>
  conj_tac >- decide_tac >> first_assum ACCEPT_TAC
QED
