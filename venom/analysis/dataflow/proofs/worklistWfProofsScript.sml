(*
 * Worklist Iteration — Well-Founded Rank Convergence
 *
 * Convergence and fixpoint theorems under an arbitrary well-founded
 * strict-descent relation R on a state rank rho, permitting unbounded
 * queue growth on changed steps.
 *)

Theory worklistWfProofs
Ancestors
  worklistDefs pred_set

Theorem wl_terminates_wf:
 !R rho changed process deps P valid.
 WF R /\
 (!l s. changed l s (process l s) <=> process l s <> s) /\
 (!l s. valid l /\ P s /\ process l s <> s ==>
        R (rho (process l s)) (rho s)) /\
 (!l s. valid l /\ P s ==> P (process l s)) /\
 (!l. valid l ==> EVERY valid (deps l)) ==>
 !wl st. P st /\ EVERY valid wl ==>
 ?n. FST (FUNPOW (wl_step changed process deps) n (wl,st)) = []
Proof
 rpt gen_tac >> strip_tac >>
 `!r. !st wl. rho st = r /\ P st /\ EVERY valid wl ==>
  ?n. FST (FUNPOW (wl_step changed process deps) n (wl,st)) = []`
   suffices_by metis_tac[] >>
 qpat_x_assum `WF R` (mp_tac o MATCH_MP relationTheory.WF_INDUCTION_THM) >>
 disch_then ho_match_mp_tac >> qx_gen_tac `r` >> strip_tac >>
 qx_gen_tac `st` >> Induct >> rpt strip_tac
 >- (qexists_tac `0` >> simp[arithmeticTheory.FUNPOW]) >>
 gvs[listTheory.EVERY_DEF] >> Cases_on `process h st = st`
 >- (qexists_tac `SUC n` >> simp[arithmeticTheory.FUNPOW, wl_step_def]) >>
 `P (process h st)` by metis_tac[] >>
 `R (rho (process h st)) (rho st)` by metis_tac[] >>
 `EVERY valid (wl ++ deps h)` by
   metis_tac[listTheory.EVERY_APPEND] >>
 qpat_x_assum `!r'. R r' _ ==> _` drule >>
 disch_then (qspecl_then [`process h st`, `wl ++ deps h`] mp_tac) >>
 simp[] >> disch_then (qx_choose_then `steps` assume_tac) >>
 qexists_tac `SUC steps` >> simp[arithmeticTheory.FUNPOW, wl_step_def]
QED

Theorem wl_while_finite[local]:
 !changed process deps Q s.
 (?n. FST (FUNPOW (wl_step changed process deps) n s) = []) /\
 Q s /\ (!p. Q p /\ FST p <> [] ==> Q (wl_step changed process deps p)) ==>
 Q (WHILE (\p. FST p <> []) (wl_step changed process deps) s) /\
 FST (WHILE (\p. FST p <> []) (wl_step changed process deps) s) = []
Proof
 rpt gen_tac >> strip_tac >>
 `?result. OWHILE (\p. FST p <> []) (wl_step changed process deps) s = SOME result` by
   (simp[WhileTheory.OWHILE_def] >> metis_tac[]) >>
 drule WhileTheory.OWHILE_WHILE >> strip_tac >> simp[] >>
 reverse conj_tac
 >- (drule WhileTheory.OWHILE_ENDCOND >> simp[]) >>
 irule WhileTheory.OWHILE_INV_IND >>
 qexistsl_tac [`\p. FST p <> []`, `wl_step changed process deps`, `s`] >> simp[]
QED

Theorem wl_terminates_stable:
  (!lbl st. ~changed lbl st st) /\
  (?k. !n. k <= n ==>
    SND (FUNPOW (wl_step changed process deps) n (wl,st)) =
    SND (FUNPOW (wl_step changed process deps) k (wl,st))) ==>
  ?n. FST (FUNPOW (wl_step changed process deps) n (wl,st)) = []
Proof
  strip_tac >>
  qabbrev_tac `trace = \n. FUNPOW (wl_step changed process deps) n (wl,st)` >>
  `!n. k <= n ==> SND (trace n) = SND (trace k)` by
    (simp[Abbr `trace`] >> rpt strip_tac >>
     first_x_assum irule >> simp[]) >>
  `!n. trace (SUC n) = wl_step changed process deps (trace n)` by
    simp[Abbr `trace`, arithmeticTheory.FUNPOW_SUC] >>
  `!p. SND (wl_step changed process deps p) = SND p ==>
       LENGTH (FST (wl_step changed process deps p)) = PRE (LENGTH (FST p))` by
    (Cases >> Cases_on `q` >> simp[wl_step_def] >>
     Cases_on `changed h r (process h r)` >> fs[] >> metis_tac[]) >>
  `!n. LENGTH (FST (trace (k + n))) = LENGTH (FST (trace k)) - n` by
    (Induct >- simp[] >>
     `SND (trace (SUC (k + n))) = SND (trace (k + n))` by
       (qpat_x_assum `!t. k <= t ==> SND (trace t) = _`
          (fn th => mp_tac (Q.SPEC `SUC (k + n)` th) >>
                    mp_tac (Q.SPEC `k + n` th)) >> simp[]) >>
     `LENGTH (FST (trace (SUC (k + n)))) = PRE (LENGTH (FST (trace (k + n))))`
       by metis_tac[] >>
     qpat_x_assum `!i. trace (SUC i) = _` kall_tac >>
     fs[arithmeticTheory.ADD_CLAUSES] >> decide_tac) >>
  qexists_tac `k + LENGTH (FST (trace k))` >>
  first_x_assum (qspec_then `LENGTH (FST (trace k))` mp_tac) >>
  simp[Abbr `trace`]
QED

Theorem wl_iterate_exit_invariant:
  !changed process deps wl st Q.
  (?n. FST (FUNPOW (wl_step changed process deps) n (wl,st)) = []) /\
  Q (wl,st) /\
  (!p. Q p /\ FST p <> [] ==> Q (wl_step changed process deps p)) ==>
  Q (wl_iterate changed process deps wl st) /\
  FST (wl_iterate changed process deps wl st) = []
Proof
  simp[wl_iterate_def] >> metis_tac[wl_while_finite]
QED

Theorem finite_stable_coordinates:
  FINITE cells /\
  (!c. c IN cells ==> ?k. !n. k <= n ==> trace c n = trace c k) ==>
  ?k. !n c. k <= n /\ c IN cells ==> trace c n = trace c k
Proof
  qid_spec_tac `cells` >> Induct_on `FINITE` >> simp[] >>
  rw[pred_setTheory.IN_INSERT] >>
  rename1 `FINITE cells` >>
  rename1 `c NOTIN cells` >>
  `?k. !n x. k <= n /\ x IN cells ==> trace x n = trace x k`
    by metis_tac[] >>
  `?j. !n. j <= n ==> trace c n = trace c j` by metis_tac[] >>
  qexists_tac `MAX j k` >> rpt strip_tac >>
  Cases_on `c' = c`
  >- (`j <= n /\ j <= MAX j k` by
        fs[arithmeticTheory.MAX_LE] >>
      gvs[] >> metis_tac[]) >>
  `k <= n /\ k <= MAX j k` by
    fs[arithmeticTheory.MAX_LE] >>
  metis_tac[]
QED

Theorem stable_from_constant_update:
  (!n. k <= n ==> trace (SUC n) = trace n \/ trace (SUC n) = v) ==>
  ?k. !n. k <= n ==> trace n = trace k
Proof
  strip_tac >>
  Cases_on `?n. k <= n /\ trace n = v`
  >- (pop_assum (qx_choose_then `n` strip_assume_tac) >>
      qexists_tac `n` >>
      `!i. trace (n + i) = trace n` by
        (Induct >> simp[arithmeticTheory.ADD_CLAUSES] >>
         qpat_x_assum `!t. k <= t ==> _ \/ _`
           (qspec_then `n + i` mp_tac) >>
         `k <= n + i` by decide_tac >> simp[]) >>
      rpt strip_tac >> `n' = n + (n' - n)` by decide_tac >> metis_tac[]) >>
  qexists_tac `k` >>
  `!i. trace (k + i) = trace k` by
    (Induct >> simp[arithmeticTheory.ADD_CLAUSES] >>
     qpat_x_assum `!n. k <= n ==> _ \/ _`
       (qspec_then `k + i` mp_tac) >> simp[] >>
     `k <= SUC (i + k)` by decide_tac >> metis_tac[]) >>
  rpt strip_tac >> `n = k + (n - k)` by decide_tac >> metis_tac[]
QED

(* A cell that acquires a value for the first time reads cells that were
   already populated. Those first visits order the value dependencies. *)
Theorem overwrite_coordinates_stabilize:
  (!c. trace c 0 = NONE) /\
  (!c n. trace c (SUC n) = trace c n \/
         trace c (SUC n) = transfer c (\p. trace p n)) /\
  (!c. FINITE (reads c)) /\
  (!c input1 input2. (!p. p IN reads c ==> input1 p = input2 p) ==>
     transfer c input1 = transfer c input2) /\
  (!c input. transfer c input <> NONE ==> !p. p IN reads c ==> input p <> NONE)
  ==>
  !c. ?k. !n. k <= n ==> trace c n = trace c k
Proof
  strip_tac >>
  `!n c. trace c n <> NONE /\ (!m. m < n ==> trace c m = NONE) ==>
         ?k. !i. k <= i ==> trace c i = trace c k` by
    (completeInduct_on `n` >> rpt strip_tac >>
     Cases_on `n` >- gvs[] >>
     rename1 `trace c (SUC t) <> NONE` >>
     `trace c t = NONE` by
       (first_x_assum (qspec_then `t` mp_tac) >> simp[]) >>
     `transfer c (\p. trace p t) <> NONE` by
       (qpat_x_assum `!c n. _ \/ _` (qspecl_then [`c`, `t`] mp_tac) >>
        metis_tac[]) >>
     `!p. p IN reads c ==> ?k. !i. k <= i ==> trace p i = trace p k` by
       (rpt strip_tac >>
        `trace p t <> NONE` by
          (qpat_x_assum `!c f. transfer c f <> NONE ==> _`
             (qspecl_then [`c`, `\p. trace p t`] mp_tac) >> simp[]) >>
        qspecl_then [`\i. trace p i <> NONE`] mp_tac arithmeticTheory.WOP >>
        impl_tac >- metis_tac[] >>
        disch_then (qx_choose_then `m` strip_assume_tac) >>
        `m < SUC t` by
          (CCONTR_TAC >> `t < m` by decide_tac >> metis_tac[]) >>
        metis_tac[]) >>
     `?k. !i p. k <= i /\ p IN reads c ==> trace p i = trace p k` by
       metis_tac[finite_stable_coordinates] >>
     irule stable_from_constant_update >>
     qexistsl_tac [`k`, `transfer c (\p. trace p k)`] >> rpt strip_tac >>
     `transfer c (\p. trace p n) = transfer c (\p. trace p k)` by
       (qpat_x_assum `!c f g. _ ==> transfer c f = transfer c g`
          (qspecl_then [`c`, `\p. trace p n`, `\p. trace p k`] mp_tac) >>
        simp[]) >>
     qpat_x_assum `!c n. _ \/ _` (qspecl_then [`c`, `n`] mp_tac) >>
     simp[]) >>
  gen_tac >> Cases_on `?n. trace c n <> NONE`
  >- (qspecl_then [`\i. trace c i <> NONE`] mp_tac arithmeticTheory.WOP >>
      simp[] >> metis_tac[]) >>
  qexists_tac `0` >> simp[] >> metis_tac[]
QED

Theorem wl_iterate_terminates_wf:
 !R rho changed process deps wl0 st0 P valid.
 WF R /\
 (!l s. changed l s (process l s) <=> process l s <> s) /\
 (!l s. valid l /\ P s /\ process l s <> s ==>
        R (rho (process l s)) (rho s)) /\
 (!l s. valid l /\ P s ==> P (process l s)) /\
 P st0 /\ EVERY valid wl0 /\
 (!l. valid l ==> EVERY valid (deps l)) ==>
 FST (wl_iterate changed process deps wl0 st0) = [] /\
 P (SND (wl_iterate changed process deps wl0 st0))
Proof
 rpt gen_tac >> strip_tac >>
 `(?n. FST (FUNPOW (wl_step changed process deps) n (wl0,st0)) = [])` by
   (drule_all wl_terminates_wf >> simp[]) >>
 `(P (SND (WHILE (\p. FST p <> []) (wl_step changed process deps) (wl0,st0))) /\
  EVERY valid (FST (WHILE (\p. FST p <> []) (wl_step changed process deps) (wl0,st0)))) /\
  FST (WHILE (\p. FST p <> []) (wl_step changed process deps) (wl0,st0)) = []` by
   (ho_match_mp_tac wl_while_finite >>
    conj_tac >- metis_tac[] >> simp[] >>
    rpt strip_tac >> Cases_on `p` >> Cases_on `q` >>
    gvs[wl_step_def, listTheory.EVERY_DEF] >>
    Cases_on `process h r = r` >> gvs[listTheory.EVERY_APPEND] >>
    metis_tac[]) >>
 simp[wl_iterate_def]
QED

Theorem wl_step_preserves_pending:
 !changed process deps labels p.
 (!l s. changed l s (process l s) <=> process l s <> s) /\
 wl_deps_complete changed process deps /\
 (!l. MEM l labels /\ process l (SND p) <> SND p ==> MEM l (FST p)) /\
 FST p <> [] ==>
 !l. MEM l labels /\
 process l (SND (wl_step changed process deps p)) <>
   SND (wl_step changed process deps p) ==>
 MEM l (FST (wl_step changed process deps p))
Proof
 rpt gen_tac >> strip_tac >> Cases_on `p` >> Cases_on `q` >> gvs[] >>
 qpat_x_assum `wl_deps_complete _ _ _`
   (mp_tac o REWRITE_RULE [wl_deps_complete_def]) >>
 qpat_x_assum `!l s. changed _ _ _ <=> _`
   (fn equiv => RULE_ASSUM_TAC (REWRITE_RULE [equiv]) >>
    assume_tac equiv >> disch_then (assume_tac o REWRITE_RULE [equiv])) >>
 Cases_on `process h r = r` >> simp[wl_step_def] >> rpt strip_tac
 >- (`l = h \/ MEM l t` by metis_tac[listTheory.MEM] >> gvs[]) >>
 simp[listTheory.MEM_APPEND] >> Cases_on `process l r = r`
 >- (disj2_tac >>
     qpat_x_assum `!lbl st. _ ==> !b. _`
       (qspecl_then [`h`, `r`] mp_tac) >> simp[]) >>
 `l = h \/ MEM l t` by metis_tac[listTheory.MEM] >> gvs[] >>
 disj2_tac >>
 qpat_x_assum `!lbl st. _ ==> !b. _`
   (qspecl_then [`h`, `r`] mp_tac) >> simp[]
QED

Theorem wl_iterate_fixpoint_terminated:
 (!l s. changed l s (process l s) <=> process l s <> s) /\
 wl_deps_complete changed process deps /\
 (!l. MEM l labels ==> MEM l wl) /\
 (?n. FST (FUNPOW (wl_step changed process deps) n (wl,st)) = []) ==>
 is_fixpoint process labels (SND (wl_iterate changed process deps wl st))
Proof
  strip_tac >>
  qspecl_then [`changed`, `process`, `deps`, `wl`, `st`,
    `\(pending,state). !l. MEM l labels /\ process l state <> state ==>
                         MEM l pending`] mp_tac wl_iterate_exit_invariant >>
  impl_tac
  >- (simp[] >> conj_tac >- metis_tac[] >>
      gen_tac >> Cases_on `p` >> simp[pairTheory.ELIM_UNCURRY] >>
      rpt strip_tac >>
      qspecl_then [`changed`, `process`, `deps`, `labels`, `(q,r)`] mp_tac
        wl_step_preserves_pending >>
      simp[]) >>
  Cases_on `wl_iterate changed process deps wl st` >>
  simp[is_fixpoint_def] >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem wl_step_scanned[local]:
  !changed process deps scanned initial st h wl.
  (!l s. changed l s (process l s) <=> process l s <> s) /\
  wl_deps_complete changed process deps /\
  (!l s. scanned l (process l s)) /\
  (!l k s. l <> k ==> (scanned k (process l s) <=> scanned k s)) /\
  (!l. MEM l initial ==> scanned l st \/ MEM l (h::wl)) /\
  (!l k. scanned l st /\ MEM k (deps l) ==> scanned k st \/ MEM k (h::wl)) /\
  (!l. scanned l st /\ process l st <> st ==> MEM l (h::wl)) ==>
  (\(pending,state).
    (!l. MEM l initial ==> scanned l state \/ MEM l pending) /\
    (!l k. scanned l state /\ MEM k (deps l) ==>
           scanned k state \/ MEM k pending) /\
    (!l. scanned l state /\ process l state <> state ==> MEM l pending))
    (wl_step changed process deps (h::wl,st))
Proof
  rpt gen_tac >> strip_tac >>
  `!k. scanned k (process h st) <=> k = h \/ scanned k st` by
    (gen_tac >> Cases_on `k = h` >> metis_tac[]) >>
  Cases_on `process h st = st`
  >- (simp[wl_step_def] >> metis_tac[listTheory.MEM]) >>
  simp[wl_step_def, listTheory.MEM_APPEND] >>
  rpt conj_tac
  >- metis_tac[listTheory.MEM]
  >- metis_tac[listTheory.MEM]
  >- (fs[wl_deps_complete_def] >>
      rpt strip_tac >> Cases_on `l = h`
      >- metis_tac[] >>
      Cases_on `process l st = st`
      >- metis_tac[] >>
      metis_tac[listTheory.MEM])
QED

Theorem wl_iterate_scanned_fixpoint:
  (!l s. changed l s (process l s) <=> process l s <> s) /\
  wl_deps_complete changed process deps /\
  (!l s. scanned l (process l s)) /\
  (!l k s. l <> k ==> (scanned k (process l s) <=> scanned k s)) /\
  (!l. ~scanned l st) /\
  (?n. FST (FUNPOW (wl_step changed process deps) n (initial,st)) = []) /\
  (!l. MEM l labels ==>
       ?start. MEM start initial /\ RTC (\a b. MEM b (deps a)) start l) ==>
  is_fixpoint process labels (SND (wl_iterate changed process deps initial st))
Proof
  strip_tac >>
  qspecl_then [`changed`, `process`, `deps`, `initial`, `st`,
    `\(pending,state).
      (!l. MEM l initial ==> scanned l state \/ MEM l pending) /\
      (!l k. scanned l state /\ MEM k (deps l) ==>
             scanned k state \/ MEM k pending) /\
      (!l. scanned l state /\ process l state <> state ==> MEM l pending)`]
    mp_tac wl_iterate_exit_invariant >>
  impl_tac
  >- (simp[] >> conj_tac >- metis_tac[] >>
      gen_tac >> Cases_on `p` >> Cases_on `q` >> simp[] >>
      rpt strip_tac >>
      qspecl_then [`changed`, `process`, `deps`, `scanned`,
                   `initial`, `r`, `h`, `t`] mp_tac wl_step_scanned >>
      simp[] >> metis_tac[]) >>
  Cases_on `wl_iterate changed process deps initial st` >>
  simp[is_fixpoint_def] >> strip_tac >> gvs[] >>
  `!start lbl. RTC (\a b. MEM b (deps a)) start lbl ==>
                scanned start r ==> scanned lbl r` by
    (ho_match_mp_tac relationTheory.RTC_INDUCT >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem wl_iterate_fixpoint_wf:
 !R rho changed process deps wl0 st0 labels P valid.
 WF R /\
 (!l s. changed l s (process l s) <=> process l s <> s) /\
 (!l s. valid l /\ P s /\ process l s <> s ==>
        R (rho (process l s)) (rho s)) /\
 (!l s. valid l /\ P s ==> P (process l s)) /\
 P st0 /\ EVERY valid wl0 /\
 (!l. valid l ==> EVERY valid (deps l)) /\
 wl_deps_complete changed process deps /\
 (!l. MEM l labels ==> MEM l wl0) ==>
 is_fixpoint process labels (SND (wl_iterate changed process deps wl0 st0))
Proof
 rpt gen_tac >> strip_tac >>
 `?n. FST (FUNPOW (wl_step changed process deps) n (wl0,st0)) = []` by
   (drule_all wl_terminates_wf >> simp[]) >>
 `(!l. MEM l labels /\
       process l (SND (WHILE (\p. FST p <> []) (wl_step changed process deps) (wl0,st0))) <>
       SND (WHILE (\p. FST p <> []) (wl_step changed process deps) (wl0,st0)) ==>
       MEM l (FST (WHILE (\p. FST p <> []) (wl_step changed process deps) (wl0,st0)))) /\
  FST (WHILE (\p. FST p <> []) (wl_step changed process deps) (wl0,st0)) = []` by
   (ho_match_mp_tac wl_while_finite >>
    conj_tac >- metis_tac[] >> simp[] >>
    rpt strip_tac >> irule wl_step_preserves_pending >> simp[] >>
    metis_tac[]) >>
 gvs[wl_iterate_def, is_fixpoint_def] >> metis_tac[listTheory.MEM]
QED
