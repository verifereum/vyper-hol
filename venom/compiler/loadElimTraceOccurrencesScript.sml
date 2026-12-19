Theory loadElimTraceOccurrences
Ancestors
  loadElimFrameVisits loadElimOccurrence o2DynRootsDefs contextCodegenRel
  o2HistoryTraceBridge venomExecProofs venomInst venomState finite_map list rich_list arithmetic

Definition le_occ_root_step_def:
  le_occ_root_step fn R (StepOcc bb n fuel s t) =
    gen_step (EL n bb.bb_instructions) s R /\
  le_occ_root_step fn R (PhiOcc bb s t) = entry_roots fn t R
End

Definition le_occ_roots_ok_def:
  le_occ_roots_ok P fn R [] = T /\
  le_occ_roots_ok P fn R (e::es) =
    ((case e of
       StepOcc bb n fuel s t => P R (EL n bb.bb_instructions) s
     | PhiOcc bb s t => T) /\
    le_occ_roots_ok P fn (le_occ_root_step fn R e) es)
End

Theorem le_occ_roots_ok_append:
  !es fs R.
    le_occ_roots_ok P fn R (es ++ fs) <=>
    le_occ_roots_ok P fn R es /\
    le_occ_roots_ok P fn (FOLDL (le_occ_root_step fn) R es) fs
Proof
  Induct >> simp[le_occ_roots_ok_def] >> metis_tac[]
QED

Overload aligned_visits[local] =
  “\fn vs history. !k. k < LENGTH history ==>
     k < LENGTH vs /\ ?e. EL k vs =
       (e,fn,FST (EL k history),SND (EL k history))”

Triviality aligned_visits_snoc:
  aligned_visits fn vs (history ++ [(i,s)]) <=>
  aligned_visits fn vs history /\
  LENGTH history < LENGTH vs /\
  ?e. EL (LENGTH history) vs = (e,fn,i,s)
Proof
  simp[EL_APPEND_EQN,
       DECIDE “!k n:num. k < n + 1 <=> k < n \/ k = n”] >>
  eq_tac >> rpt strip_tac >> res_tac >> simp[] >>
  first_x_assum (qspec_then `LENGTH history` mp_tac) >> simp[]
QED

Triviality le_trace_roots_next:
  k < LENGTH vs /\ EL k vs = (e,fn,i,s) /\
  EL (SUC k) vs = visit ==>
  roots_at vs (SUC k) = visit_roots (gen_step i s (roots_at vs k)) visit
Proof
  strip_tac >> simp[roots_at_def, TAKE_SUC, FOLDL_APPEND, visit_step_def]
QED

Triviality le_trace_other_allocation:
  i.inst_id <> aid ==>
  FLOOKUP (visit_roots (gen_step i s R) visit).re_counts aid =
    FLOOKUP R.re_counts aid /\
  FLOOKUP (visit_roots (gen_step i s R) visit).re_sites (aid,n) =
    FLOOKUP R.re_sites (aid,n)
Proof
  strip_tac >> PairCases_on `visit` >>
  simp[visit_roots_def, entry_roots_def, COND_RAND] >>
  CASE_TAC >> simp[] >>
  Cases_on `dyn_alloc_site i s` >>
  simp[gen_step_def, FLOOKUP_UPDATE, pairTheory.PAIR_EQ, EQ_SYM_EQ]
QED

Theorem le_roots_at_allocation_unchanged:
  k <= j /\ j < LENGTH vs /\
  (!m. k <= m /\ m < j ==> (FST (SND (SND (EL m vs)))).inst_id <> aid) ==>
  FLOOKUP (roots_at vs j).re_counts aid = FLOOKUP (roots_at vs k).re_counts aid /\
  FLOOKUP (roots_at vs j).re_sites (aid,n) = FLOOKUP (roots_at vs k).re_sites (aid,n)
Proof
  Induct_on `j` >> simp[] >> strip_tac >>
  Cases_on `k = SUC j` >> simp[] >>
  `k <= j /\ j < LENGTH vs` by decide_tac >>
  `!m. k <= m /\ m < j ==> (FST (SND (SND (EL m vs)))).inst_id <> aid` by
    (gen_tac >> strip_tac >> qpat_x_assum `!m. _ <= m /\ m < SUC j ==> _` irule >> decide_tac) >>
  qpat_x_assum `k <= j /\ _ ==> _` drule_all >> strip_tac >>
  `(FST (SND (SND (EL j vs)))).inst_id <> aid` by simp[] >>
  qabbrev_tac `prev = EL j vs` >> PairCases_on `prev` >>
  gvs[markerTheory.Abbrev_def] >>
  mp_tac (Q.INST [`k` |-> `j`, `e` |-> `(prev0,prev1,prev2)`,
    `fn` |-> `prev3`, `i` |-> `prev4`, `s` |-> `prev5`,
    `visit` |-> `EL (SUC j) vs`] le_trace_roots_next) >>
  impl_tac >- (simp[] >> decide_tac) >>
  disch_then SUBST1_TAC >>
  simp[le_trace_other_allocation]
QED

Triviality le_trace_entry_roots:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK p ==>
  visit_roots R (e,fn,i,p with vs_inst_idx := phi_prefix_length bb.bb_instructions) =
    entry_roots fn p R
Proof
  strip_tac >>
  `p.vs_current_bb = s.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  simp[visit_roots_def, block_entry_visit_def, entry_roots_def]
QED

Theorem le_occ_prefix_root_indices[local]:
  !C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
  !fuel vs.
    wf_function fn /\ fn_entry_state fn s0 /\
    vs = frame_visits [] (trace_function fuel C fn s0) /\
    aligned_visits fn vs (le_occ_visits es ++ [(i,s)]) ==>
    roots_at vs (LENGTH (le_occ_visits es)) =
      FOLDL (le_occ_root_step fn) empty_roots es
Proof
  ho_match_mp_tac le_occ_prefix_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  PURE_REWRITE_TAC[le_occ_visits_append, le_occ_visits_def, APPEND] >>
  REWRITE_TAC[aligned_visits_snoc] >>
  simp[GSYM ADD1] >>
  strip_tac
  >- (gvs[roots_at_def, le_occ_root_step_def] >>
      irule le_trace_entry_roots >> metis_tac[])
  >> `roots_at vs (LENGTH (le_occ_visits es)) =
        FOLDL (le_occ_root_step fn) empty_roots es` by
       (qpat_x_assum `!fuel vs. _ ==> _` (qspecl_then [`fuel`,`vs`] mp_tac) >>
        simp[aligned_visits_snoc] >> metis_tac[])
  >> drule_all le_trace_roots_next
  >> simp[FOLDL_APPEND, le_occ_root_step_def, GSYM ADD1]
  >- (drule_all le_frame_visits_execution >> strip_tac >>
      qpat_x_assum `!j. _ < LENGTH vs ==> _`
        (qspec_then `LENGTH (le_occ_visits es)` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      strip_tac >> gvs[visit_roots_def])
  >> strip_tac >>
  irule le_trace_entry_roots >> metis_tac[]
QED

Theorem le_occ_prefix_roots_at:
  le_occ_prefix C fn s0 es i s /\ wf_function fn /\ fn_entry_state fn s0 /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ vs = prefix ++ suffix /\
  LIST_REL (\(i,u) (e,g,j,t). g = fn /\ i = j /\ u = t)
    (le_occ_visits es ++ [(i,s)]) prefix ==>
  roots_at vs (LENGTH (le_occ_visits es)) =
    FOLDL (le_occ_root_step fn) empty_roots es
Proof
  strip_tac >> irule le_occ_prefix_root_indices >>
  metis_tac[frame_history_trace_prefix_index]
QED

Theorem le_occ_prefix_roots_at_in_history:
  le_occ_prefix C fn s0 es i s /\ wf_function fn /\ fn_entry_state fn s0 /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ vs = prefix ++ suffix /\
  LIST_REL (\(j,u) (e,g,k,t). g = fn /\ j = k /\ u = t)
    ((le_occ_visits es ++ [(i,s)]) ++ rest) prefix ==>
  LENGTH (le_occ_visits es) < LENGTH vs /\
  (?e. EL (LENGTH (le_occ_visits es)) vs = (e,fn,i,s)) /\
  roots_at vs (LENGTH (le_occ_visits es)) =
    FOLDL (le_occ_root_step fn) empty_roots es
Proof
  strip_tac >>
  `aligned_visits fn vs (le_occ_visits es ++ [(i,s)])` by
    (gen_tac >> strip_tac >>
     `k < LENGTH ((le_occ_visits es ++ [(i,s)]) ++ rest)` by
       (fs[] >> decide_tac) >>
     drule_all frame_history_trace_prefix_index >> simp[EL_APPEND1]) >>
  `LENGTH (le_occ_visits es) < LENGTH vs /\
   ?e. EL (LENGTH (le_occ_visits es)) vs = (e,fn,i,s)` by
    fs[aligned_visits_snoc] >>
  simp[] >> irule le_occ_prefix_root_indices >> metis_tac[]
QED

Theorem le_frame_visits_active[local]:
  wf_function fn /\ fn_entry_state fn s0 /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\
  j < LENGTH vs /\ EL j vs = (e,fn,i,s) ==>
  active_inst fn i s
Proof
  strip_tac >> drule_all le_frame_visits_execution >> strip_tac >>
  first_x_assum drule >> simp[active_inst_def] >>
  metis_tac[lookup_block_MEM, lookup_block_label]
QED

Theorem le_visit_root_entry[local]:
  enters_block fn s u ==>
  ?bb t. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         eval_phis s bb.bb_instructions = OK t /\
         u = (t with vs_inst_idx := phi_prefix_length bb.bb_instructions) /\
         !R e i. visit_roots R (e,fn,i,u) = entry_roots fn t R
Proof
  rw[enters_block_def] >> metis_tac[le_trace_entry_roots]
QED

Theorem le_frame_visits_occurrence:
  wf_function fn /\ fn_entry_state fn s0 /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\
  (!j e i s. j < LENGTH vs /\ EL j vs = (e,fn,i,s) ==> P (roots_at vs j) i s) ==>
  !k e i s. k < LENGTH vs /\ EL k vs = (e,fn,i,s) ==>
  ?es. le_occ_prefix C fn s0 es i s /\
       roots_at vs k = FOLDL (le_occ_root_step fn) empty_roots es /\
       le_occ_roots_ok P fn empty_roots es
Proof
  strip_tac >> drule_all le_frame_visits_execution >> strip_tac >>
  Induct
  >- (rpt gen_tac >> strip_tac >>
      `vs <> []` by (Cases_on `vs` >> gvs[]) >>
      `enters_block fn s0 s` by
        (qpat_x_assum `vs <> [] ==> _` drule >> simp[]) >>
      drule le_visit_root_entry >> strip_tac >>
      `active_inst fn i s` by metis_tac[le_frame_visits_active] >>
      qexists_tac `[PhiOcc bb s0 t]` >>
      qpat_x_assum `s = (_ with vs_inst_idx := _)` SUBST_ALL_TAC >>
      conj_tac >- (irule (cj 1 le_occ_prefix_rules) >> simp[]) >>
      simp[roots_at_def, le_occ_root_step_def, le_occ_roots_ok_def]) >>
  rpt gen_tac >> strip_tac >>
  `k < LENGTH vs` by decide_tac >>
  qpat_x_assum `!j. _ < LENGTH vs ==> _`
    (qspec_then `k` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> rename1 `EL k vs = (prev_e,fn,prev_i,u)` >>
  qpat_x_assum `!e i s. _ ==> ?es. _`
    (qspecl_then [`prev_e`,`prev_i`,`u`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  strip_tac >>
  `P (FOLDL (le_occ_root_step fn) empty_roots es) prev_i u` by metis_tac[] >>
  `FOLDL visit_step empty_roots (TAKE (SUC k) vs) =
   gen_step prev_i u (roots_at vs k)` by
    (ONCE_REWRITE_TAC [roots_at_def] >> simp[TAKE_SUC, FOLDL_APPEND, visit_step_def]) >>
  `active_inst fn i s` by metis_tac[le_frame_visits_active] >>
  qpat_x_assum `SUC k < LENGTH vs ==> _` drule >> strip_tac >> gvs[]
  >- (
    qexists_tac `es ++ [StepOcc bb u.vs_inst_idx k' u t]` >>
    conj_tac >- (irule (cj 2 le_occ_prefix_rules) >> metis_tac[]) >>
    simp[roots_at_def, visit_roots_def, FOLDL_APPEND,
         le_occ_root_step_def, le_occ_roots_ok_append, le_occ_roots_ok_def]) >>
  drule le_visit_root_entry >> strip_tac >>
  qpat_x_assum `s = (_ with vs_inst_idx := _)` SUBST_ALL_TAC >>
  qexists_tac `es ++ [StepOcc bb u.vs_inst_idx k' u t; PhiOcc bb' t t']` >>
  conj_tac >- (irule (cj 3 le_occ_prefix_rules) >> metis_tac[]) >>
  simp[roots_at_def, FOLDL_APPEND, le_occ_root_step_def,
       le_occ_roots_ok_append, le_occ_roots_ok_def]
QED
