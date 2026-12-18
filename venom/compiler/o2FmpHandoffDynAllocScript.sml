Theory o2FmpHandoffDynAlloc
Ancestors
  o2FmpHandoffDynBlock o2FmpHandoffDynTransfer o2FmpHandoffDynRoots
  o2FmpHandoffDynTrace o2FmpHandoffDynMap o2FmpHandoffDynSep
  o2FmpHandoffFrame o2FmpHandoffOrdinary o2FmpSplice o2FmpSourceSites
  o2FmpLoweringHandoffDefs fmpStageDallocaLiveCover fmpStageReclaimSound
  dftGasFromListTraceDefs contextActiveInstProps contextCodegenRel
  o1FrameLockstep memLocDefs ptrDiscipline venomInst venomState venomWf venomExecSemantics venomExecProps
  finite_map arithmetic rich_list list

Triviality fmp_dyn_visit_target:
  fmp_dyn_visit fr D pt visit ==>
  FST (SND visit) = fr.hfr_fn' /\
  (SND (SND (SND visit))).vs_current_bb = pt.fdp_target.vs_current_bb
Proof
  PairCases_on `visit` >> simp[fmp_dyn_visit_def]
QED

Theorem fmp_dyn_dalloca_prefix_roots:
  a + 3 < LENGTH vs /\
  (!j. j < 4 ==> fmp_dyn_visit fr D pt (EL (a + j) vs) /\
    (SND (SND (SND (EL (a + j) vs)))).vs_inst_idx = pt.fdp_target.vs_inst_idx + j) /\
  (!j. j < 3 ==> ?out.
    MEM (FST (SND (SND (EL (a + j) vs)))).inst_opcode [ADD;NOT;AND] /\
    (FST (SND (SND (EL (a + j) vs)))).inst_outputs = [out] /\
    ~MEM out (fn_ir_vars fr.hfr_fn)) ==>
  !j. j < 4 ==>
    (o2FmpLoweringHandoffDefs$roots_at vs (a + j)).re_sites = (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites /\
    (o2FmpLoweringHandoffDefs$roots_at vs (a + j)).re_counts = (o2FmpLoweringHandoffDefs$roots_at vs a).re_counts /\
    !v. MEM v (fn_ir_vars fr.hfr_fn) ==>
      FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs (a + j)).re_vars v =
      FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs a).re_vars v
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  Induct >> simp[] >> strip_tac >>
  `j < 3 /\ SUC j < 4 /\ SUC (a + j) < LENGTH vs /\ a + SUC j = SUC (a + j)` by decide_tac >>
  qpat_assum `!j. j < 4 ==> fmp_dyn_visit _ _ _ _ /\ _` (qspec_then `j` mp_tac) >>
  impl_tac >- decide_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!j. j < 4 ==> fmp_dyn_visit _ _ _ _ /\ _` (qspec_then `SUC j` mp_tac) >>
  impl_tac >- decide_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!j. j < 3 ==> ?out. _` (qspec_then `j` mp_tac) >>
  impl_tac >- decide_tac >> disch_then (qx_choose_then `out` strip_assume_tac) >>
  `o2FmpLoweringHandoffDefs$roots_at vs (SUC (a + j)) =
     o2FmpLoweringHandoffDefs$gen_step (FST (SND (SND (EL (a + j) vs))))
       (SND (SND (SND (EL (a + j) vs)))) (o2FmpLoweringHandoffDefs$roots_at vs (a + j))` by
    (mp_tac (Q.INST [`k` |-> `a + j`] fmp_dyn_visited_roots_step) >>
     impl_tac >-
       (qpat_assum `a + SUC j = SUC (a + j)` (fn th => RULE_ASSUM_TAC (ONCE_REWRITE_RULE [th])) >>
        qpat_assum `fmp_dyn_visit fr D pt (EL (a + j) vs)`
          (strip_assume_tac o MATCH_MP fmp_dyn_visit_target) >>
        qpat_assum `fmp_dyn_visit fr D pt (EL (SUC (a + j)) vs)`
          (strip_assume_tac o MATCH_MP fmp_dyn_visit_target) >>
        fs[MEM] >> decide_tac) >> simp[]) >>
  `o2FmpLoweringHandoffDefs$dyn_alloc_site (FST (SND (SND (EL (a + j) vs))))
     (SND (SND (SND (EL (a + j) vs)))) = NONE` by
    fs[MEM, o2FmpLoweringHandoffDefsTheory.dyn_alloc_site_def] >>
  qpat_assum `a + SUC j = SUC (a + j)` SUBST1_TAC >>
  qpat_assum `o2FmpLoweringHandoffDefs$roots_at vs (SUC (a + j)) = _` SUBST1_TAC >>
  simp[o2FmpLoweringHandoffDefsTheory.gen_step_def, FLOOKUP_set_prov] >>
  rpt strip_tac >> `v <> out` by metis_tac[] >> simp[]
QED

Triviality fmp_dyn_dalloca_post_roots:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  fmp_dyn_generation_map fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) rmap /\
  FDOM rmap = FDOM (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites /\ a < LENGTH vs /\
  next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
  next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
  pt.fdp_inst.inst_opcode = DALLOCA /\ pt.fdp_inst.inst_outputs = [out] /\
  next.fdp_prov = pt.fdp_prov |+ (out,(w2n pt.fdp_source.vs_fmp,z)) /\
  next.fdp_sites = (if z = 0 then pt.fdp_sites else
    pt.fdp_sites |+ ((w2n pt.fdp_source.vs_fmp,z),(c,pt.fdp_inst.inst_id))) /\
  R1.re_sites = (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites /\
  R1.re_counts = (o2FmpLoweringHandoffDefs$roots_at vs a).re_counts /\
  (!v. MEM v (fn_ir_vars fr.hfr_fn) ==>
     FLOOKUP R1.re_vars v = FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs a).re_vars v) /\
  out <> fr.hfr_runner /\ bump.inst_outputs = [out;fr.hfr_runner] /\
  o2FmpLoweringHandoffDefs$dyn_alloc_site bump t = SOME (c,z) /\
  g = (bump.inst_id,SUC (option_CASE (FLOOKUP R1.re_counts bump.inst_id) 0 I)) /\
  R' = o2FmpLoweringHandoffDefs$gen_step bump t R1 /\
  rmap' = rmap |+ (g,(w2n pt.fdp_source.vs_fmp,z)) ==>
  fmp_dyn_generation_map fr next R' rmap' /\ rmap SUBMAP rmap' /\
  FDOM rmap' = FDOM R'.re_sites /\
  (!gen. gen IN FDOM (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites /\
    fmp_dyn_live_generation fr next R' gen ==>
    fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) gen)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule fmp_dyn_point_active >> strip_tac >>
  drule fmp_handoff_pre_reachable >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?seed stk. _` (qx_choosel_then [`seed`,`stk`] strip_assume_tac) >>
  `source_frame_sites (w2n fr.hfr_raw_fmp) fr.hfr_stack fr.hfr_params pt.fdp_prov fr.hfr_fn
    (fmp_handoff_align pt.fdp_source pt.fdp_target)` by
    metis_tac[source_frame_sites_stack_gas] >>
  `fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack <= w2n pt.fdp_source.vs_fmp` by
    (drule source_frame_sites_bounds >> simp[fmp_handoff_align_def]) >>
  `!v. MEM v (fmp_dyn_live fr next) /\ v <> out ==> MEM v (fmp_dyn_live fr pt)` by
    (rpt strip_tac >> irule fmp_dyn_live_back >> simp[] >> metis_tac[]) >>
  `!aid n site. FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites (aid,n) = SOME site ==>
    n <= option_CASE (FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs a).re_counts aid) 0 I` by
    simp[fmp_dyn_roots_at_site_count] >>
  `~(g IN FDOM (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites)` by
    (strip_tac >>
     `?site. FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites g = SOME site` by
       metis_tac[FLOOKUP_DEF, optionTheory.NOT_NONE_SOME] >>
     gvs[] >> res_tac >> fs[]) >>
  conj_tac
  >- (mp_tac (Q.INST [`R` |-> `o2FmpLoweringHandoffDefs$roots_at vs a`, `gen` |-> `g`]
        fmp_dyn_bump_preserves_map) >> simp[] >> metis_tac[fmp_dyn_live_ir_vars]) >>
  conj_tac >-
    (qpat_x_assum `rmap' = _` SUBST_ALL_TAC >>
     irule SUBMAP_FUPDATE_EXTENDED >> metis_tac[]) >>
  conj_tac >- simp[o2FmpLoweringHandoffDefsTheory.gen_step_def] >>
  rpt strip_tac >>
  `gen <> g` by metis_tac[] >>
  `fmp_dyn_live_generation fr pt R1 gen` by
    (mp_tac (Q.INST [`R` |-> `R1`] fmp_dyn_bump_live_back) >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`R'` |-> `R1`, `next` |-> `pt`, `R` |-> `o2FmpLoweringHandoffDefs$roots_at vs a`]
    fmp_dyn_live_generations_cong) >> simp[]
QED

Theorem fmp_dyn_mapped_suffix_dalloca_expansion:
  a + 4 < LENGTH vs /\ SND (SND (SND (EL a vs))) = pt.fdp_target /\
  (!j. j < 4 ==> fmp_dyn_visit fr D pt (EL (a + j) vs) /\
    (SND (SND (SND (EL (a + j) vs)))).vs_inst_idx = pt.fdp_target.vs_inst_idx + j) /\
  (!j. j < 3 ==> ?out.
    MEM (FST (SND (SND (EL (a + j) vs)))).inst_opcode [ADD;NOT;AND] /\
    (FST (SND (SND (EL (a + j) vs)))).inst_outputs = [out] /\
    ~MEM out (fn_ir_vars fr.hfr_fn)) /\
  (SND (SND (SND (EL (a + 4) vs)))) = next.fdp_target /\
  FST (SND (EL (a + 4) vs)) = fr.hfr_fn' /\
  next.fdp_target.vs_inst_idx = pt.fdp_target.vs_inst_idx + 4 /\
  next.fdp_target.vs_current_bb = pt.fdp_target.vs_current_bb /\
  bump = FST (SND (SND (EL (a + 3) vs))) /\ bump.inst_opcode = BUMP /\
  t = SND (SND (SND (EL (a + 3) vs))) /\
  o2FmpLoweringHandoffDefs$dyn_alloc_site bump t = SOME (c,z) /\
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  fmp_dyn_generation_map fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) rmap /\
  FDOM rmap = FDOM (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites /\
  next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
  next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
  pt.fdp_inst.inst_opcode = DALLOCA /\ pt.fdp_inst.inst_outputs = [out] /\
  next.fdp_prov = pt.fdp_prov |+ (out,(w2n pt.fdp_source.vs_fmp,z)) /\
  next.fdp_sites = (if z = 0 then pt.fdp_sites else
    pt.fdp_sites |+ ((w2n pt.fdp_source.vs_fmp,z),(c,pt.fdp_inst.inst_id))) /\
  out <> fr.hfr_runner /\ bump.inst_outputs = [out;fr.hfr_runner] /\
  (!rmap'. fmp_dyn_generation_map fr next (o2FmpLoweringHandoffDefs$roots_at vs (a + 4)) rmap' /\
    FDOM rmap' = FDOM (o2FmpLoweringHandoffDefs$roots_at vs (a + 4)).re_sites ==>
    fmp_dyn_mapped_suffix fr D vs (a + 4) next rmap') ==>
  fmp_dyn_mapped_suffix fr D vs a pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `a + 3 < LENGTH vs` by decide_tac >>
  mp_tac fmp_dyn_dalloca_prefix_roots >> impl_tac >- simp[] >> strip_tac >>
  `a + 4 = SUC (a + 3)` by decide_tac >>
  `fmp_dyn_visit fr D pt (EL (a + 3) vs) /\
   t.vs_inst_idx = pt.fdp_target.vs_inst_idx + 3` by
    (qpat_assum `!j. j < 4 ==> fmp_dyn_visit _ _ _ _ /\ _` (qspec_then `3` mp_tac) >> simp[]) >>
  `o2FmpLoweringHandoffDefs$roots_at vs (a + 4) =
    o2FmpLoweringHandoffDefs$gen_step bump t (o2FmpLoweringHandoffDefs$roots_at vs (a + 3))` by
    (mp_tac (Q.INST [`k` |-> `a + 3`] fmp_dyn_visited_roots_step) >>
     qpat_assum `a + 4 = SUC (a + 3)` (SUBST1_TAC o SYM) >>
     impl_tac >-
       (qpat_assum `bump = _` (SUBST1_TAC o SYM) >>
        qpat_assum `t = _` (SUBST1_TAC o SYM) >>
        qpat_assum `fmp_dyn_visit fr D pt (EL (a + 3) vs)`
          (strip_assume_tac o MATCH_MP fmp_dyn_visit_target) >>
        simp[] >> decide_tac) >>
     simp[]) >>
  qabbrev_tac `g = (bump.inst_id,SUC (option_CASE
    (FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs (a + 3)).re_counts bump.inst_id) 0 I))` >>
  qabbrev_tac `mapp = rmap |+ (g,(w2n pt.fdp_source.vs_fmp,z))` >>
  `fmp_dyn_generation_map fr next (o2FmpLoweringHandoffDefs$roots_at vs (a + 4)) mapp /\
    rmap SUBMAP mapp /\ FDOM mapp = FDOM (o2FmpLoweringHandoffDefs$roots_at vs (a + 4)).re_sites /\
    (!gen. gen IN FDOM (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites /\
      fmp_dyn_live_generation fr next (o2FmpLoweringHandoffDefs$roots_at vs (a + 4)) gen ==>
      fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) gen)` by
    (mp_tac (Q.INST [`R1` |-> `o2FmpLoweringHandoffDefs$roots_at vs (a + 3)`,
       `rmap'` |-> `mapp`, `R'` |-> `o2FmpLoweringHandoffDefs$roots_at vs (a + 4)`] fmp_dyn_dalloca_post_roots) >>
     simp[Abbr `mapp`, Abbr `g`] >> metis_tac[DECIDE ``3 < 4:num``, LESS_IMP_LESS_OR_EQ]) >>
  `fmp_dyn_mapped_suffix fr D vs (a + 4) next mapp` by
    (qpat_assum `!rmap'. _` (qspec_then `mapp` mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`k` |-> `a`, `j` |-> `a + 4`, `rmap1` |-> `mapp`,
    `next` |-> `next`] fmp_dyn_mapped_suffix_prepend) >>
  impl_tac >- (
  rpt conj_tac
  >- decide_tac
  >- simp[]
  >- (qpat_assum `fmp_dyn_mapped_suffix fr D vs (a + 4) next mapp` ACCEPT_TAC) >>
  gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `!gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs (a + 4) gen /\
    FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites gen = SOME (c,z) ==>
    fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) gen` by
    (rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
     rename1 `FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites gen = SOME (c0,z0)` >>
     mp_tac (Q.INST [`k` |-> `a`, `j` |-> `a + 4`, `c` |-> `c0`, `z` |-> `z0`]
       fmp_dyn_demanded_between) >>
     simp[fmp_dyn_roots_at_site_mono] >> metis_tac[]) >>
  `!m gen r. a <= m /\ m < a + 4 /\ m < LENGTH vs ==>
    ~o2FmpLoweringHandoffDefs$gen_access (o2FmpLoweringHandoffDefs$roots_at vs m) (EL m vs) gen r` by
    (rpt strip_tac >>
     qabbrev_tac `j = m - a` >> `m = a + j /\ j < 4` by (simp[Abbr `j`] >> decide_tac) >>
     `MEM (FST (SND (SND (EL m vs)))).inst_opcode [ADD;NOT;AND;BUMP]` by
       (qpat_assum `m = _` SUBST1_TAC >> Cases_on `j = 3`
        >- (qpat_assum `j = 3` SUBST1_TAC >>
            qpat_assum `bump = _` (SUBST1_TAC o SYM) >> simp[]) >>
        `j < 3` by decide_tac >>
        qpat_assum `!j. j < 3 ==> ?out. _` (qspec_then `j` mp_tac) >>
        impl_tac >- simp[] >>
        PURE_REWRITE_TAC [MEM] >> metis_tac[]) >>
     qabbrev_tac `visit = EL m vs` >> PairCases_on `visit` >>
     qpat_x_assum `Abbrev (_ = EL m vs)`
       (SUBST_ALL_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_x_assum `MEM _ [ADD;NOT;AND;BUMP]`
       (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
     qpat_x_assum `o2FmpLoweringHandoffDefs$gen_access _ _ _ r` mp_tac >>
     Cases_on `r` >>
     simp[o2FmpLoweringHandoffDefsTheory.gen_access_def, mem_read_ops_def, mem_write_ops_def]) >>
  reverse conj_tac
  >- (rpt strip_tac >> drule (Q.INST [`j` |-> `a + 4`] fmp_dyn_demanded_split) >> metis_tac[]) >>
  rpt strip_tac >>
  qabbrev_tac `j = m - a` >> `m = a + j /\ j < 4` by (simp[Abbr `j`] >> decide_tac) >>
  `(o2FmpLoweringHandoffDefs$roots_at vs m).re_sites = (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites` by
    metis_tac[] >>
  `fmp_dyn_visit_map fr pt vs m a rmap'` by
    (irule (Q.INST [`j` |-> `a + 4`] fmp_dyn_quiet_visit_map) >>
     simp[] >> metis_tac[LESS_EQ_TRANS, SUBMAP_TRANS, fmp_dyn_generation_map_submap]) >>
  PURE_REWRITE_TAC [fmp_dyn_certified_visit_def] >> qexistsl_tac [`pt`,`a`] >>
  `fmp_dyn_visit fr D pt (EL m vs) /\
    (SND (SND (SND (EL m vs)))).vs_inst_idx = pt.fdp_target.vs_inst_idx + j` by metis_tac[] >>
  conj_tac >- (qpat_assum `fmp_dyn_visit fr D pt (EL m vs)` ACCEPT_TAC) >>
  conj_tac >- (qpat_assum `fmp_dyn_visit_map fr pt vs m a rmap'` ACCEPT_TAC) >>
  conj_tac
  >- (strip_tac >> `pt.fdp_target.vs_inst_idx = pt.fdp_target.vs_inst_idx + j` by metis_tac[] >>
      decide_tac) >>
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `j = 3` by
    (spose_not_then assume_tac >>
     `j < 3` by decide_tac >>
     qpat_assum `!j. j < 3 ==> ?out. _` (qspec_then `j` mp_tac) >>
     impl_tac >- simp[] >>
     qpat_assum `m = a + j` (SUBST1_TAC o SYM) >>
     qpat_assum `EL m vs = _` SUBST1_TAC >>
     simp[MEM]) >>
  `EL m vs = EL (a + 3) vs` by metis_tac[] >>
  `i = bump` by metis_tac[pairTheory.FST, pairTheory.SND] >>
  `FLOOKUP rmap' g = SOME (w2n pt.fdp_source.vs_fmp,z)` by
    metis_tac[SUBMAP_FLOOKUP_EQN, FLOOKUP_UPDATE] >>
  conj_tac >- (qpat_assum `pt.fdp_inst.inst_opcode = DALLOCA` ACCEPT_TAC) >>
  `t' = t` by metis_tac[pairTheory.SND] >>
  `z' = z` by metis_tac[pairTheory.SND, optionTheory.SOME_11] >>
  qpat_assum `m = a + j` SUBST1_TAC >>
  qpat_assum `j = 3` SUBST1_TAC >>
  qpat_assum `i = bump` SUBST1_TAC >>
  qpat_assum `z' = z` SUBST1_TAC >>
  qpat_assum `Abbrev (g = _)` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `FLOOKUP rmap' g = _` ACCEPT_TAC) >>
  simp[]
QED

Theorem fmp_dyn_mapped_suffix_restore:
  a < LENGTH vs /\ SND (SND (SND (EL a vs))) = cut.fdp_target /\
  FST (SND (EL a vs)) = fr.hfr_fn' /\
  cut.fdp_source = pt.fdp_source /\ cut.fdp_prov = pt.fdp_prov /\
  cut.fdp_sites SUBMAP pt.fdp_sites /\
  fmp_handoff_frame_pre fr cut.fdp_restored D cut.fdp_prefix cut.fdp_sites
    cut.fdp_lo cut.fdp_floor cut.fdp_prov cut.fdp_taint cut.fdp_inst
    (fmp_handoff_align cut.fdp_source cut.fdp_target) cut.fdp_target /\
  (a = k \/
   a = SUC k /\ (?d id v. EL k vs = (([],d,id),fr.hfr_fn',
       mk_inst id ASSIGN [Var v] [fr.hfr_runner],pt.fdp_target)) /\
   fmp_dyn_visit fr D pt (EL k vs) /\
   cut.fdp_target.vs_current_bb = pt.fdp_target.vs_current_bb /\
   pt.fdp_target.vs_inst_idx < cut.fdp_target.vs_inst_idx /\
   ~MEM fr.hfr_runner (fn_ir_vars fr.hfr_fn)) /\
  fmp_dyn_generation_map fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) rmap /\
  (!R. R = o2FmpLoweringHandoffDefs$roots_at vs a /\
    R.re_sites = (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites /\
    fmp_dyn_generation_map fr cut R rmap ==>
    fmp_dyn_mapped_suffix fr D vs a cut rmap) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `(o2FmpLoweringHandoffDefs$roots_at vs a).re_sites = (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites /\
    !v. MEM v (fn_ir_vars fr.hfr_fn) ==>
      FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs a).re_vars v =
      FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_vars v` by
    (Cases_on `a = k` >> simp[] >>
     qpat_x_assum `a = k \/ _` strip_assume_tac >> gvs[] >>
     mp_tac (Q.INST [`next` |-> `cut`] fmp_dyn_map_after_fresh_prefix) >>
     impl_tac >-
       (simp[mk_inst_def, o2FmpLoweringHandoffDefsTheory.dyn_alloc_site_def] >>
        qpat_assum `fmp_dyn_visit fr D pt (([],d,id),fr.hfr_fn',_,pt.fdp_target)`
          (ACCEPT_TAC o SIMP_RULE (srw_ss()) [mk_inst_def])) >>
     simp[]) >>
  `!g. fmp_dyn_live_generation fr cut (o2FmpLoweringHandoffDefs$roots_at vs a) g <=>
       fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) g` by
    metis_tac[fmp_dyn_live_generations_cong] >>
  `fmp_dyn_live fr cut = fmp_dyn_live fr pt` by simp[fmp_dyn_live_def] >>
  `!v. MEM v (fmp_dyn_live fr pt) ==>
      FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs a).re_vars v =
      FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_vars v` by
    metis_tac[fmp_dyn_live_ir_vars] >>
  `fmp_dyn_generation_map fr cut (o2FmpLoweringHandoffDefs$roots_at vs a) rmap` by
    (mp_tac (Q.INST [`R` |-> `o2FmpLoweringHandoffDefs$roots_at vs k`,
      `R'` |-> `o2FmpLoweringHandoffDefs$roots_at vs a`, `next` |-> `cut`]
       fmp_dyn_same_provenance_restrict) >>
     impl_tac >- (simp[] >> metis_tac[]) >>
     disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  `fmp_dyn_mapped_suffix fr D vs a cut rmap` by metis_tac[] >>
  qpat_x_assum `a = k \/ _` strip_assume_tac
  >- (qpat_x_assum `a = k` SUBST_ALL_TAC >> fs[fmp_dyn_mapped_suffix_def] >> metis_tac[]) >>
  qpat_x_assum `a = SUC k` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`a` |-> `k`, `ev` |-> `([],d,id)`, `next` |-> `cut`,
    `inst` |-> `mk_inst id ASSIGN [Var v] [fr.hfr_runner]`, `s` |-> `pt.fdp_target`]
    fmp_dyn_mapped_suffix_fresh) >>
  impl_tac >- simp[mk_inst_def, mem_read_ops_def, mem_write_ops_def] >>
  simp[]
QED
