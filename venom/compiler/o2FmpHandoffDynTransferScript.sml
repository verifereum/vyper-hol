Theory o2FmpHandoffDynTransfer
Ancestors
  o2FmpHandoffDynBounds o2FmpHandoffDynMap o2FmpHandoffDynRoots o2FmpHandoffDynSep
  o1FrameLockstep o2FmpLoweringHandoffDefs[qualified] o2FmpHandoffOrdinary o2FmpHandoffFrame o2FmpSourceSites
  contextCodegenRel fmpRestoreErasePlan ptrDiscipline venomWf venomInst venomState finite_map arithmetic list

Theorem fmp_dyn_point_active:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target ==>
  wf_function fr.hfr_fn /\ all_reachable fr.hfr_fn /\
  active_inst fr.hfr_fn pt.fdp_inst pt.fdp_source
Proof
  strip_tac >> drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  fs[fmp_handoff_align_def, active_inst_def] >> metis_tac[]
QED

Theorem fmp_dyn_access_live:
  wf_function fr.hfr_fn /\ all_reachable fr.hfr_fn /\
  active_inst fr.hfr_fn pt.fdp_inst pt.fdp_source /\
  o2FmpLoweringHandoffDefs$gen_access R (ev,fn,pt.fdp_inst,t) gen r ==>
  fmp_dyn_live_generation fr pt R gen
Proof
  Cases_on `r` >>
  simp[o2FmpLoweringHandoffDefsTheory.gen_access_def, fmp_dyn_live_generation_def] >>
  rpt strip_tac >> qexists_tac `v` >> simp[] >>
  irule fmp_dyn_operand_live >> simp[] >>
  metis_tac[fmp_dyn_mem_descriptor_operand, MEM]
QED

Theorem fmp_dyn_visit_map_prefix:
  a < LENGTH vs /\ SND (SND (SND (EL a vs))) = pt.fdp_target /\
  (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites = (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites /\
  fmp_dyn_generation_map fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) rmap /\
  (!m r gen. k <= m /\ m < j /\ m < LENGTH vs /\
    o2FmpLoweringHandoffDefs$gen_access (o2FmpLoweringHandoffDefs$roots_at vs m) (EL m vs) gen r ==>
    fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) gen) /\
  (!gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs j gen /\
    FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites gen = SOME (c,z) ==>
    fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) gen) ==>
  fmp_dyn_visit_map fr pt vs k a rmap
Proof
  strip_tac >> simp[fmp_dyn_visit_map_def] >>
  rpt gen_tac >> strip_tac >>
  drule (Q.INST [`j` |-> `j`] fmp_dyn_demanded_split) >> metis_tac[]
QED

Theorem fmp_dyn_kept_mapped:
  k < LENGTH vs /\ EL k vs = (ev,fn,pt.fdp_inst,pt.fdp_target) /\
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  fmp_dyn_generation_map fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) rmap /\
  (!gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs (SUC k) gen /\
    FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites gen = SOME (c,z) ==>
    fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) gen) ==>
  fmp_dyn_visit_map fr pt vs k k rmap
Proof
  strip_tac >>
  drule fmp_dyn_point_active >> strip_tac >>
  irule (Q.INST [`j` |-> `SUC k`] fmp_dyn_visit_map_prefix) >> simp[] >>
  rpt strip_tac >>
  `m = k` by decide_tac >>
  gvs[] >> metis_tac[fmp_dyn_access_live]
QED

Theorem fmp_dyn_kept_map_suc:
  SUC k < LENGTH vs /\
  EL k vs = (ev,fr.hfr_fn',pt.fdp_inst,pt.fdp_target) /\
  EL (SUC k) vs = (ev',fr.hfr_fn',inst',next.fdp_target) /\
  lookup_block pt.fdp_target.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  get_instruction bb pt.fdp_target.vs_inst_idx = SOME pt.fdp_inst /\
  pt.fdp_inst.inst_opcode <> PHI /\
  pt.fdp_target.vs_current_bb = next.fdp_target.vs_current_bb /\
  pt.fdp_target.vs_inst_idx < next.fdp_target.vs_inst_idx /\
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
  next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
  next.fdp_prov = step_prov fr.hfr_params pt.fdp_prov pt.fdp_inst post /\
  next.fdp_sites = pt.fdp_sites /\ pt.fdp_inst.inst_opcode <> SETFMP /\
  o2FmpLoweringHandoffDefs$dyn_alloc_site pt.fdp_inst pt.fdp_target = NONE /\
  fmp_dyn_generation_map fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) rmap ==>
  fmp_dyn_generation_map fr next (o2FmpLoweringHandoffDefs$roots_at vs (SUC k)) rmap /\
  !gen. fmp_dyn_live_generation fr next (o2FmpLoweringHandoffDefs$roots_at vs (SUC k)) gen ==>
        fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) gen
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_dyn_roots_at_in_block >> strip_tac >>
  drule fmp_dyn_point_active >> strip_tac >>
  simp[] >> conj_tac
  >- (irule fmp_dyn_kept_preserves_map >> metis_tac[]) >>
  rpt strip_tac >> irule fmp_dyn_kept_live_generation >> metis_tac[]
QED

Theorem fmp_dyn_demanded_between:
  k <= j /\
  (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites SUBMAP
    (o2FmpLoweringHandoffDefs$roots_at vs j).re_sites /\
  (!gen. fmp_dyn_live_generation fr next (o2FmpLoweringHandoffDefs$roots_at vs j) gen /\
         gen IN FDOM (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites ==>
         fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) gen) /\
  (!gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs j gen /\
    FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs j).re_sites gen = SOME (c,z) ==>
    fmp_dyn_live_generation fr next (o2FmpLoweringHandoffDefs$roots_at vs j) gen) /\
  o2FmpLoweringHandoffDefs$gen_demanded vs j gen /\
  FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites gen = SOME (c,z) ==>
  fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) gen
Proof
  simp[SUBMAP_FLOOKUP_EQN] >> strip_tac >>
  first_x_assum (qspecl_then [`gen`,`(c,z)`] mp_tac) >> simp[] >>
  metis_tac[FLOOKUP_DEF, optionTheory.NOT_NONE_SOME]
QED

Definition fmp_dyn_certified_visit_def:
  fmp_dyn_certified_visit fr D vs k rmap <=>
    ?pt a.
      fmp_dyn_visit fr D pt (EL k vs) /\ fmp_dyn_visit_map fr pt vs k a rmap /\
      (pt.fdp_target = SND (SND (SND (EL k vs))) ==> a = k) /\
      !event i t c z.
        EL k vs = (event,fr.hfr_fn',i,t) /\ i.inst_opcode = BUMP /\
        o2FmpLoweringHandoffDefs$dyn_alloc_site i t = SOME (c,z) ==>
        pt.fdp_inst.inst_opcode = DALLOCA /\
        FLOOKUP rmap
          (i.inst_id, SUC (option_CASE
             (FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_counts i.inst_id) 0 I)) =
          SOME (w2n pt.fdp_source.vs_fmp,z)
End

Definition fmp_dyn_mapped_suffix_def:
  fmp_dyn_mapped_suffix fr D vs k pt rmap <=>
    ?rmap'.
      rmap SUBMAP rmap' /\
      (!m. k <= m /\ m < LENGTH vs ==> fmp_dyn_certified_visit fr D vs m rmap') /\
      (!gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs k gen /\
        FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites gen = SOME (c,z) ==>
        fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) gen)
End

Theorem fmp_dyn_mapped_suffix_end:
  LENGTH vs <= k ==> fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  strip_tac >> simp[fmp_dyn_mapped_suffix_def] >>
  qexists_tac `rmap` >> simp[o2FmpLoweringHandoffDefsTheory.gen_demanded_def] >>
  metis_tac[NOT_LESS_EQUAL, LESS_EQ_TRANS, LESS_IMP_LESS_OR_EQ]
QED

Theorem fmp_dyn_mapped_suffix_prepend:
  k <= j /\ rmap SUBMAP rmap1 /\
  fmp_dyn_mapped_suffix fr D vs j next rmap1 /\
  (!rmap'.
    rmap1 SUBMAP rmap' /\
    (!gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs j gen /\
      FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs j).re_sites gen = SOME (c,z) ==>
      fmp_dyn_live_generation fr next (o2FmpLoweringHandoffDefs$roots_at vs j) gen) ==>
    (!m. k <= m /\ m < j /\ m < LENGTH vs ==> fmp_dyn_certified_visit fr D vs m rmap') /\
    (!gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs k gen /\
      FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites gen = SOME (c,z) ==>
      fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) gen)) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  simp[fmp_dyn_mapped_suffix_def] >>
  DISCH_THEN (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 (qx_choose_then `rmap'` strip_assume_tac) assume_tac))) >>
  qexists_tac `rmap'` >> conj_tac >- metis_tac[SUBMAP_TRANS] >>
  qpat_x_assum `!rmap'. _` (qspec_then `rmap'` mp_tac) >> simp[] >>
  strip_tac >> simp[] >>
  rpt strip_tac >> Cases_on `j <= m` >> fs[] >> metis_tac[NOT_LESS_EQUAL]
QED

Theorem fmp_dyn_mapped_suffix_kept:
  k < LENGTH vs /\ EL k vs = (ev,fr.hfr_fn',pt.fdp_inst,pt.fdp_target) /\
  pt.fdp_inst.inst_opcode <> BUMP /\ fmp_dyn_visit fr D pt (EL k vs) /\
  fmp_dyn_generation_map fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) rmap /\
  fmp_dyn_mapped_suffix fr D vs (SUC k) next rmap /\
  ((!gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs (SUC k) gen /\
      FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs (SUC k)).re_sites gen = SOME (c,z) ==>
      fmp_dyn_live_generation fr next (o2FmpLoweringHandoffDefs$roots_at vs (SUC k)) gen) ==>
   !gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs (SUC k) gen /\
      FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites gen = SOME (c,z) ==>
      fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) gen) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  irule (Q.INST [`j` |-> `SUC k`, `rmap1` |-> `rmap`] fmp_dyn_mapped_suffix_prepend) >>
  simp[] >> qexists_tac `next` >> simp[] >>
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target` by
    (PairCases_on `ev` >> gvs[fmp_dyn_visit_def]) >>
  `fmp_dyn_visit_map fr pt vs k k rmap` by
    (irule fmp_dyn_kept_mapped >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> `m = k` by decide_tac >> simp[fmp_dyn_certified_visit_def] >>
      qexistsl_tac [`pt`, `k`] >> simp[] >> metis_tac[fmp_dyn_visit_map_submap]) >>
  fs[fmp_dyn_visit_map_def] >> metis_tac[]
QED

Theorem fmp_dyn_certified_trace_separates:
  (!k. k < LENGTH vs ==> fmp_dyn_certified_visit fr D vs k rmap) ==>
  o2FmpLoweringHandoffDefs$dyn_sep vs
Proof
  PURE_REWRITE_TAC [o2FmpLoweringHandoffDefsTheory.dyn_sep_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  first_x_assum drule >> PURE_REWRITE_TAC [fmp_dyn_certified_visit_def] >>
  DISCH_THEN (qx_choosel_then [`pt`,`a`] strip_assume_tac) >> conj_tac
  >- (rpt strip_tac >> irule fmp_handoff_dyn_bounds >> metis_tac[]) >>
  rpt strip_tac >> irule fmp_handoff_dyn_disjoint >> metis_tac[]
QED

Theorem fmp_dyn_live_after_erased_restore:
  lookup_block pt.fdp_source.vs_current_bb fr.hfr_fn.fn_blocks = SOME bb /\
  get_instruction bb pt.fdp_source.vs_inst_idx = SOME pt.fdp_inst /\
  pt.fdp_inst.inst_opcode = SETFMP /\
  next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
  next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx ==>
  fmp_dyn_live fr next = fmp_dyn_live fr pt
Proof
  simp[fmp_dyn_live_def, get_instruction_def, AllCaseEqs()] >>
  metis_tac[fmp_erased_index_suc, ADD_CLAUSES]
QED

Theorem fmp_dyn_same_provenance_restrict:
  fmp_dyn_generation_map fr pt R rmap /\
  fmp_handoff_frame_pre fr next.fdp_restored D next.fdp_prefix next.fdp_sites
    next.fdp_lo next.fdp_floor next.fdp_prov next.fdp_taint next.fdp_inst
    (fmp_handoff_align next.fdp_source next.fdp_target) next.fdp_target /\
  R'.re_sites = R.re_sites /\ next.fdp_sites SUBMAP pt.fdp_sites /\
  next.fdp_prov = pt.fdp_prov /\
  (!v. MEM v (fmp_dyn_live fr next) ==>
      MEM v (fmp_dyn_live fr pt) /\ FLOOKUP R'.re_vars v = FLOOKUP R.re_vars v) ==>
  fmp_dyn_generation_map fr next R' rmap /\
  !g. fmp_dyn_live_generation fr next R' g ==> fmp_dyn_live_generation fr pt R g
Proof
  strip_tac >> conj_tac
  >- (mp_tac fmp_dyn_generation_map_restrict >>
      impl_tac >- (simp[] >> rpt strip_tac >>
        `MEM v (fmp_dyn_live fr pt) /\ FLOOKUP R.re_vars v = SOME g` by metis_tac[] >>
        fs[fmp_dyn_generation_map_def, fmp_dyn_live_generation_def] >> metis_tac[]) >> simp[]) >>
  fs[fmp_dyn_live_generation_def] >> metis_tac[]
QED

Theorem fmp_dyn_erased_restore_preserves_map:
  fmp_dyn_generation_map fr pt R rmap /\
  fmp_handoff_frame_pre fr next.fdp_restored D next.fdp_prefix next.fdp_sites
    next.fdp_lo next.fdp_floor next.fdp_prov next.fdp_taint next.fdp_inst
    (fmp_handoff_align next.fdp_source next.fdp_target) next.fdp_target /\
  next.fdp_sites SUBMAP pt.fdp_sites /\
  lookup_block pt.fdp_source.vs_current_bb fr.hfr_fn.fn_blocks = SOME bb /\
  get_instruction bb pt.fdp_source.vs_inst_idx = SOME pt.fdp_inst /\
  pt.fdp_inst.inst_opcode = SETFMP /\ pt.fdp_inst.inst_outputs = [] /\
  next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
  next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
  next.fdp_prov = step_prov fr.hfr_params pt.fdp_prov pt.fdp_inst post ==>
  fmp_dyn_generation_map fr next R rmap /\
  !g. fmp_dyn_live_generation fr next R g <=> fmp_dyn_live_generation fr pt R g
Proof
  strip_tac >> drule_all fmp_dyn_live_after_erased_restore >> strip_tac >>
  `next.fdp_prov = pt.fdp_prov` by simp[step_prov_def, set_prov_def, DRESTRICT_UNIV] >>
  mp_tac (Q.INST [`R'` |-> `R`] fmp_dyn_same_provenance_restrict) >>
  simp[fmp_dyn_live_generation_def]
QED

Theorem fmp_dyn_quiet_visit_map:
  a < LENGTH vs /\ SND (SND (SND (EL a vs))) = pt.fdp_target /\
  (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites = (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites /\
  fmp_dyn_generation_map fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) rmap /\
  (!m gen r. k <= m /\ m < j /\ m < LENGTH vs ==>
    ~o2FmpLoweringHandoffDefs$gen_access (o2FmpLoweringHandoffDefs$roots_at vs m) (EL m vs) gen r) /\
  (!gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs j gen /\
    FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites gen = SOME (c,z) ==>
    fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) gen) ==>
  fmp_dyn_visit_map fr pt vs k a rmap
Proof
  strip_tac >> irule (Q.INST [`j` |-> `j`] fmp_dyn_visit_map_prefix) >>
  simp[] >> metis_tac[]
QED

Theorem fmp_dyn_mapped_suffix_fresh:
  SUC k < LENGTH vs /\
  EL k vs = (ev,fr.hfr_fn',inst,s) /\
  SND (SND (SND (EL a vs))) = pt.fdp_target /\ a < LENGTH vs /\
  (s = pt.fdp_target ==> a = k) /\
  fmp_dyn_visit fr D pt (EL k vs) /\ inst.inst_opcode <> BUMP /\
  mem_read_ops inst = NONE /\ mem_write_ops inst = NONE /\
  fmp_dyn_generation_map fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) rmap /\
  (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites = (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites /\
  (o2FmpLoweringHandoffDefs$roots_at vs (SUC k)).re_sites = (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites /\
  (!gen. fmp_dyn_live_generation fr next (o2FmpLoweringHandoffDefs$roots_at vs (SUC k)) gen ==>
    fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) gen /\
    fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs k) gen) /\
  fmp_dyn_mapped_suffix fr D vs (SUC k) next rmap ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  irule (Q.INST [`j` |-> `SUC k`, `rmap1` |-> `rmap`] fmp_dyn_mapped_suffix_prepend) >>
  simp[] >> qexists_tac `next` >> simp[] >>
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `!m gen r. k <= m /\ m < SUC k /\ m < LENGTH vs ==>
    ~o2FmpLoweringHandoffDefs$gen_access (o2FmpLoweringHandoffDefs$roots_at vs m) (EL m vs) gen r` by
    (rpt strip_tac >> `m = k` by decide_tac >> gvs[] >>
     metis_tac[fmp_dyn_no_gen_access]) >>
  `fmp_dyn_visit_map fr pt vs k a rmap'` by
    (irule (Q.INST [`j` |-> `SUC k`] fmp_dyn_quiet_visit_map) >>
     simp[] >> metis_tac[fmp_dyn_generation_map_submap]) >>
  conj_tac
  >- (rpt strip_tac >> `m = k` by decide_tac >>
      simp[fmp_dyn_certified_visit_def] >> qexistsl_tac [`pt`,`a`] >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> drule (Q.INST [`j` |-> `SUC k`] fmp_dyn_demanded_split) >>
  metis_tac[]
QED

Theorem fmp_dyn_visited_roots_step:
  SUC k < LENGTH vs /\
  fmp_dyn_visit fr D pt (EL k vs) /\
  FST (SND (EL (SUC k) vs)) = fr.hfr_fn' /\
  (FST (SND (SND (EL k vs)))).inst_opcode <> PHI /\
  (SND (SND (SND (EL k vs)))).vs_current_bb =
    (SND (SND (SND (EL (SUC k) vs)))).vs_current_bb /\
  (SND (SND (SND (EL k vs)))).vs_inst_idx <
    (SND (SND (SND (EL (SUC k) vs)))).vs_inst_idx ==>
  o2FmpLoweringHandoffDefs$roots_at vs (SUC k) =
    o2FmpLoweringHandoffDefs$gen_step (FST (SND (SND (EL k vs))))
      (SND (SND (SND (EL k vs)))) (o2FmpLoweringHandoffDefs$roots_at vs k)
Proof
  qabbrev_tac `here = EL k vs` >> qabbrev_tac `there = EL (SUC k) vs` >>
  PairCases_on `here` >> PairCases_on `there` >>
  simp[] >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `here3 = fr.hfr_fn' /\
    ?bb. lookup_block here5.vs_current_bb here3.fn_blocks = SOME bb /\
      get_instruction bb here5.vs_inst_idx = SOME here4` by
    (qpat_x_assum `fmp_dyn_visit fr D pt _` mp_tac >> simp[fmp_dyn_visit_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`ev` |-> `(here0,here1,here2)`, `ev'` |-> `(there0,there1,there2)`,
    `inst` |-> `here4`, `inst'` |-> `there4`, `s` |-> `here5`, `t` |-> `there5`,
    `fn` |-> `fr.hfr_fn'`, `bb` |-> `bb`] fmp_dyn_roots_at_in_block) >>
  fs[markerTheory.Abbrev_def] >>
  metis_tac[]
QED

Theorem fmp_dyn_bump_live_back:
  wf_function fr.hfr_fn /\ all_reachable fr.hfr_fn /\
  active_inst fr.hfr_fn pt.fdp_inst pt.fdp_source /\
  next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
  next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
  pt.fdp_inst.inst_opcode = DALLOCA /\ pt.fdp_inst.inst_outputs = [out] /\
  bump.inst_outputs = [out;fr.hfr_runner] /\ out <> fr.hfr_runner /\
  o2FmpLoweringHandoffDefs$dyn_alloc_site bump t = SOME (c,z) /\
  gen <> (bump.inst_id,SUC (option_CASE (FLOOKUP R.re_counts bump.inst_id) 0 I)) /\
  fmp_dyn_live_generation fr next (o2FmpLoweringHandoffDefs$gen_step bump t R) gen ==>
  fmp_dyn_live_generation fr pt R gen
Proof
  simp[fmp_dyn_live_generation_def] >> rpt strip_tac >>
  qpat_x_assum `FLOOKUP (o2FmpLoweringHandoffDefs$gen_step _ _ _).re_vars _ = _` mp_tac >>
  simp[o2FmpLoweringHandoffDefsTheory.gen_step_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >>
  IF_CASES_TAC >> simp[] >> strip_tac >>
  qexists_tac `v` >> simp[] >> mp_tac (Q.INST [`v` |-> `v`] fmp_dyn_live_back) >>
  simp[] >> metis_tac[]
QED

Theorem fmp_dyn_live_generations_cong:
  next.fdp_source = pt.fdp_source /\
  (!v. MEM v (fn_ir_vars fr.hfr_fn) ==> FLOOKUP R'.re_vars v = FLOOKUP R.re_vars v) ==>
  (fmp_dyn_live_generation fr next R' gen <=> fmp_dyn_live_generation fr pt R gen)
Proof
  strip_tac >>
  `fmp_dyn_live fr next = fmp_dyn_live fr pt` by simp[fmp_dyn_live_def] >>
  simp[fmp_dyn_live_generation_def] >>
  metis_tac[fmp_dyn_live_ir_vars]
QED

Theorem fmp_dyn_map_after_fresh_prefix:
  SUC k < LENGTH vs /\
  fmp_dyn_visit fr D pt (EL k vs) /\
  SND (SND (SND (EL (SUC k) vs))) = next.fdp_target /\
  FST (SND (EL (SUC k) vs)) = fr.hfr_fn' /\
  (FST (SND (SND (EL k vs)))).inst_opcode <> PHI /\
  (SND (SND (SND (EL k vs)))).vs_current_bb = next.fdp_target.vs_current_bb /\
  (SND (SND (SND (EL k vs)))).vs_inst_idx < next.fdp_target.vs_inst_idx /\
  o2FmpLoweringHandoffDefs$dyn_alloc_site (FST (SND (SND (EL k vs))))
    (SND (SND (SND (EL k vs)))) = NONE /\
  (!v. MEM v (fn_ir_vars fr.hfr_fn) ==> ~MEM v (FST (SND (SND (EL k vs)))).inst_outputs) ==>
  (o2FmpLoweringHandoffDefs$roots_at vs (SUC k)).re_sites = (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites /\
  !v. MEM v (fn_ir_vars fr.hfr_fn) ==>
    FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs (SUC k)).re_vars v =
    FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_vars v
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`k` |-> `k`, `vs` |-> `vs`, `pt` |-> `pt`, `fr` |-> `fr`, `D` |-> `D`]
    fmp_dyn_visited_roots_step) >>
  simp[o2FmpLoweringHandoffDefsTheory.gen_step_def, FLOOKUP_set_prov]
QED

Theorem fmp_dyn_generation_map_fresh:
  R'.re_sites = R.re_sites /\
  (!v. MEM v (fn_ir_vars fr.hfr_fn) ==> FLOOKUP R'.re_vars v = FLOOKUP R.re_vars v) ==>
  (fmp_dyn_generation_map fr pt R' rmap <=> fmp_dyn_generation_map fr pt R rmap)
Proof
  strip_tac >>
  `!g. fmp_dyn_live_generation fr pt R' g <=> fmp_dyn_live_generation fr pt R g` by
    simp[fmp_dyn_live_generations_cong] >>
  simp[fmp_dyn_generation_map_def] >>
  `!v. MEM v (fmp_dyn_live fr pt) ==> FLOOKUP R'.re_vars v = FLOOKUP R.re_vars v` by
    metis_tac[fmp_dyn_live_ir_vars] >>
  metis_tac[]
QED
