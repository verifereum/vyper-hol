Theory o2FmpHandoffDynMap
Ancestors
  o2FmpHandoffDynSep o2FmpHandoffFrame
  o2FmpHandoffDynRoots o2FmpHandoffOrdinary o2FmpSourceSites o2FmpLoweringHandoffDefs
  fmpStageFocus fmpStageRel fmpStageOpBase fmpStageFmpStepsRetpcErasedLive fmpStageDallocaMarks
  unitShapeDefs o2UnitShapeDefs o2PassContract ptrStaticDiscipline ptrDiscipline pointerConfinedDefs contextActiveInstProps
  dftGasToListReachBoundary contextCodegenRel
  lowerDloadPtrClosure lowerDloadPtrStatic lowerDloadPtrDynamicSupport
  o1LowerDloadRelocationKernel o1LowerDloadAddressArithmetic
  o1PassContract venomInst venomState venomWf venomWfProps cfgWf cfgDefs
  fmpRestoreErase fmpRestoreEraseProps fmpRestoreEraseShape fmpRestoreErasePlan
  livenessDefs irSupply finite_map pred_set arithmetic list words

Theorem fmp_dyn_point_sites_ok:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target ==>
  fmp_sites_ok pt.fdp_sites (w2n fr.hfr_root.vs_initial_fmp)
    (w2n fr.hfr_raw_fmp) pt.fdp_lo pt.fdp_source.vs_fmp
Proof
  simp[fmp_handoff_frame_pre_def, fmp_handoff_frame_def, LET_THM,
       fmp_focus_rel_at_def, fmp_handoff_align_def] >> metis_tac[]
QED

Theorem fmp_dyn_live_generation_site:
  fmp_dyn_generation_map fr pt R rmap /\
  fmp_dyn_live_generation fr pt R gen /\
  FLOOKUP R.re_sites gen = SOME (c,z) /\ 0 < z ==>
  ?b did. FLOOKUP rmap gen = SOME (b,z) /\
          FLOOKUP pt.fdp_sites (b,z) = SOME (c,did)
Proof
  simp[fmp_dyn_generation_map_def, fmp_dyn_live_generation_def, PULL_EXISTS] >>
  rpt strip_tac >>
  qpat_x_assum `!v gen. _` (qspecl_then [`v`, `gen`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem fmp_dyn_live_generation_before_frontier:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  fmp_dyn_generation_map fr pt R rmap /\
  fmp_dyn_live_generation fr pt R gen /\
  FLOOKUP R.re_sites gen = SOME (c,z) /\
  FLOOKUP rmap gen = SOME (b,z) /\ 0 < z ==>
  b + z <= w2n pt.fdp_source.vs_fmp
Proof
  strip_tac >> drule_all fmp_dyn_live_generation_site >> simp[] >> strip_tac >>
  drule fmp_dyn_point_sites_ok >> simp[fmp_sites_ok_def] >>
  disch_then (CONJUNCTS_THEN2 (drule_then (fn th => simp[th])) kall_tac)
QED

Triviality fmp_dyn_demanded_site:
  fmp_dyn_visit_map fr pt vs k a rmap /\
  o2FmpLoweringHandoffDefs$gen_demanded vs k gen /\
  FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites gen = SOME (c,z) /\ 0 < z ==>
  fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) gen /\
  ?b did. FLOOKUP rmap gen = SOME (b,z) /\
          FLOOKUP pt.fdp_sites (b,z) = SOME (c,did)
Proof
  simp[fmp_dyn_visit_map_def] >> rpt strip_tac >>
  `fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) gen` by metis_tac[] >>
  `FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs a).re_sites gen = SOME (c,z)` by metis_tac[] >>
  drule_all fmp_dyn_live_generation_site >> simp[]
QED

Theorem fmp_handoff_dyn_disjoint:
  !fr D pt vs k a rmap g1 g2 b1 z1 b2 z2.
      k < LENGTH vs /\ fmp_dyn_visit fr D pt (EL k vs) /\
      fmp_dyn_visit_map fr pt vs k a rmap /\
      g1 <> g2 /\ o2FmpLoweringHandoffDefs$gen_demanded vs k g1 /\
      o2FmpLoweringHandoffDefs$gen_demanded vs k g2 /\
      FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites g1 = SOME (b1,z1) /\
      FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites g2 = SOME (b2,z2) /\
      0 < z1 /\ 0 < z2 ==> b1 + z1 <= b2 \/ b2 + z2 <= b1
Proof
  rpt gen_tac >> strip_tac >>
  `fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) g1 /\
   ?raw1 did1. FLOOKUP rmap g1 = SOME (raw1,z1) /\
               FLOOKUP pt.fdp_sites (raw1,z1) = SOME (b1,did1)` by
    (irule fmp_dyn_demanded_site >> metis_tac[]) >>
  `fmp_dyn_live_generation fr pt (o2FmpLoweringHandoffDefs$roots_at vs a) g2 /\
   ?raw2 did2. FLOOKUP rmap g2 = SOME (raw2,z2) /\
               FLOOKUP pt.fdp_sites (raw2,z2) = SOME (b2,did2)` by
    (irule fmp_dyn_demanded_site >> metis_tac[]) >>
  `(raw1,z1) <> (raw2,z2)` by
    (strip_tac >> fs[fmp_dyn_visit_map_def, fmp_dyn_generation_map_def] >> metis_tac[]) >>
  `fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target` by
    (qabbrev_tac `visit = EL k vs` >> PairCases_on `visit` >> fs[fmp_dyn_visit_def]) >>
  drule fmp_dyn_point_sites_ok >> simp[fmp_sites_ok_def] >>
  disch_then (CONJUNCTS_THEN2 kall_tac (qspecl_then [`raw1`, `z1`, `b1`, `did1`,
    `raw2`, `z2`, `b2`, `did2`] mp_tac)) >> simp[] >> metis_tac[]
QED

Theorem fmp_dyn_operand_live:
  wf_function fr.hfr_fn /\ all_reachable fr.hfr_fn /\
  active_inst fr.hfr_fn pt.fdp_inst pt.fdp_source /\
  pt.fdp_inst.inst_opcode <> SETFMP /\ MEM (Var v) pt.fdp_inst.inst_operands ==>
  MEM v (fmp_dyn_live fr pt)
Proof
  strip_tac >>
  `?bb. lookup_block pt.fdp_source.vs_current_bb fr.hfr_fn.fn_blocks = SOME bb /\
    get_instruction bb pt.fdp_source.vs_inst_idx = SOME pt.fdp_inst` by
    metis_tac[active_inst_lookup_distinct, wf_function_def] >>
  fs[get_instruction_def, AllCaseEqs()] >>
  simp[fmp_dyn_live_def] >>
  irule fmp_operand_erased_live >> metis_tac[]
QED

Theorem fmp_dyn_live_back:
  wf_function fr.hfr_fn /\ all_reachable fr.hfr_fn /\
  active_inst fr.hfr_fn pt.fdp_inst pt.fdp_source /\
  next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
  next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
  pt.fdp_inst.inst_opcode <> SETFMP /\
  MEM v (fmp_dyn_live fr next) /\ ~MEM v pt.fdp_inst.inst_outputs ==>
  MEM v (fmp_dyn_live fr pt)
Proof
  strip_tac >>
  `fn_reachable fr.hfr_fn pt.fdp_source.vs_current_bb` by
    (fs[all_reachable_def, active_inst_def] >> metis_tac[]) >>
  `MEM pt.fdp_source.vs_current_bb (cfg_analyze (strip_dalloca_restores fr.hfr_fn)).cfg_dfs_pre` by
    (irule fn_reachable_in_cfg_dfs_pre >> simp[fmp_strip_wf_function] >>
     fs[fn_reachable_def, fmp_strip_cfg]) >>
  `?bb. lookup_block pt.fdp_source.vs_current_bb fr.hfr_fn.fn_blocks = SOME bb /\
    get_instruction bb pt.fdp_source.vs_inst_idx = SOME pt.fdp_inst` by
    metis_tac[active_inst_lookup_distinct, wf_function_def] >>
  simp[fmp_dyn_live_def, LET_THM] >>
  irule fmp_kept_erased_live_back >> simp[] >>
  qpat_x_assum `MEM v (fmp_dyn_live fr next)` mp_tac >>
  simp[fmp_dyn_live_def, LET_THM] >> metis_tac[]
QED

Theorem fmp_dyn_live_ir_vars:
  MEM v (fmp_dyn_live fr pt) ==> MEM v (fn_ir_vars fr.hfr_fn)
Proof
  simp[fmp_dyn_live_def, LET_THM] >>
  metis_tac[fmpStageFmpStepsLiveTheory.fmp_live_ir_vars, fmp_strip_ir_vars_subset]
QED

Theorem fmp_dyn_point_add_provenance:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  pt.fdp_inst.inst_opcode = ADD /\ pt.fdp_inst.inst_operands = [x;y] ==>
  op_prov pt.fdp_prov x = NONE \/ op_prov pt.fdp_prov y = NONE
Proof
  strip_tac >> drule fmp_handoff_pre_reachable >> strip_tac >>
  qpat_x_assum `fmp_stretch_root _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stretch_root_def]) >>
  `o2FmpLoweringHandoffDefs$fmp_stage_input D fr.hfr_source
    (o2FmpLoweringHandoffDefs$fmp_src_root fr.hfr_root fr.hfr_raw_fmp (pt.fdp_prefix ++ pt.fdp_target.vs_gas_readings))` by
    (qpat_assum `!gs. o2FmpLoweringHandoffDefs$fmp_stage_input _ _ _`
       (qspec_then `pt.fdp_prefix ++ pt.fdp_target.vs_gas_readings` ACCEPT_TAC)) >>
  qpat_x_assum `o2FmpLoweringHandoffDefs$fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def]) >>
  rename1 `EVERY (fn_static_ptr_ok P) fr.hfr_source.ctx_functions` >>
  `FDOM pt.fdp_prov SUBSET fn_pv P fr.hfr_fn` by metis_tac[fmp_stage_prov_support] >>
  `fn_static_ptr_ok P fr.hfr_fn` by metis_tac[EVERY_MEM] >>
  `?bb. MEM bb fr.hfr_fn.fn_blocks /\ MEM pt.fdp_inst bb.bb_instructions` by
    (fs[active_inst_def] >> metis_tac[MEM_EL]) >>
  fs[fn_static_ptr_ok_def, affine_pointer_ops_def, fn_pv_def] >>
  qpat_assum `!bb inst op1 op2. _` (qspecl_then [`bb`, `pt.fdp_inst`, `x`, `y`] mp_tac) >>
  simp[] >> Cases_on `x` >> Cases_on `y` >> simp[op_prov_def] >>
  fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem fmp_dyn_kept_origin_live:
  wf_function fr.hfr_fn /\ all_reachable fr.hfr_fn /\
  active_inst fr.hfr_fn pt.fdp_inst pt.fdp_source /\
  next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
  next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
  pt.fdp_inst.inst_opcode <> SETFMP /\ MEM v (fmp_dyn_live fr next) /\
  (u = v /\ ~MEM v pt.fdp_inst.inst_outputs \/ MEM (Var u) pt.fdp_inst.inst_operands) ==>
  MEM u (fmp_dyn_live fr pt)
Proof
  strip_tac >> metis_tac[fmp_dyn_operand_live, fmp_dyn_live_back]
QED

Theorem fmp_dyn_kept_live_generation:
  wf_function fr.hfr_fn /\ all_reachable fr.hfr_fn /\
  active_inst fr.hfr_fn pt.fdp_inst pt.fdp_source /\
  next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
  next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
  pt.fdp_inst.inst_opcode <> SETFMP /\
  o2FmpLoweringHandoffDefs$dyn_alloc_site pt.fdp_inst pt.fdp_target = NONE /\
  fmp_dyn_live_generation fr next (o2FmpLoweringHandoffDefs$gen_step pt.fdp_inst pt.fdp_target R) gen ==>
  fmp_dyn_live_generation fr pt R gen
Proof
  simp[fmp_dyn_live_generation_def] >> strip_tac >>
  drule fmp_dyn_gen_step_old_origin >> simp[] >> strip_tac >>
  metis_tac[fmp_dyn_kept_origin_live]
QED

Theorem fmp_dyn_kept_provenance:
  wf_function fr.hfr_fn /\ all_reachable fr.hfr_fn /\
  active_inst fr.hfr_fn pt.fdp_inst pt.fdp_source /\
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
  next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
  next.fdp_prov = step_prov fr.hfr_params pt.fdp_prov pt.fdp_inst post /\
  pt.fdp_inst.inst_opcode <> SETFMP /\
  o2FmpLoweringHandoffDefs$dyn_alloc_site pt.fdp_inst pt.fdp_target = NONE /\
  fmp_dyn_generation_map fr pt R rmap /\ MEM v (fmp_dyn_live fr next) /\
  FLOOKUP (o2FmpLoweringHandoffDefs$gen_step pt.fdp_inst pt.fdp_target R).re_vars v = SOME gen ==>
  ?site. FLOOKUP rmap gen = SOME site /\ FLOOKUP next.fdp_prov v = SOME site
Proof
  strip_tac >> simp[] >>
  irule fmp_dyn_gen_step_kept_prov >> simp[] >>
  conj_tac >-
    (qexistsl_tac [`R`, `pt.fdp_target`] >> simp[] >> rpt strip_tac >>
     `MEM u (fmp_dyn_live fr pt)` by metis_tac[fmp_dyn_kept_origin_live] >>
     fs[fmp_dyn_generation_map_def] >> metis_tac[]) >>
  rpt strip_tac >> metis_tac[fmp_dyn_point_add_provenance]
QED

Theorem fmp_dyn_kept_preserves_map:
  wf_function fr.hfr_fn /\ all_reachable fr.hfr_fn /\
  active_inst fr.hfr_fn pt.fdp_inst pt.fdp_source /\
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
  next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
  next.fdp_prov = step_prov fr.hfr_params pt.fdp_prov pt.fdp_inst post /\
  next.fdp_sites = pt.fdp_sites /\ pt.fdp_inst.inst_opcode <> SETFMP /\
  o2FmpLoweringHandoffDefs$dyn_alloc_site pt.fdp_inst pt.fdp_target = NONE /\
  fmp_dyn_generation_map fr pt R rmap ==>
  fmp_dyn_generation_map fr next (o2FmpLoweringHandoffDefs$gen_step pt.fdp_inst pt.fdp_target R) rmap
Proof
  strip_tac >>
  qabbrev_tac `R' = o2FmpLoweringHandoffDefs$gen_step pt.fdp_inst pt.fdp_target R` >>
  `R'.re_sites = R.re_sites` by simp[Abbr `R'`, o2FmpLoweringHandoffDefsTheory.gen_step_def] >>
  `!gen. fmp_dyn_live_generation fr next R' gen ==> fmp_dyn_live_generation fr pt R gen` by
    (rpt strip_tac >> fs[Abbr `R'`] >> metis_tac[fmp_dyn_kept_live_generation]) >>
  simp[fmp_dyn_generation_map_def] >>
  conj_tac >- fs[fmp_dyn_generation_map_def] >>
  reverse conj_tac >- (fs[fmp_dyn_generation_map_def] >> metis_tac[]) >>
  rpt strip_tac >>
  `?b z. FLOOKUP rmap gen = SOME (b,z) /\ FLOOKUP next.fdp_prov v = SOME (b,z)` by
    (`?site. FLOOKUP rmap gen = SOME site /\ FLOOKUP next.fdp_prov v = SOME site` by
       (irule fmp_dyn_kept_provenance >> simp[Abbr `R'`] >> metis_tac[]) >>
     PairCases_on `site` >> metis_tac[]) >>
  `fmp_dyn_live_generation fr next R' gen` by metis_tac[fmp_dyn_live_generation_def] >>
  `?u. MEM u (fmp_dyn_live fr pt) /\ FLOOKUP R.re_vars u = SOME gen` by
    metis_tac[fmp_dyn_live_generation_def] >>
  qpat_assum `fmp_dyn_generation_map _ _ _ _`
    (mp_tac o Q.SPECL [`u`, `gen`] o CONJUNCT1 o CONJUNCT2 o
       REWRITE_RULE [fmp_dyn_generation_map_def]) >>
  simp[] >>
  qpat_assum `next.fdp_prov = _` (fn eq =>
    qpat_assum `FLOOKUP next.fdp_prov v = _`
      (assume_tac o PURE_REWRITE_RULE [eq])) >> simp[]
  >> metis_tac[]
QED

Theorem fmp_dyn_bump_preserves_map:
  (!aid n site. FLOOKUP R.re_sites (aid,n) = SOME site ==>
    n <= option_CASE (FLOOKUP R.re_counts aid) 0 I) /\
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack <= w2n pt.fdp_source.vs_fmp /\
  fmp_dyn_generation_map fr pt R rmap /\
  (!v. MEM v (fmp_dyn_live fr next) /\ v <> out ==> MEM v (fmp_dyn_live fr pt)) /\
  next.fdp_prov = pt.fdp_prov |+ (out,(w2n pt.fdp_source.vs_fmp,z)) /\
  next.fdp_sites = (if z = 0 then pt.fdp_sites else
    pt.fdp_sites |+ ((w2n pt.fdp_source.vs_fmp,z),(c,pt.fdp_inst.inst_id))) /\
  R1.re_sites = R.re_sites /\ R1.re_counts = R.re_counts /\
  (!v. MEM v (fmp_dyn_live fr next) ==> FLOOKUP R1.re_vars v = FLOOKUP R.re_vars v) /\
  out <> fr.hfr_runner /\
  bump.inst_outputs = [out;fr.hfr_runner] /\
  o2FmpLoweringHandoffDefs$dyn_alloc_site bump t = SOME (c,z) /\
  gen = (bump.inst_id,SUC (option_CASE (FLOOKUP R.re_counts bump.inst_id) 0 I)) ==>
  fmp_dyn_generation_map fr next (o2FmpLoweringHandoffDefs$gen_step bump t R1)
    (rmap |+ (gen,(w2n pt.fdp_source.vs_fmp,z)))
Proof
  strip_tac >>
  qabbrev_tac `frontier = w2n pt.fdp_source.vs_fmp` >>
  qabbrev_tac `R' = o2FmpLoweringHandoffDefs$gen_step bump t R1` >>
  qabbrev_tac `rmap' = rmap |+ (gen,(frontier,z))` >>
  `FLOOKUP R.re_sites gen = NONE` by
    (Cases_on `FLOOKUP R.re_sites gen` >> simp[] >>
     gvs[] >> res_tac >> fs[]) >>
  `!g. FLOOKUP R'.re_sites g = if g = gen then SOME (c,z) else FLOOKUP R.re_sites g` by
    (gen_tac >> simp[Abbr `R'`, o2FmpLoweringHandoffDefsTheory.gen_step_def, FLOOKUP_UPDATE, LET_THM] >>
     IF_CASES_TAC >> metis_tac[]) >>
  `!v g. MEM v (fmp_dyn_live fr next) /\ FLOOKUP R'.re_vars v = SOME g ==>
     (v = out /\ g = gen) \/ (v <> out /\ MEM v (fmp_dyn_live fr pt) /\
       FLOOKUP R.re_vars v = SOME g /\ g <> gen)` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `FLOOKUP R'.re_vars v = SOME g` mp_tac >>
     simp[Abbr `R'`, o2FmpLoweringHandoffDefsTheory.gen_step_def, LET_THM,
          FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >>
     Cases_on `v = out` >> Cases_on `v = fr.hfr_runner` >> simp[] >> strip_tac >>
     `MEM v (fmp_dyn_live fr pt)` by metis_tac[] >>
     qpat_assum `fmp_dyn_generation_map fr pt R rmap`
       (mp_tac o Q.SPECL [`v`,`g`] o CONJUNCT1 o CONJUNCT2 o
        REWRITE_RULE [fmp_dyn_generation_map_def]) >>
     simp[] >> strip_tac >> strip_tac >> gvs[]) >>
  `!v g. MEM v (fmp_dyn_live fr next) /\ FLOOKUP R'.re_vars v = SOME g /\ g <> gen ==>
     ?b e n. FLOOKUP R.re_sites g = SOME (e,n) /\ FLOOKUP rmap g = SOME (b,n) /\
       FLOOKUP next.fdp_prov v = SOME (b,n) /\
       (0 < n ==> b + n <= frontier /\ ?did. FLOOKUP next.fdp_sites (b,n) = SOME (e,did))` by
    (rpt strip_tac >> `MEM v (fmp_dyn_live fr pt) /\ v <> out /\ FLOOKUP R.re_vars v = SOME g`
       by metis_tac[] >>
     qpat_assum `fmp_dyn_generation_map fr pt R rmap`
       (mp_tac o Q.SPECL [`v`,`g`] o CONJUNCT1 o CONJUNCT2 o
        REWRITE_RULE [fmp_dyn_generation_map_def]) >>
     simp[] >> disch_then (qx_choosel_then [`b`,`e`,`n`] strip_assume_tac) >>
     qexistsl_tac [`b`,`e`,`n`] >> simp[FLOOKUP_UPDATE] >>
     disch_tac >>
     `b + n <= frontier` by
       (simp[Abbr `frontier`] >> irule fmp_dyn_live_generation_before_frontier >>
        simp[] >> qexistsl_tac [`D`,`R`,`e`,`fr`,`g`,`rmap`] >>
        simp[] >> metis_tac[fmp_dyn_live_generation_def]) >>
     `z <> 0 ==> (b,n) <> (frontier,z)` by (strip_tac >> strip_tac >> gvs[]) >>
     Cases_on `z = 0` >> gvs[FLOOKUP_UPDATE]) >>
  simp[fmp_dyn_generation_map_def] >> rpt conj_tac
  >- (rpt gen_tac >> Cases_on `gen' = gen` >> simp[Abbr `rmap'`, FLOOKUP_UPDATE] >>
      metis_tac[fmp_dyn_generation_map_def])
  >- (rpt gen_tac >> Cases_on `gen' = gen`
      >- (strip_tac >> `v = out` by metis_tac[] >>
          gvs[Abbr `rmap'`, FLOOKUP_UPDATE] >> Cases_on `z = 0` >> simp[FLOOKUP_UPDATE]) >>
      strip_tac >>
      qpat_assum `!v g. _ ==> ?b e n. _` (qspecl_then [`v`,`gen'`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choosel_then [`old_b`,`old_c`,`old_z`] strip_assume_tac) >>
      qexistsl_tac [`old_b`,`old_c`,`old_z`] >> gvs[Abbr `rmap'`, FLOOKUP_UPDATE]) >>
  `!g. fmp_dyn_live_generation fr next R' g /\ g <> gen ==>
    fmp_dyn_live_generation fr pt R g` by
    (simp[fmp_dyn_live_generation_def] >> metis_tac[]) >>
  `!g b n. fmp_dyn_live_generation fr next R' g /\ g <> gen /\
    FLOOKUP rmap g = SOME (b,n) /\ 0 < n ==> b + n <= frontier` by
    (simp[fmp_dyn_live_generation_def] >> rpt strip_tac >>
     qpat_assum `!v g. _ ==> ?b e n. _` (qspecl_then [`v`,`g`] mp_tac) >>
     impl_tac >- gvs[] >>
     disch_then (qx_choosel_then [`old_b`,`old_c`,`old_z`] strip_assume_tac) >> gvs[]) >>
  rpt strip_tac >>
  Cases_on `g1 = gen` >> Cases_on `g2 = gen` >> gvs[Abbr `rmap'`, FLOOKUP_UPDATE]
  >- (res_tac >> decide_tac)
  >- (res_tac >> decide_tac) >>
  fs[fmp_dyn_generation_map_def] >> metis_tac[]
QED

Theorem fmp_dyn_point_live_value:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  MEM v (fmp_dyn_live fr pt) /\ ~retpc_var fr.hfr_fn v /\
  FLOOKUP pt.fdp_prov v = SOME (b,z) ==>
  ?x y. lookup_var v pt.fdp_source = SOME x /\ lookup_var v pt.fdp_target = SOME y /\
    fmp_value_rel pt.fdp_sites (SOME (b,z)) (op_taint pt.fdp_taint (Var v)) x y
Proof
  strip_tac >> drule fmp_handoff_pre_reachable >> strip_tac >>
  `v IN FDOM pt.fdp_prov` by fs[FLOOKUP_DEF] >>
  `?x. lookup_var v pt.fdp_source = SOME x` by
    (drule dload_frame_prov_defined >> disch_then (qspec_then `v` mp_tac o CONJUNCT1) >>
     Cases_on `FLOOKUP pt.fdp_source.vs_vars v` >> simp[lookup_var_def, fmp_handoff_align_def]) >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [fmp_focus_rel_at_def, fmp_frame_rel_at_def, LET_THM]) >>
  qpat_assum `fmp_env_rel _ _ _ _ _ _ _`
    (mp_tac o Q.SPECL [`v`,`x`] o REWRITE_RULE [fmp_env_rel_def]) >>
  fs[fmp_dyn_live_def, lookup_var_def, fmp_handoff_align_def, op_taint_def]
QED

Theorem fmp_dyn_point_live_site:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  MEM v (fmp_dyn_live fr pt) /\ ~retpc_var fr.hfr_fn v /\
  FLOOKUP pt.fdp_prov v = SOME (b,z) /\ 0 < z ==>
  ?c did. FLOOKUP pt.fdp_sites (b,z) = SOME (c,did)
Proof
  strip_tac >> drule_all fmp_dyn_point_live_value >>
  simp[fmp_value_rel_def, ld_value_agree_pointer, FLOOKUP_fmp_ld_sites, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem fmp_dyn_translate_range:
  fmp_sites_ok sm fmp0 raw0 lo raw /\ FLOOKUP sm (b,z) = SOME (c,did) /\
  fmp_value_rel sm (SOME (b,z)) mask x y /\
  b <= w2n x /\ w2n x + len <= b + z ==>
  c <= w2n y /\ w2n y + len <= c + z /\ c + z <= dimword (:256)
Proof
  strip_tac >>
  `0 < z /\ b + z <= w2n raw /\ c <= b` by metis_tac[fmp_sites_ok_def] >>
  `w2n raw < dimword (:256)` by simp[w2n_lt] >>
  `b + z < dimword (:256) /\ c + z < dimword (:256)` by decide_tac >>
  `y = x + n2w c - n2w b` by
    gvs[fmp_value_rel_def, ld_value_agree_pointer, FLOOKUP_fmp_ld_sites] >>
  `w2n y = c + (w2n x - b)` by
    (qpat_assum `y = _` SUBST1_TAC >> irule lower_dload_translate_endpoint >>
     simp[] >> qexists_tac `z` >> decide_tac) >>
  decide_tac
QED

Theorem fmp_dyn_generation_map_submap:
  fmp_dyn_generation_map fr pt R m /\ m SUBMAP m' ==>
  fmp_dyn_generation_map fr pt R m'
Proof
  simp[fmp_dyn_generation_map_def, SUBMAP_FLOOKUP_EQN] >>
  strip_tac >> rpt conj_tac
  >- metis_tac[]
  >- (rpt strip_tac >>
      qpat_assum `!v gen. MEM v _ /\ _ ==> _` (qspecl_then [`v`, `gen`] mp_tac) >>
      (impl_tac >- simp[]) >>
      DISCH_THEN (qx_choosel_then [`b`, `c`, `z`] strip_assume_tac) >>
      qexistsl_tac [`b`, `c`, `z`] >> simp[]) >>
  rpt strip_tac >>
  `!g. fmp_dyn_live_generation fr pt R g ==> ?site. FLOOKUP m g = SOME site` by
    (simp[fmp_dyn_live_generation_def] >> rpt strip_tac >>
     qpat_assum `!v gen. MEM v _ /\ _ ==> _` (qspecl_then [`v`, `g`] mp_tac) >>
     (impl_tac >- simp[]) >>
     DISCH_THEN (qx_choosel_then [`b1`, `c1`, `z1`] strip_assume_tac) >>
     qexists_tac `(b1,z1)` >> simp[]) >>
  `FLOOKUP m g1 = SOME (b,z) /\ FLOOKUP m g2 = SOME (b,z)` by metis_tac[] >>
  metis_tac[]
QED

Theorem fmp_dyn_visit_map_submap:
  fmp_dyn_visit_map fr pt vs k a m /\ m SUBMAP m' ==>
  fmp_dyn_visit_map fr pt vs k a m'
Proof
  simp[fmp_dyn_visit_map_def] >> metis_tac[fmp_dyn_generation_map_submap]
QED

Triviality fmp_pointer_not_retpc:
  retpc_shape_ok fn /\ v IN fn_pv P fn ==> ~retpc_var fn v
Proof
  strip_tac >>
  `!x. x IN pointer_derived_vars fn (ptr_roots P fn) ==> ~retpc_var fn x` by
    (MATCH_MP_TAC (BETA_RULE (Q.INST [`X` |-> `\x. ~retpc_var fn x`,
       `roots` |-> `ptr_roots P fn`] pointer_derived_vars_induction)) >>
     simp[FINITE_ptr_roots] >> conj_tac
     >- (simp[ptr_roots_def, alloca_roots_def, inst_output_def, AllCaseEqs()] >>
         rpt strip_tac >> fs[retpc_shape_ok_def] >>
         rename1 `retpc_var fn reg` >>
         qpat_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\
                      retpc_var fn x ==> _` (qspecl_then [`inst`, `reg`] mp_tac) >>
         simp[]) >>
     rpt gen_tac >> disch_tac >> strip_tac >>
     fs[retpc_shape_ok_def] >>
     qpat_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\
                  retpc_var fn x ==> _` drule_all >> strip_tac >>
     gvs[is_pointer_preserving_op_def, MEM]) >>
  fs[fn_pv_def]
QED

Theorem fmp_dyn_point_pointer_not_retpc:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  FLOOKUP pt.fdp_prov v = SOME site ==>
  ~retpc_var fr.hfr_fn v
Proof
  strip_tac >> drule fmp_handoff_pre_reachable >> strip_tac >>
  `o1_fn_shape_at ShapeO2 fr.hfr_source fr.hfr_fn` by
    fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
  `retpc_shape_ok fr.hfr_fn` by fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  qpat_x_assum `fmp_stretch_root _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stretch_root_def]) >>
  qpat_x_assum `!gs. o2FmpLoweringHandoffDefs$fmp_stage_input _ _ _`
    (qspec_then `pt.fdp_prefix ++ pt.fdp_target.vs_gas_readings`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def])) >>
  `v IN FDOM pt.fdp_prov` by fs[FLOOKUP_DEF] >>
  rename1 `EVERY (fn_static_ptr_ok P) fr.hfr_source.ctx_functions` >>
  `FDOM pt.fdp_prov SUBSET fn_pv P fr.hfr_fn` by metis_tac[fmp_stage_prov_support] >>
  metis_tac[fmp_pointer_not_retpc, SUBSET_DEF]
QED

Theorem fmp_dyn_generation_map_restrict:
  fmp_dyn_generation_map fr pt R rmap /\
  fmp_handoff_frame_pre fr next.fdp_restored D next.fdp_prefix next.fdp_sites
    next.fdp_lo next.fdp_floor next.fdp_prov next.fdp_taint next.fdp_inst
    (fmp_handoff_align next.fdp_source next.fdp_target) next.fdp_target /\
  R'.re_sites = R.re_sites /\ next.fdp_sites SUBMAP pt.fdp_sites /\
  (!v g. MEM v (fmp_dyn_live fr next) /\ FLOOKUP R'.re_vars v = SOME g ==>
    fmp_dyn_live_generation fr pt R g /\
    ?site. FLOOKUP rmap g = SOME site /\ FLOOKUP next.fdp_prov v = SOME site) ==>
  fmp_dyn_generation_map fr next R' rmap
Proof
  strip_tac >> ONCE_REWRITE_TAC[fmp_dyn_generation_map_def] >> simp[] >>
  conj_tac >- fs[fmp_dyn_generation_map_def] >>
  reverse conj_tac
  >- (rpt strip_tac >>
      `fmp_dyn_live_generation fr pt R g1 /\ fmp_dyn_live_generation fr pt R g2` by
        metis_tac[fmp_dyn_live_generation_def] >>
      qpat_assum `fmp_dyn_generation_map _ _ _ _` (mp_tac o CONJUNCT2 o CONJUNCT2 o
        REWRITE_RULE [fmp_dyn_generation_map_def]) >>
      disch_then (qspecl_then [`g1`, `g2`, `b`, `z`] mp_tac) >> simp[]) >>
  rpt strip_tac >>
  qpat_assum `!v g. MEM v (fmp_dyn_live fr next) /\ _ ==> _`
    (qspecl_then [`v`, `gen`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  `?u. MEM u (fmp_dyn_live fr pt) /\ FLOOKUP R.re_vars u = SOME gen` by
    metis_tac[fmp_dyn_live_generation_def] >>
  qpat_assum `fmp_dyn_generation_map _ _ _ _` (mp_tac o Q.SPECL [`u`, `gen`] o
    CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [fmp_dyn_generation_map_def]) >>
  (impl_tac >- simp[]) >>
  DISCH_THEN (qx_choosel_then [`b`, `c`, `z`] strip_assume_tac) >>
  gvs[] >> strip_tac >>
  `~retpc_var fr.hfr_fn v` by metis_tac[fmp_dyn_point_pointer_not_retpc] >>
  drule_all fmp_dyn_point_live_site >>
  DISCH_THEN (qx_choosel_then [`c'`, `did'`] strip_assume_tac) >>
  `FLOOKUP pt.fdp_sites (b,z) = SOME (c',did')` by metis_tac[SUBMAP_FLOOKUP_EQN] >>
  fs[]
QED
