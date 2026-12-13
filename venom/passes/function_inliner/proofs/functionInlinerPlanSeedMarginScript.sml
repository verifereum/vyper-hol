Theory functionInlinerPlanSeedMargin
Ancestors
  stackPlanTypes stackPlanGen allocMono contextPlanLayoutProps
  venomLayout fmpAlignment list rich_list arithmetic

Triviality inl_plan_regions_width:
  !fns acc acc'.
    (!fn start labels ops ps.
       gen fn start labels = SOME (ops, ps) ==>
       start <= ps.ps_alloc.sa_next_offset) /\
    acc.cpa_peak_spill_end <= acc.cpa_next_spill_base /\
    acc.cpa_next_spill_base =
      start0 + SUM (MAP (\r. r.sr_spill_end - r.sr_spill_base) acc.cpa_regions) /\
    generate_context_regions gen fns acc = SOME acc' ==>
    acc'.cpa_peak_spill_end <= acc'.cpa_next_spill_base /\
    acc'.cpa_next_spill_base =
      start0 + SUM (MAP (\r. r.sr_spill_end - r.sr_spill_base) acc'.cpa_regions)
Proof
  Induct_on `fns` >- simp[generate_context_regions_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `generate_context_regions _ (_::_) _ = _` mp_tac >>
  simp[Once generate_context_regions_def, AllCaseEqs()] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `generate_context_regions gen fns next` >>
  last_x_assum (qspecl_then [`next`, `acc'`] mp_tac) >>
  impl_tac >-
    (simp[Abbr `next`, MAP_SNOC, SUM_SNOC] >>
     conj_tac >- metis_tac[] >>
     `acc.cpa_next_spill_base <= ps.ps_alloc.sa_next_offset` by metis_tac[] >>
     fs[MAX_DEF] >> rw[] >> fs[] >> decide_tac) >>
  simp[]
QED

Theorem inl_plan_peak_le_regions_width:
  generate_context_plan ctx = SOME cp ==>
  cp.cp_initial_fmp <= cp.cp_max_static_eom +
    SUM (MAP (\r. r.sr_spill_end - r.sr_spill_base) cp.cp_regions)
Proof
  simp[generate_context_plan_def] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `generate_context_plan_with gen ctx` >>
  `!fn start labels ops ps. gen fn start labels = SOME (ops, ps) ==>
       start <= ps.ps_alloc.sa_next_offset` by
    (simp[Abbr `gen`] >> rpt strip_tac >>
     drule generate_fn_plan_with_cleanup_alloc_mono >> simp[]) >>
  qpat_x_assum `generate_context_plan_with _ _ = _` mp_tac >>
  simp[generate_context_plan_with_def, AllCaseEqs()] >>
  strip_tac >> gvs[finish_context_plan_def] >>
  irule LESS_EQ_TRANS >>
  qexists_tac `acc.cpa_next_spill_base` >>
  drule inl_plan_regions_width >>
  disch_then (qspecl_then [`max_eom`, `ctx.ctx_functions`,
    `<|cpa_regions := []; cpa_label_counter := 0;
        cpa_next_spill_base := max_eom; cpa_peak_spill_end := 0|>`,
    `acc`] mp_tac) >> simp[]
QED

Triviality inl_plan_width_le_slots:
  SUM (MAP (\r. r.sr_spill_end - r.sr_spill_base) rs) <=
  32 * SUM (MAP (\r. (r.sr_spill_end - r.sr_spill_base + 31) DIV 32) rs)
Proof
  Induct_on `rs` >> simp[LEFT_ADD_DISTRIB] >> gen_tac >>
  mp_tac (Q.INST [`n` |-> `h.sr_spill_end - h.sr_spill_base`] ceil32_ge) >>
  simp[ceil32_div_mul] >> decide_tac
QED

Theorem inl_plan_initial_fmp_margin_from_static_end_and_slots:
  generate_context_plan ctx = SOME cp /\ cp.cp_max_static_eom < 2 ** 245 /\
  SUM (MAP (\r. (r.sr_spill_end - r.sr_spill_base + 31) DIV 32) cp.cp_regions)
    < 2 ** 90 ==>
  initial_fmp_value cp.cp_initial_fmp cp.cp_max_static_eom +
    (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254
Proof
  strip_tac >>
  drule inl_plan_peak_le_regions_width >> strip_tac >>
  mp_tac (Q.SPEC `cp.cp_regions`
    (GEN_ALL inl_plan_width_le_slots)) >> strip_tac >>
  `MAX cp.cp_max_static_eom cp.cp_initial_fmp < 2 ** 246` by
    (fs[MAX_DEF] >> IF_CASES_TAC >> fs[] >> decide_tac) >>
  simp[initial_fmp_value_def] >>
  qabbrev_tac `end0 = MAX cp.cp_max_static_eom cp.cp_initial_fmp` >>
  fs[ceil32_def] >> IF_CASES_TAC >> fs[] >> decide_tac
QED
