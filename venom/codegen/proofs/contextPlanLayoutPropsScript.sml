(* Generated context-plan layout producers.
 * TOP-LEVEL: ordered_spill_regions_SNOC, asm_pc_to_offset_zero,
 *   generate_context_plan_layout_wf.
 * Helpers: accumulator invariant, initialization, extension,
 *   region traversal preservation and finishing.
 *)
Theory contextPlanLayoutProps
Ancestors
  stackPlanTypes stackPlanGen allocMono venomLayout codegenRel
  list rich_list arithmetic

(* ===== Structural producers ===== *)

Theorem ordered_spill_regions_SNOC:
  ordered_spill_regions (SNOC r rs) <=>
  ordered_spill_regions rs /\
  EVERY (\r'. r'.sr_spill_end <= r.sr_spill_base) rs /\
  r.sr_spill_base <= r.sr_spill_end
Proof
  Induct_on `rs` >> simp[ordered_spill_regions_def, EVERY_SNOC] >>
  metis_tac[]
QED

Theorem asm_pc_to_offset_zero:
  asm_pc_to_offset prog 0 = 0
Proof
  simp[asm_pc_to_offset_def]
QED

(* ===== Accumulator invariant J (PLAN 8.3 L2) ===== *)

Definition context_plan_acc_layout_def:
  context_plan_acc_layout max_eom acc <=>
    EVERY (\r. max_eom <= r.sr_spill_base /\
                r.sr_spill_base <= r.sr_spill_end) acc.cpa_regions /\
    ordered_spill_regions acc.cpa_regions /\
    EVERY (\r. r.sr_spill_end <= acc.cpa_next_spill_base)
      acc.cpa_regions /\
    max_eom <= acc.cpa_next_spill_base /\
    EVERY (\r. r.sr_spill_base < r.sr_spill_end ==>
                r.sr_spill_end <= acc.cpa_peak_spill_end) acc.cpa_regions /\
    acc.cpa_peak_spill_end =
      (if max_eom < acc.cpa_next_spill_base then acc.cpa_next_spill_base else 0) /\
    (!i. max_eom <= i /\ i < acc.cpa_next_spill_base ==>
         ?r. MEM r acc.cpa_regions /\ r.sr_spill_base <= i /\ i < r.sr_spill_end)
End

Theorem context_plan_acc_layout_init:
  context_plan_acc_layout max_eom
    <| cpa_regions := []; cpa_label_counter := 0;
       cpa_next_spill_base := max_eom; cpa_peak_spill_end := 0 |>
Proof
  simp[context_plan_acc_layout_def, ordered_spill_regions_def]
QED

(* Helper: empty regions do not increase the live spill peak. *)
Theorem context_plan_acc_layout_extend:
  context_plan_acc_layout max_eom acc /\
  region.sr_spill_base = acc.cpa_next_spill_base /\
  region.sr_spill_base <= region.sr_spill_end ==>
  context_plan_acc_layout max_eom
    (<|
      cpa_regions := SNOC region acc.cpa_regions;
      cpa_label_counter := labels;
      cpa_next_spill_base := region.sr_spill_end;
      cpa_peak_spill_end :=
        if region.sr_spill_base < region.sr_spill_end then
          MAX acc.cpa_peak_spill_end region.sr_spill_end
        else acc.cpa_peak_spill_end |> )
Proof
  strip_tac >> fs[context_plan_acc_layout_def] >>
  `(if region.sr_spill_base < region.sr_spill_end then
       MAX acc.cpa_peak_spill_end region.sr_spill_end
     else acc.cpa_peak_spill_end) =
    (if max_eom < region.sr_spill_end then region.sr_spill_end else 0)` by
    (Cases_on `region.sr_spill_base < region.sr_spill_end`
     >- (`max_eom < region.sr_spill_end` by decide_tac >>
         fs[MAX_DEF] >> rpt IF_CASES_TAC >> fs[] >> decide_tac) >>
     `region.sr_spill_end = acc.cpa_next_spill_base` by decide_tac >> simp[]) >>
  `!i. max_eom <= i /\ i < region.sr_spill_end ==>
       ?r. MEM r (SNOC region acc.cpa_regions) /\
           r.sr_spill_base <= i /\ i < r.sr_spill_end` by
    (rpt strip_tac >> Cases_on `i < acc.cpa_next_spill_base`
     >- (qpat_x_assum `!j. _ ==> ?r. _` (qspec_then `i` mp_tac) >>
         simp[MEM_SNOC] >> metis_tac[]) >>
     qexists_tac `region` >> simp[MEM_SNOC] >> decide_tac) >>
  rw[context_plan_acc_layout_def, EVERY_SNOC,
     ordered_spill_regions_SNOC] >>
  fs[EVERY_MEM] >> metis_tac[LESS_EQ_TRANS]
QED

(* Helper: the region traversal is a successful option-valued fold. *)
Theorem generate_context_regions_layout:
  !fns acc acc'.
    (!fn base labels ops ps.
      gen fn base labels = SOME (ops, ps) ==>
      base <= ps.ps_alloc.sa_next_offset) /\
    context_plan_acc_layout max_eom acc /\
    generate_context_regions gen fns acc = SOME acc' ==>
    context_plan_acc_layout max_eom acc'
Proof
  Induct_on `fns` >- simp[generate_context_regions_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `generate_context_regions _ (_::_) _ = _` mp_tac >>
  simp[Once generate_context_regions_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename1 `gen current_fn acc.cpa_next_spill_base acc.cpa_label_counter =
    SOME (ops, final_ps)` >>
  qmatch_asmsub_abbrev_tac `generate_context_regions gen fns next` >>
  first_x_assum irule >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `next` >> simp[Abbr`next`] >>
  irule (SIMP_RULE (srw_ss()) []
    (Q.INST [`region` |->
      `<| sr_fn_name := current_fn.fn_name;
          sr_spill_base := acc.cpa_next_spill_base;
          sr_spill_end := final_ps.ps_alloc.sa_next_offset;
          sr_plan := ops |>`] context_plan_acc_layout_extend)) >>
  simp[] >> first_x_assum drule >> simp[]
QED

Theorem finish_context_plan_layout:
  context_plan_acc_layout max_eom acc ==>
  context_plan_layout_wf (finish_context_plan max_eom acc)
Proof
  simp[context_plan_layout_wf_def, finish_context_plan_def] >>
  strip_tac >>
  qpat_x_assum `context_plan_acc_layout _ _`
    (strip_assume_tac o REWRITE_RULE [context_plan_acc_layout_def]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem generate_context_plan_with_layout:
  (!fn base labels ops ps.
    gen fn base labels = SOME (ops, ps) ==>
    base <= ps.ps_alloc.sa_next_offset) /\
  generate_context_plan_with gen ctx = SOME cp ==>
  context_plan_layout_wf cp /\ cp.cp_initial_fmp < dimword (:256)
Proof
  strip_tac >>
  `cp.cp_initial_fmp < dimword (:256)` by
    (drule generate_context_plan_with_headroom >>
     simp[wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >>
     decide_tac) >>
  simp[] >>
  qpat_x_assum `generate_context_plan_with _ _ = _` mp_tac >>
  simp[generate_context_plan_with_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  irule finish_context_plan_layout >>
  `context_plan_acc_layout max_eom
    <| cpa_regions := []; cpa_label_counter := 0;
       cpa_next_spill_base := max_eom; cpa_peak_spill_end := 0 |>`
    by simp[context_plan_acc_layout_init] >>
  drule_all generate_context_regions_layout >> simp[]
QED

Theorem generate_context_plan_layout_wf:
  generate_context_plan ctx = SOME cp ==> context_plan_layout_wf cp
Proof
  simp[generate_context_plan_def] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `generate_context_plan_with gen ctx` >>
  irule (cj 1 generate_context_plan_with_layout) >>
  qexistsl_tac [`ctx`, `gen`] >> simp[] >>
  simp[Abbr `gen`] >> rpt strip_tac >>
  drule generate_fn_plan_with_cleanup_alloc_mono >> simp[]
QED

(* ===== Spill regions lie in the gap [max_live_eom, cp_initial_fmp) ===== *)

(* Helper: the next spill base never passes the larger of the static end
   and the live spill peak; an empty region leaves both unchanged. *)
Theorem generate_context_regions_next_le:
  !fns acc acc'.
    (!fn base labels ops ps.
      gen fn base labels = SOME (ops, ps) ==>
      base <= ps.ps_alloc.sa_next_offset) /\
    acc.cpa_next_spill_base <= MAX max_eom acc.cpa_peak_spill_end /\
    generate_context_regions gen fns acc = SOME acc' ==>
    acc'.cpa_next_spill_base <= MAX max_eom acc'.cpa_peak_spill_end
Proof
  Induct_on `fns` >- simp[generate_context_regions_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `generate_context_regions _ (_::_) _ = _` mp_tac >>
  simp[Once generate_context_regions_def, AllCaseEqs()] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `generate_context_regions gen fns next` >>
  last_x_assum (qspecl_then [`next`, `acc'`] mp_tac) >>
  impl_tac >- (
    simp[Abbr `next`] >> conj_tac >- first_assum ACCEPT_TAC >>
    qpat_x_assum `v = _` SUBST_ALL_TAC >>
    `acc.cpa_next_spill_base <= ps.ps_alloc.sa_next_offset` by
      (first_assum irule >> metis_tac[]) >>
    rw[MAX_DEF] >> fs[MAX_DEF]) >>
  simp[]
QED

(* TOP-LEVEL: a generated plan's static end is the context's max_live_eom,
   and every spill region lies between it and the initial free-memory
   pointer, which fits a word. *)
Theorem generate_context_plan_spill_gap:
  generate_context_plan ctx = SOME cp ==>
  max_live_eom ctx = SOME cp.cp_max_static_eom /\
  cp.cp_initial_fmp < dimword (:256) /\
  !r. MEM r cp.cp_regions ==>
      cp.cp_max_static_eom <= r.sr_spill_base /\
      r.sr_spill_end <= MAX cp.cp_max_static_eom cp.cp_initial_fmp /\
      (r.sr_spill_base < r.sr_spill_end ==> r.sr_spill_end <= cp.cp_initial_fmp)
Proof
  simp[generate_context_plan_def] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `generate_context_plan_with gen ctx` >>
  `!fn base labels ops ps.
     gen fn base labels = SOME (ops, ps) ==>
     base <= ps.ps_alloc.sa_next_offset` by
    (simp[Abbr `gen`] >> rpt strip_tac >>
     drule generate_fn_plan_with_cleanup_alloc_mono >> simp[]) >>
  drule_all generate_context_plan_with_layout >> strip_tac >> simp[] >>
  qpat_x_assum `generate_context_plan_with _ _ = _` mp_tac >>
  simp[generate_context_plan_with_def, AllCaseEqs()] >>
  strip_tac >> gvs[finish_context_plan_def] >>
  qmatch_asmsub_abbrev_tac `generate_context_regions gen _ init` >>
  `context_plan_acc_layout max_eom init` by
    simp[Abbr `init`, context_plan_acc_layout_init] >>
  drule_all generate_context_regions_layout >> strip_tac >>
  `init.cpa_next_spill_base <= MAX max_eom init.cpa_peak_spill_end` by
    simp[Abbr `init`] >>
  drule_all generate_context_regions_next_le >> strip_tac >>
  fs[context_plan_acc_layout_def, EVERY_MEM] >>
  rpt strip_tac >> res_tac >> decide_tac
QED

Theorem generate_context_plan_spill_coverage:
  generate_context_plan ctx = SOME cp ==>
  (cp.cp_initial_fmp = 0 \/ cp.cp_max_static_eom < cp.cp_initial_fmp) /\
  !i. cp.cp_max_static_eom <= i /\ i < cp.cp_initial_fmp ==>
      ?r. MEM r cp.cp_regions /\ r.sr_spill_base <= i /\ i < r.sr_spill_end
Proof
  simp[generate_context_plan_def] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `generate_context_plan_with gen ctx` >>
  `!fn base labels ops ps.
     gen fn base labels = SOME (ops, ps) ==>
     base <= ps.ps_alloc.sa_next_offset` by
    (simp[Abbr `gen`] >> rpt strip_tac >>
     drule generate_fn_plan_with_cleanup_alloc_mono >> simp[]) >>
  qpat_x_assum `generate_context_plan_with _ _ = _` mp_tac >>
  simp[generate_context_plan_with_def, AllCaseEqs()] >>
  strip_tac >> gvs[finish_context_plan_def] >>
  qmatch_asmsub_abbrev_tac `generate_context_regions gen _ init` >>
  rename1 `generate_context_regions gen _ init = SOME final` >>
  `context_plan_acc_layout max_eom init` by
    simp[Abbr `init`, context_plan_acc_layout_init] >>
  drule_all generate_context_regions_layout >> strip_tac >>
  fs[context_plan_acc_layout_def] >>
  Cases_on `max_eom < final.cpa_next_spill_base` >> gvs[]
QED
