Theory createWindowDftOrderTrial
Ancestors
  createWindowDftTrial createWindowDftScheduleTrial dftScheduleOrder dftWf dftTopoSort
  dftStructural dftDefs dftCorrectness dftCompleteness passSharedDefs venomWf
  venomInst venomEffects list rich_list pred_set finite_map sorting

Definition trial_effect_track_prefix_def:
  trial_effect_track_prefix pre et <=>
    (!eff i. FLOOKUP et.et_last_write eff = SOME i ==> MEM i pre) /\
    (!eff i. MEM i (et_get_reads et eff) ==> MEM i pre)
End

Triviality trial_effect_track_step:
  trial_effect_track_prefix pre et ==>
  trial_effect_track_prefix (pre ++ [i]) (SND (trial_compute_effect_deps et i))
Proof
  simp[trial_effect_track_prefix_def, trial_compute_effect_deps_def,
       read_foldl_last_write, write_effect_fold_lookup, read_effect_fold_reads,
       write_effect_fold_reads] >>
  strip_tac >> conj_tac >> rpt gen_tac >> IF_CASES_TAC >> simp[] >>
  metis_tac[]
QED

Triviality trial_effect_dep_in_prefix:
  trial_effect_track_prefix pre et /\ MEM d (FST (trial_compute_effect_deps et i)) ==>
  MEM d pre
Proof
  simp[trial_effect_track_prefix_def, trial_compute_effect_deps_def, MEM_nub_first,
       MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> rpt strip_tac >>
  gvs[optionTheory.IS_SOME_EXISTS, AllCaseEqs()]
  >- metis_tac[]
  >- (Cases_on `FLOOKUP et.et_last_write weff` >> gvs[] >> metis_tac[]) >>
  metis_tac[]
QED

Definition trial_effect_scan_def:
  trial_effect_scan (m, et) i =
    (m |+ (i.inst_id, FST (trial_compute_effect_deps et i)),
     SND (trial_compute_effect_deps et i))
End

Triviality trial_build_eda_scan:
  trial_build_eda bi = FST (FOLDL trial_effect_scan (FEMPTY, empty_effect_track)
    (FILTER (\i. ~is_pseudo i.inst_opcode) bi))
Proof
  simp[trial_build_eda_def] >>
  AP_TERM_TAC >> AP_THM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM] >> Cases >> gen_tac >>
  rename1 `trial_effect_scan (m,et) i` >>
  Cases_on `trial_compute_effect_deps et i` >> simp[trial_effect_scan_def]
QED

Triviality trial_effect_scan_sources:
  !rest pre m et k ds d.
    trial_effect_track_prefix pre et /\
    FLOOKUP (FST (FOLDL trial_effect_scan (m, et) rest)) k = SOME ds /\
    MEM d ds ==>
    FLOOKUP m k = SOME ds \/
    ?a x b. rest = a ++ x::b /\ x.inst_id = k /\ MEM d (pre ++ a)
Proof
  Induct >- simp[] >> rpt gen_tac >> strip_tac >>
  fs[Once FOLDL, trial_effect_scan_def] >>
  first_x_assum (qspecl_then
    [`pre ++ [h]`, `m |+ (h.inst_id, FST (trial_compute_effect_deps et h))`,
     `SND (trial_compute_effect_deps et h)`, `k`, `ds`, `d`] mp_tac) >>
  impl_tac >- simp[trial_effect_track_step] >>
  strip_tac
  >- (gvs[FLOOKUP_UPDATE] >> Cases_on `h.inst_id = k` >> gvs[] >>
      disj2_tac >> qexistsl [`[]`, `h`, `rest`] >>
      simp[] >> metis_tac[trial_effect_dep_in_prefix]) >>
  disj2_tac >> qexistsl [`h::a`, `x`, `b`] >> gvs[APPEND_ASSOC]
QED

Theorem trial_dft_eda_sources:
  FLOOKUP (trial_dft_eda bi) k = SOME ds /\ MEM d ds ==>
  ?a x b. FILTER (\i. ~is_pseudo i.inst_opcode) bi = a ++ x::b /\
          x.inst_id = k /\ MEM d a
Proof
  simp[trial_dft_eda_def] >> strip_tac >>
  drule_all add_abort_run_deps_sources >> strip_tac >-
    (mp_tac (Q.SPECL [`FILTER (\i. ~is_pseudo i.inst_opcode) bi`, `[]`,
                     `FEMPTY`, `empty_effect_track`, `k`, `ds'`, `d`]
      trial_effect_scan_sources) >>
     gvs[trial_build_eda_scan, trial_effect_track_prefix_def,
         empty_effect_track_def, et_get_reads_def]) >>
  metis_tac[]
QED

Theorem trial_dft_eda_wf:
  eda_wf (trial_dft_eda bi) bi
Proof
  simp[eda_wf_def] >> rpt strip_tac >>
  drule_all trial_dft_eda_sources >> strip_tac >>
  `MEM dep (FILTER (\i. ~is_pseudo i.inst_opcode) bi)` by simp[] >>
  gvs[MEM_FILTER]
QED

Theorem trial_dft_eda_deps_backward:
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
  MEM inst bi /\ ~is_pseudo inst.inst_opcode /\
  FLOOKUP (trial_dft_eda bi) inst.inst_id = SOME ds /\ MEM dep ds ==>
  ?i j. i < j /\ j < LENGTH bi /\ i < LENGTH bi /\
        EL i bi = dep /\ EL j bi = inst
Proof
  strip_tac >> drule_all trial_dft_eda_sources >> strip_tac >>
  `MEM x (FILTER (\i. ~is_pseudo i.inst_opcode) bi)` by simp[] >>
  `x = inst` by metis_tac[all_distinct_map_mem_inj, MEM_FILTER] >>
  `?i. i < LENGTH a /\ EL i a = dep` by metis_tac[MEM_EL] >>
  qspecl_then [`\i. ~is_pseudo i.inst_opcode`, `bi`, `i`, `LENGTH a`]
    mp_tac filter_el_mono >>
  simp[EL_APPEND1, EL_APPEND2] >> strip_tac >>
  qexistsl [`i'`, `j'`] >> simp[]
QED

Theorem trial_dft_eda_topo_compatible:
  bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  np_defs_before_uses bb.bb_instructions ==>
  eda_topo_compatible bb.bb_instructions (trial_dft_eda bb.bb_instructions) order
Proof
  strip_tac >> qabbrev_tac `bi = bb.bb_instructions` >>
  `eda_topo_compatible bi (build_eda bi) order` by
    (irule eda_topo_compatible_gen_weak_plain >> gvs[bb_well_formed_def]) >>
  gvs[eda_topo_compatible_def, inst_all_deps_def] >> rpt strip_tac >>
  Cases_on `MEM dep (inst_data_deps bi order inst)`
  >- (first_x_assum irule >> simp[]) >>
  Cases_on `FLOOKUP (trial_dft_eda bi) inst.inst_id` >> gvs[] >>
  metis_tac[trial_dft_eda_deps_backward]
QED

Definition trial_effects_independent_def:
  trial_effects_independent op1 op2 <=>
    DISJOINT (window_write_effects op1) (read_effects op2 UNION window_write_effects op2) /\
    DISJOINT (window_write_effects op2) (read_effects op1 UNION window_write_effects op1)
End

(* The effect-order argument of dftScheduleOrder with the trial write mask. *)
Triviality trial_compute_effect_last_write:
  FLOOKUP (SND (trial_compute_effect_deps et inst)).et_last_write eff =
    if MEM eff (effects_to_list (window_write_effects inst.inst_opcode))
    then SOME inst else FLOOKUP et.et_last_write eff
Proof
  simp[trial_compute_effect_deps_def, read_foldl_last_write,
       write_effect_fold_lookup]
QED

Triviality trial_compute_effect_reads:
  MEM r (et_get_reads (SND (trial_compute_effect_deps et inst)) eff) <=>
    (~MEM eff (effects_to_list (window_write_effects inst.inst_opcode)) /\
       MEM r (et_get_reads et eff)) \/
    (MEM eff (effects_to_list (read_effects inst.inst_opcode)) /\ r = inst)
Proof
  simp[trial_compute_effect_deps_def, read_effect_fold_reads,
       write_effect_fold_reads] >>
  IF_CASES_TAC >> simp[]
QED

Triviality trial_compute_effect_write_dep:
  MEM eff (effects_to_list (window_write_effects inst.inst_opcode)) /\
  (MEM d (et_get_reads et eff) \/
   FLOOKUP et.et_last_write eff = SOME d) ==>
  MEM d (FST (trial_compute_effect_deps et inst))
Proof
  strip_tac >>
  simp[trial_compute_effect_deps_def, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  disj1_tac >> qexists `eff` >> simp[] >>
  Cases_on `FLOOKUP et.et_last_write eff` >> gvs[]
QED

Triviality trial_compute_effect_read_dep:
  MEM eff (effects_to_list (read_effects inst.inst_opcode)) /\
  FLOOKUP et.et_last_write eff = SOME d /\
  d.inst_id <> inst.inst_id ==>
  MEM d (FST (trial_compute_effect_deps et inst))
Proof
  rpt strip_tac >>
  Cases_on `MEM eff (effects_to_list (window_write_effects inst.inst_opcode))`
  >- (irule trial_compute_effect_write_dep >> metis_tac[]) >>
  simp[trial_compute_effect_deps_def, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  disj2_tac >> qexists `eff` >> simp[]
QED

(* A writer frontier summarizes all preceding writers; a reader either remains
   active or has already been ordered before the writer that cleared it. *)
Definition trial_effect_history_def:
  trial_effect_history R prefix et <=>
    (!eff w. MEM w prefix /\
       MEM eff (effects_to_list (window_write_effects w.inst_opcode)) ==>
       ?last. FLOOKUP et.et_last_write eff = SOME last /\
         (w.inst_id = last.inst_id \/ R w.inst_id last.inst_id)) /\
    (!eff r. MEM r prefix /\
       MEM eff (effects_to_list (read_effects r.inst_opcode)) ==>
       MEM r (et_get_reads et eff) \/
       ?last. FLOOKUP et.et_last_write eff = SOME last /\
         R r.inst_id last.inst_id) /\
    (!eff w. FLOOKUP et.et_last_write eff = SOME w ==>
       MEM w prefix /\ MEM eff (effects_to_list (window_write_effects w.inst_opcode))) /\
    (!eff r. MEM r (et_get_reads et eff) ==>
       MEM r prefix /\ MEM eff (effects_to_list (read_effects r.inst_opcode)))
End

Triviality trial_effect_history_empty:
  trial_effect_history R [] empty_effect_track
Proof
  simp[trial_effect_history_def, empty_effect_track_def, et_get_reads_def,
       finite_mapTheory.FLOOKUP_EMPTY]
QED

Triviality trial_effect_history_write_conflict:
  trial_effect_history R prefix et /\ transitive R /\
  (!d. MEM d (FST (trial_compute_effect_deps et inst)) ==>
       R d.inst_id inst.inst_id) /\
  MEM x prefix /\
  MEM eff (effects_to_list (window_write_effects inst.inst_opcode)) /\
  (MEM eff (effects_to_list (window_write_effects x.inst_opcode)) \/
   MEM eff (effects_to_list (read_effects x.inst_opcode))) ==>
  R x.inst_id inst.inst_id
Proof
  simp[trial_effect_history_def, relationTheory.transitive_def] >>
  rpt strip_tac >>
  metis_tac[trial_compute_effect_write_dep]
QED

Triviality trial_effect_history_read_conflict:
  trial_effect_history R prefix et /\ transitive R /\
  (!d. MEM d (FST (trial_compute_effect_deps et inst)) ==>
       R d.inst_id inst.inst_id) /\
  (!d. MEM d prefix ==> d.inst_id <> inst.inst_id) /\
  MEM x prefix /\
  MEM eff (effects_to_list (read_effects inst.inst_opcode)) /\
  MEM eff (effects_to_list (window_write_effects x.inst_opcode)) ==>
  R x.inst_id inst.inst_id
Proof
  simp[trial_effect_history_def, relationTheory.transitive_def] >>
  rpt strip_tac >>
  metis_tac[trial_compute_effect_read_dep]
QED

Triviality trial_effect_history_conflict:
  trial_effect_history R prefix et /\ transitive R /\
  (!d. MEM d (FST (trial_compute_effect_deps et inst)) ==>
       R d.inst_id inst.inst_id) /\
  (!d. MEM d prefix ==> d.inst_id <> inst.inst_id) /\
  MEM x prefix /\
  ~trial_effects_independent x.inst_opcode inst.inst_opcode ==>
  R x.inst_id inst.inst_id
Proof
  `!eff s. MEM eff (effects_to_list s) <=> eff IN s` by
    (rpt gen_tac >> once_rewrite_tac[effects_to_list_def] >>
     simp_tac pure_ss [MEM_FILTER] >> Cases_on `eff` >> simp[]) >>
  simp[trial_effects_independent_def, pred_setTheory.DISJOINT_DEF,
       pred_setTheory.EXTENSION, pred_setTheory.IN_INTER,
       pred_setTheory.IN_UNION, pred_setTheory.NOT_IN_EMPTY] >>
  metis_tac[trial_effect_history_write_conflict, trial_effect_history_read_conflict]
QED

Triviality trial_effect_history_step:
  trial_effect_history R prefix et /\ transitive R /\
  (!d. MEM d (FST (trial_compute_effect_deps et inst)) ==>
       R d.inst_id inst.inst_id) ==>
  trial_effect_history R (prefix ++ [inst]) (SND (trial_compute_effect_deps et inst))
Proof
  rpt strip_tac >>
  `!eff x. MEM x prefix /\
     MEM eff (effects_to_list (window_write_effects inst.inst_opcode)) /\
     (MEM eff (effects_to_list (window_write_effects x.inst_opcode)) \/
      MEM eff (effects_to_list (read_effects x.inst_opcode))) ==>
     R x.inst_id inst.inst_id` by
    metis_tac[trial_effect_history_write_conflict] >>
  qpat_x_assum `trial_effect_history _ _ _` mp_tac >>
  simp[trial_effect_history_def] >> strip_tac >>
  simp[trial_effect_history_def, MEM_APPEND] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      Cases_on `MEM eff (effects_to_list (window_write_effects inst.inst_opcode))` >>
      simp[trial_compute_effect_last_write] >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      Cases_on `MEM eff (effects_to_list (window_write_effects inst.inst_opcode))` >>
      simp[trial_compute_effect_reads, trial_compute_effect_last_write] >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >>
      Cases_on `MEM eff (effects_to_list (window_write_effects inst.inst_opcode))` >>
      simp[trial_compute_effect_last_write] >> metis_tac[]) >>
  rpt gen_tac >> simp[trial_compute_effect_reads] >> metis_tac[]
QED

Triviality trial_effect_scan_lookup_preserved:
  !suffix acc et k.
    ~MEM k (MAP (\i. i.inst_id) suffix) ==>
    FLOOKUP (FST (FOLDL trial_effect_scan (acc, et) suffix)) k =
    FLOOKUP acc k
Proof
  Induct >> simp[trial_effect_scan_def] >> rpt strip_tac >>
  first_x_assum (qspecl_then
    [`acc |+ (h.inst_id, FST (trial_compute_effect_deps et h))`,
     `SND (trial_compute_effect_deps et h)`, `k`] mp_tac) >>
  simp[finite_mapTheory.FLOOKUP_UPDATE]
QED

Triviality trial_effect_scan_lookup_source:
  FLOOKUP (FST (FOLDL trial_effect_scan (acc, et) prefix)) k = SOME ds ==>
  MEM k (MAP (\i. i.inst_id) prefix) \/ FLOOKUP acc k = SOME ds
Proof
  Cases_on `MEM k (MAP (\i. i.inst_id) prefix)` >>
  simp[trial_effect_scan_lookup_preserved]
QED

Triviality trial_effect_scan_history:
  !suffix prefix acc et R.
    ALL_DISTINCT (MAP (\i. i.inst_id) (prefix ++ suffix)) /\
    trial_effect_history R prefix et /\ transitive R /\
    (!k ds d.
       FLOOKUP (FST (FOLDL trial_effect_scan (acc, et) suffix)) k = SOME ds /\
       MEM d ds ==> R d.inst_id k) ==>
    trial_effect_history R (prefix ++ suffix)
      (SND (FOLDL trial_effect_scan (acc, et) suffix))
Proof
  Induct >> simp[trial_effect_scan_def] >> rpt gen_tac >> strip_tac >>
  `~MEM h.inst_id (MAP (\i. i.inst_id) suffix)` by
    gvs[ALL_DISTINCT_APPEND] >>
  `!d. MEM d (FST (trial_compute_effect_deps et h)) ==> R d.inst_id h.inst_id` by
    (rpt strip_tac >>
     qpat_x_assum `!k ds d. _` (qspecl_then
       [`h.inst_id`, `FST (trial_compute_effect_deps et h)`, `d`] mp_tac) >>
     simp[trial_effect_scan_lookup_preserved, finite_mapTheory.FLOOKUP_UPDATE]) >>
  `trial_effect_history R (prefix ++ [h]) (SND (trial_compute_effect_deps et h))` by
    (irule trial_effect_history_step >> simp[]) >>
  first_x_assum (qspecl_then
    [`prefix ++ [h]`, `acc |+ (h.inst_id, FST (trial_compute_effect_deps et h))`,
     `SND (trial_compute_effect_deps et h)`, `R`] mp_tac) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Triviality trial_effect_scan_prefix_history:
  ALL_DISTINCT (MAP (\i. i.inst_id) (prefix ++ suffix)) /\ transitive R /\
  FOLDL trial_effect_scan (FEMPTY, empty_effect_track) prefix =
    (acc, et) /\
  (!k ds d.
    FLOOKUP (FST (FOLDL trial_effect_scan (acc, et) suffix)) k = SOME ds /\
    MEM d ds ==> R d.inst_id k) ==>
  trial_effect_history R prefix et
Proof
  rpt strip_tac >>
  `!k ds. FLOOKUP acc k = SOME ds ==>
           MEM k (MAP (\i. i.inst_id) prefix)` by
    (rpt strip_tac >>
     qspecl_then [`prefix`, `FEMPTY`, `empty_effect_track`, `k`, `ds`]
       mp_tac (Q.GENL [`prefix`, `acc`, `et`, `k`, `ds`] trial_effect_scan_lookup_source) >>
     simp[]) >>
  `!k ds d. FLOOKUP acc k = SOME ds /\ MEM d ds ==> R d.inst_id k` by
    (rpt strip_tac >>
     `~MEM k (MAP (\i. i.inst_id) suffix)` by
       (gvs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
     qpat_x_assum `!k ds d. _` (qspecl_then [`k`, `ds`, `d`] mp_tac) >>
     simp[trial_effect_scan_lookup_preserved]) >>
  qspecl_then [`prefix`, `[]`] mp_tac trial_effect_scan_history >>
  disch_then (qspecl_then [`FEMPTY`, `empty_effect_track`, `R`] mp_tac) >>
  gvs[trial_effect_history_empty, ALL_DISTINCT_APPEND]
QED

Triviality trial_effect_scan_conflict:
  ALL_DISTINCT (MAP (\i. i.inst_id) (prefix ++ inst::suffix)) /\ transitive R /\
  (!k ds d.
    FLOOKUP (FST (FOLDL trial_effect_scan
      (FEMPTY, empty_effect_track) (prefix ++ inst::suffix))) k = SOME ds /\
    MEM d ds ==> R d.inst_id k) /\
  MEM x prefix /\ ~trial_effects_independent x.inst_opcode inst.inst_opcode ==>
  R x.inst_id inst.inst_id
Proof
  rpt strip_tac >>
  Cases_on `FOLDL trial_effect_scan (FEMPTY, empty_effect_track) prefix` >>
  rename1 `_ = (acc, et)` >>
  `trial_effect_history R prefix et` by
    (irule trial_effect_scan_prefix_history >> simp[] >>
     qexists `inst::suffix` >>
     gvs[FOLDL_APPEND]) >>
  `~MEM inst.inst_id (MAP (\i. i.inst_id) suffix)` by
    gvs[ALL_DISTINCT_APPEND] >>
  `!d. MEM d (FST (trial_compute_effect_deps et inst)) ==> R d.inst_id inst.inst_id` by
    (rpt strip_tac >>
     qpat_x_assum `!k ds d. _` (qspecl_then
       [`inst.inst_id`, `FST (trial_compute_effect_deps et inst)`, `d`] mp_tac) >>
     simp[FOLDL_APPEND, trial_effect_scan_def, trial_effect_scan_lookup_preserved,
          finite_mapTheory.FLOOKUP_UPDATE]) >>
  irule trial_effect_history_conflict >> simp[] >>
  qexistsl [`et`, `prefix`] >> simp[] >>
  gvs[ALL_DISTINCT_APPEND, MEM_MAP] >> metis_tac[]
QED

Definition trial_dft_body_def:
  trial_dft_body order bi =
    schedule_from_entries bi order (trial_dft_eda bi)
      (build_offspring_map bi order) (entry_instructions bi order (trial_dft_eda bi))
End

Theorem trial_dft_block_body:
  (trial_dft_block order bb).bb_instructions =
  FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions ++
  trial_dft_body order bb.bb_instructions
Proof
  simp[trial_dft_block_def, trial_dft_body_def]
QED

Theorem trial_dft_body_valid:
  bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  np_defs_before_uses bb.bb_instructions ==>
  EVERY (from_block bb.bb_instructions) (trial_dft_body order bb.bb_instructions) /\
  PERM (MAP (\i. i.inst_id) (trial_dft_body order bb.bb_instructions))
       (MAP (\i. i.inst_id) (FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions)) /\
  output_eda_before (trial_dft_eda bb.bb_instructions) (trial_dft_body order bb.bb_instructions) /\
  output_producer_before bb.bb_instructions (trial_dft_body order bb.bb_instructions)
Proof
  strip_tac >> drule_all (Q.SPEC `order` (Q.GEN `order` trial_dft_eda_topo_compatible)) >>
  strip_tac >> qabbrev_tac `bi = bb.bb_instructions` >>
  `bi <> [] /\ (!k. k < LENGTH bi /\ is_terminator (EL k bi).inst_opcode ==>
       k = PRE (LENGTH bi))` by fs[bb_well_formed_def, Abbr `bi`] >>
  `EVERY (\i. from_block bi i /\ ~is_pseudo i.inst_opcode)
    (trial_dft_body order bi)` by
    (simp[EVERY_MEM, trial_dft_body_def] >> rpt strip_tac >>
     metis_tac[schedule_output_from_block, trial_dft_eda_wf, entry_instructions_mem]) >>
  conj_tac >- fs[EVERY_MEM] >> conj_tac
  >- (match_mp_tac PERM_ALL_DISTINCT >>
      conj_tac >-
        (simp[trial_dft_body_def] >> irule schedule_output_all_distinct >>
         simp[trial_dft_eda_wf, entry_instructions_mem]) >>
      conj_tac >- metis_tac[all_distinct_map_filter] >>
      simp[MEM_MAP, MEM_FILTER] >> rpt gen_tac >> eq_tac >> strip_tac
      >- (gvs[EVERY_MEM] >> res_tac >>
          gvs[from_block_def] >> metis_tac[flip_operands_inst_id]) >>
      `MEM i.inst_id (MAP (\j. j.inst_id) (trial_dft_body order bi))` by
        (simp[trial_dft_body_def] >> irule schedule_output_complete >>
         gvs[trial_dft_eda_wf, bb_well_formed_def, Abbr `bi`]) >>
      fs[MEM_MAP] >> metis_tac[]) >>
  simp[trial_dft_body_def] >> conj_tac
  >- (irule schedule_output_eda_before >> simp[trial_dft_eda_wf, entry_instructions_mem]) >>
  irule schedule_output_producer_before >> simp[trial_dft_eda_wf, entry_instructions_mem]
QED

Triviality trial_body_eda_edge:
  output_eda_before (trial_dft_eda bi) sched /\
  PERM (MAP (\i. i.inst_id) sched) (MAP (\i. i.inst_id) (FILTER (\i. ~is_pseudo i.inst_opcode) bi)) /\
  FLOOKUP (trial_build_eda bi) k = SOME ds /\ MEM d ds ==>
  id_before (MAP (\i. i.inst_id) sched) d.inst_id k
Proof
  strip_tac >>
  `?ds'. FLOOKUP (trial_dft_eda bi) k = SOME ds' /\ MEM d ds'` by
    metis_tac[trial_dft_eda_def, add_abort_run_deps_mono] >>
  drule_all trial_dft_eda_sources >> strip_tac >>
  `MEM d (FILTER (\i. ~is_pseudo i.inst_opcode) bi) /\
   MEM k (MAP (\i. i.inst_id) (FILTER (\i. ~is_pseudo i.inst_opcode) bi))` by simp[] >>
  `~is_pseudo d.inst_opcode` by fs[MEM_FILTER] >>
  `MEM k (MAP (\i. i.inst_id) sched)` by metis_tac[PERM_MEM_EQ] >>
  `?j. j < LENGTH sched /\ (EL j sched).inst_id = k` by
    (gvs[MEM_EL, EL_MAP] >> metis_tac[]) >>
  fs[output_eda_before_def] >>
  first_x_assum (qspecl_then [`j`, `d`] mp_tac) >> simp[] >> strip_tac >>
  simp[id_before_def] >> qexistsl [`m`, `j`] >> simp[EL_MAP]
QED

Theorem trial_dft_body_effect_order:
  bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  np_defs_before_uses bb.bb_instructions /\
  MEM x bb.bb_instructions /\ MEM y bb.bb_instructions /\
  ~is_pseudo x.inst_opcode /\ ~is_pseudo y.inst_opcode /\
  id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id y.inst_id /\
  ~trial_effects_independent x.inst_opcode y.inst_opcode ==>
  id_before (MAP (\i. i.inst_id) (trial_dft_body order bb.bb_instructions)) x.inst_id y.inst_id
Proof
  strip_tac >> drule_all trial_dft_body_valid >>
  disch_then (qspec_then `order` strip_assume_tac) >>
  qabbrev_tac `bi = bb.bb_instructions` >>
  qabbrev_tac `nps = FILTER (\i. ~is_pseudo i.inst_opcode) bi` >>
  qabbrev_tac `ids = MAP (\i. i.inst_id) (trial_dft_body order bi)` >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) nps) /\ ALL_DISTINCT ids` by
    (conj_asm1_tac >- metis_tac[all_distinct_map_filter, Abbr `nps`] >>
     metis_tac[ALL_DISTINCT_PERM, PERM_SYM]) >>
  `MEM x nps /\ MEM y nps /\ id_before (MAP (\i. i.inst_id) nps) x.inst_id y.inst_id` by
    simp[Abbr `nps`, MEM_FILTER, id_before_non_pseudo] >>
  drule_all id_before_map_split >> strip_tac >>
  irule trial_effect_scan_conflict >>
  simp[relationTheory.transitive_def] >>
  conj_tac >- metis_tac[id_before_trans] >>
  qexistsl [`prefix`, `suffix`] >>
  `trial_build_eda bi =
   FST (FOLDL trial_effect_scan (FEMPTY, empty_effect_track) (prefix ++ y::suffix))` by
    (simp[trial_build_eda_scan] >> metis_tac[Abbr `nps`]) >>
  qpat_assum `trial_build_eda bi = _` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  conj_tac
  >- (rpt strip_tac >> simp[Abbr `ids`] >>
      qmatch_goalsub_abbrev_tac `id_before (MAP _ sched)` >>
      match_mp_tac (Q.INST [`bi` |-> `bi`, `ds` |-> `ds`, `sched` |-> `sched`]
        trial_body_eda_edge) >> simp[GSYM (Abbr `nps`)]) >>
  qpat_x_assum `ALL_DISTINCT (MAP _ nps)` mp_tac >>
  qpat_assum `nps = prefix ++ y::suffix` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  simp[]
QED

Theorem trial_dft_body_data_order:
  bb_well_formed bb /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  np_defs_before_uses bb.bb_instructions /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
  MEM x bb.bb_instructions /\ MEM y bb.bb_instructions /\
  ~is_pseudo x.inst_opcode /\ ~is_pseudo y.inst_opcode /\
  ~DISJOINT (set (inst_defs x)) (set (inst_uses y)) ==>
  id_before
    (MAP (\i. i.inst_id)
      (trial_dft_body order bb.bb_instructions))
    x.inst_id y.inst_id
Proof
  rpt strip_tac >>
  drule_all trial_dft_body_valid >>
  disch_then (qspec_then `order` strip_assume_tac) >>
  qmatch_goalsub_abbrev_tac `MAP (\i. i.inst_id) sched_out` >>
  `MEM y.inst_id (MAP (\i. i.inst_id) sched_out)` by
    (drule sortingTheory.PERM_MEM_EQ >>
     disch_then (qspec_then `y.inst_id` mp_tac) >> simp[MEM_MAP, MEM_FILTER] >>
     metis_tac[]) >>
  gvs[MEM_MAP] >> rename1 `MEM y' sched_out` >>
  `y' = y \/ y' = flip_operands y` by
    (irule from_block_id_cases >> simp[] >>
     qexists_tac `bb.bb_instructions` >> gvs[EVERY_MEM]) >>
  `set (inst_uses y') = set (inst_uses y)` by gvs[flip_operands_order_fields] >>
  `?v. MEM v x.inst_outputs /\ MEM (Var v) y'.inst_operands` by
    (gvs[inst_defs_def, pred_setTheory.DISJOINT_DEF,
         pred_setTheory.EXTENSION, inst_uses_def, MEM_operand_vars_iff] >>
     metis_tac[]) >>
  `producing_inst bb.bb_instructions v = SOME x` by
    metis_tac[producing_inst_distinct_outputs] >>
  qpat_x_assum `MEM y' sched_out` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  gvs[output_producer_before_def] >>
  first_x_assum (qspecl_then [`n`, `v`, `x`] mp_tac) >> simp[] >> strip_tac >>
  `m < LENGTH sched_out` by decide_tac >>
  simp[id_before_def] >> qexistsl [`m`, `n`] >> simp[EL_MAP]
QED

Theorem trial_dft_body_root_order:
  bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  np_defs_before_uses bb.bb_instructions /\
  MEM a bb.bb_instructions /\ MEM x bb.bb_instructions /\
  ~is_pseudo a.inst_opcode /\ ~is_pseudo x.inst_opcode /\
  a.inst_outputs = [] /\ read_effects a.inst_opcode = empty_effects /\
  window_write_effects a.inst_opcode = empty_effects /\
  id_before (MAP (\i. i.inst_id) bb.bb_instructions) a.inst_id x.inst_id ==>
  id_before (MAP (\i. i.inst_id) (trial_dft_body order bb.bb_instructions))
    a.inst_id x.inst_id
Proof
  strip_tac >> drule_all trial_dft_body_valid >>
  disch_then (qspec_then `order` strip_assume_tac) >>
  `MEM x.inst_id (MAP (\i. i.inst_id)
     (FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions))` by
    (simp[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `MEM x.inst_id (MAP (\i. i.inst_id) (trial_dft_body order bb.bb_instructions))` by
    metis_tac[PERM_MEM_EQ] >>
  `~MEM a.inst_opcode [CREATE; CREATE2]` by
    (strip_tac >> gvs[read_effects_def, all_effects_def, empty_effects_def]) >>
  `write_effects a.inst_opcode = empty_effects` by
    fs[window_write_effects_def] >>
  simp[trial_dft_body_def] >> irule schedule_root_cut_before >>
  simp[trial_dft_eda_wf, trial_dft_eda_topo_compatible, root_is_entry_gen,
       GSYM trial_dft_body_def]
QED

Theorem trial_dft_body_window_dep_order:
  bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  np_defs_before_uses bb.bb_instructions /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
  MEM i bb.bb_instructions /\ MEM x bb.bb_instructions /\
  ~is_pseudo i.inst_opcode /\ ~is_pseudo x.inst_opcode /\
  id_before (MAP (\i. i.inst_id) bb.bb_instructions) i.inst_id x.inst_id /\
  window_dependent (set i.inst_outputs) (read_effects i.inst_opcode)
    (window_write_effects i.inst_opcode) x ==>
  id_before (MAP (\j. j.inst_id) (trial_dft_body order bb.bb_instructions))
    i.inst_id x.inst_id
Proof
  simp[window_dependent_def] >> rpt strip_tac
  >- (drule_all (SIMP_RULE bool_ss [inst_defs_def] trial_dft_body_data_order) >> simp[]) >>
  `~trial_effects_independent i.inst_opcode x.inst_opcode` by
    (simp[trial_effects_independent_def] >> metis_tac[DISJOINT_SYM]) >>
  drule_all trial_dft_body_effect_order >> simp[]
QED
