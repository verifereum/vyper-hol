Theory simplifyCfgResolveDataMap
Ancestors
  o2DataLabelRefs
  simplifyCfgLabelProps unitLabelMapIdentity unitLabelMap
  o2ScfgDjumpLayout o2DataLayout o2DataLayoutProofs alist list pair pred_set

Triviality relabel_label_step:
  relabel_label ((source,target)::log) l = relabel_label log (if l = source then target else l)
Proof
  simp[relabel_label_def]
QED

Theorem chronological_relabel_equates_endpoints:
  !log a b. chronological_label_map log /\ MEM (a,b) log ==>
    relabel_label log a = relabel_label log b
Proof
  Induct >- simp[] >> Cases_on `h` >>
  simp[chronological_label_map_def, relabel_label_step] >> rpt strip_tac
  >- gvs[] >>
  `a <> q /\ b <> q` by (fs[MEM_MAP] >> metis_tac[FST, SND]) >>
  simp[] >> metis_tac[]
QED

Triviality chronological_relabel_terminal:
  !log l. chronological_label_map log ==>
    ~MEM (relabel_label log l) (MAP FST log)
Proof
  Induct >- simp[] >> Cases_on `h` >>
  rename1 `chronological_label_map ((source,target)::log)` >>
  simp[chronological_label_map_def, relabel_label_step] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `start = if l = source then target else l` >>
  mp_tac (Q.SPECL [`log`, `start`]
    (Q.INST [`labels` |-> `COMPL {source}`] relabel_label_in_set)) >>
  simp[EVERY_MEM, IN_COMPL, Abbr `start`] >> fs[MEM_MAP] >> metis_tac[]
QED

Triviality resolved_fuel_is_chronological_relabel:
  chronological_label_map log ==>
  !fuel seen l terminal. resolve_label_fuel log seen fuel l = SOME terminal ==>
    terminal = relabel_label log l
Proof
  strip_tac >> Induct
  >- (rpt gen_tac >> Cases_on `ALOOKUP log l` >>
      simp[resolve_label_fuel_def] >> metis_tac[ALOOKUP_NONE, o2DataLabelRefsTheory.relabel_label_avoids_sources]) >>
  rpt gen_tac >> Cases_on `ALOOKUP log l` >>
  simp[resolve_label_fuel_def, AllCaseEqs()] >> strip_tac
  >- metis_tac[ALOOKUP_NONE, o2DataLabelRefsTheory.relabel_label_avoids_sources] >>
  metis_tac[ALOOKUP_MEM, chronological_relabel_equates_endpoints]
QED

Triviality resolved_entries_are_chronological_relabels:
  chronological_label_map log ==>
  !entries rs. resolve_label_entries log fuel entries = SOME rs ==>
    rs = MAP (\entry. (FST entry, relabel_label log (FST entry))) entries
Proof
  strip_tac >> Induct >- simp[resolve_label_entries_def] >>
  Cases_on `h` >> simp[resolve_label_entries_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> metis_tac[resolved_fuel_is_chronological_relabel]
QED

Triviality resolved_relabels_are_single_lookup:
  !rs l. EVERY (\entry. ~MEM (SND entry) (MAP FST rs)) rs ==>
    relabel_label rs l = case ALOOKUP rs l of NONE => l | SOME dst => dst
Proof
  Induct >- simp[ALOOKUP_def] >> Cases_on `h` >>
  simp[relabel_label_step, ALOOKUP_def] >>
  rpt gen_tac >> strip_tac >>
  IF_CASES_TAC >- simp[o2DataLabelRefsTheory.relabel_label_avoids_sources] >>
  simp[] >> first_x_assum irule >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem resolve_chronological_relabel:
  chronological_label_map log /\ resolve_label_map log = SOME resolved ==>
  relabel_label resolved l = relabel_label log l
Proof
  simp[resolve_label_map_def, AllCaseEqs()] >> strip_tac >>
  `resolved = MAP (\entry. (FST entry,relabel_label log (FST entry))) log` by
    metis_tac[resolved_entries_are_chronological_relabels] >>
  `MAP FST resolved = MAP FST log` by simp[MAP_MAP_o, combinTheory.o_DEF, SF ETA_ss] >>
  `EVERY (\entry. ~MEM (SND entry) (MAP FST resolved)) resolved` by
    (simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] >> metis_tac[chronological_relabel_terminal, MEM_MAP]) >>
  drule_then (qspec_then `l` SUBST1_TAC) resolved_relabels_are_single_lookup >>
  Cases_on `ALOOKUP resolved l` >> simp[]
  >- metis_tac[ALOOKUP_NONE, o2DataLabelRefsTheory.relabel_label_avoids_sources] >>
  drule ALOOKUP_MEM >> fs[MEM_MAP] >> metis_tac[]
QED
