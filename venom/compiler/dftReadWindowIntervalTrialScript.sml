Theory dftReadWindowIntervalTrial
Ancestors decodeAbortDefs dftReadWindowAbortTrial dftScheduleOrder
  dftStructural dftDefs dftTopoSort venomWf venomInst venomEffects
  list arithmetic sorting finite_map

Triviality abort_deps_at_output_indices:
  output_eda_before eda out /\ u < LENGTH out /\
  FLOOKUP eda (EL u out).inst_id = SOME ds /\ MEM dep ds /\
  ~is_pseudo dep.inst_opcode ==>
  id_before (MAP (\i. i.inst_id) out) dep.inst_id (EL u out).inst_id
Proof
  simp[output_eda_before_def] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!k d. _` (qspecl_then [`u`,`dep`] mp_tac) >>
  simp[] >> strip_tac >>
  `m < LENGTH out` by metis_tac[LESS_TRANS] >>
  simp[id_before_def] >> qexistsl_tac [`m`,`u`] >> simp[EL_MAP]
QED

Theorem read_window_assert_abort_deps_before_read:
  bb_well_formed bb /\
  bi = bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
  non_pseudo_defs_before_uses bi /\
  EVERY inst_wf bi /\
  read_window_anchored bi k m /\ k < p /\ p <= m /\
  (EL p bi).inst_opcode = ASSERT /\
  ((!i. i < k ==> dft_abort_kind (EL i bi).inst_opcode = NoFail \/
                  dft_abort_kind (EL i bi).inst_opcode = CanRevert) \/
   (?j. j < k /\ (EL j bi).inst_opcode = ASSERT /\
        !i. j < i /\ i < k ==> dft_abort_kind (EL i bi).inst_opcode = NoFail \/
                               dft_abort_kind (EL i bi).inst_opcode = CanRevert)) /\
  FLOOKUP (dft_eda bi) (EL p bi).inst_id = SOME ds /\ MEM dep ds ==>
  id_before
    (MAP (\i. i.inst_id)
      (FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions))
    dep.inst_id (EL k bi).inst_id
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all read_window_assert_abort_deps >> strip_tac
  >- metis_tac[optionTheory.SOME_11, MEM] >>
  `k < LENGTH bi /\ j < LENGTH bi` by
    metis_tac[read_window_anchored_def, LESS_TRANS] >>
  `id_before (MAP (\i. i.inst_id) bi) (EL j bi).inst_id (EL k bi).inst_id` by
    (simp[id_before_def] >> qexistsl_tac [`j`,`k`] >> gvs[EL_MAP]) >>
  `MEM (EL j bi) bi /\ MEM (EL k bi) bi` by metis_tac[EL_MEM] >>
  `(EL j bi).inst_outputs = []` by
    (qpat_x_assum `EVERY inst_wf bi`
       (qspec_then `j` mp_tac o REWRITE_RULE [EVERY_EL]) >>
     gvs[inst_wf_def]) >>
  `~is_pseudo (EL j bi).inst_opcode /\ ~is_pseudo (EL k bi).inst_opcode` by
    gvs[read_window_anchored_def, is_pseudo_def] >>
  qabbrev_tac `out = FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions` >>
  `id_before (MAP (\i. i.inst_id) out) (EL j bi).inst_id (EL k bi).inst_id` by
    (qpat_assum `Abbrev (out = _)`
       (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     irule dft_block_suffix_root_order >> simp[read_effects_def, write_effects_def] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) out)` by
    (`ALL_DISTINCT (MAP (\i. i.inst_id) (FILTER (\i. ~is_pseudo i.inst_opcode) bi))` by
       metis_tac[dftPipelineInvarTheory.all_distinct_map_filter] >>
     `PERM (MAP (\i. i.inst_id) out)
        (MAP (\i. i.inst_id) (FILTER (\i. ~is_pseudo i.inst_opcode) bi))` by
       (simp[Abbr `out`] >> metis_tac[dft_block_suffix_structure]) >>
     metis_tac[ALL_DISTINCT_PERM]) >>
  `output_eda_before (dft_eda bi) out` by
    (simp[Abbr `out`] >> metis_tac[dft_block_suffix_dft_eda]) >>
  `~is_pseudo dep.inst_opcode` by metis_tac[dft_eda_wf, eda_wf_def] >>
  `?u. u < LENGTH out /\ (EL u out).inst_id = (EL j bi).inst_id` by
    (qpat_assum `id_before (MAP _ out) _ _` (strip_assume_tac o MATCH_MP id_before_mem) >>
     gvs[MEM_MAP, MEM_EL] >> metis_tac[]) >>
  `id_before (MAP (\i. i.inst_id) out) dep.inst_id (EL j bi).inst_id` by
    (qpat_assum `(EL u out).inst_id = _` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     irule abort_deps_at_output_indices >> metis_tac[]) >>
  metis_tac[id_before_trans]
QED
