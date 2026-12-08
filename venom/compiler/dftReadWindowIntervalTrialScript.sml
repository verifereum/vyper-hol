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

Theorem dft_nonterminator_dep_cases:
  ~is_terminator inst.inst_opcode /\ MEM dep (inst_all_deps bi order eda inst) ==>
  (?v. MEM (Var v) inst.inst_operands /\ MEM v dep.inst_outputs) \/
  (?ds. FLOOKUP eda inst.inst_id = SOME ds /\ MEM dep ds)
Proof
  simp[inst_all_deps_def, inst_data_deps_def, passSharedDefsTheory.MEM_nub_first] >>
  strip_tac >>
  gvs[MEM_MAP, MEM_FILTER, optionTheory.IS_SOME_EXISTS]
  >- (rename1 `operand_producer bi op = SOME dep` >>
      Cases_on `op` >> gvs[operand_producer_def] >>
      disj1_tac >> metis_tac[dftIdempotentTheory.producing_inst_mem_outputs]) >>
  Cases_on `FLOOKUP eda inst.inst_id` >> gvs[]
QED

Theorem dft_block_suffix_dep_order:
  bb_well_formed bb /\ bi = bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
  non_pseudo_defs_before_uses bi /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bi)) /\
  MEM inst bi /\ ~is_pseudo inst.inst_opcode /\ ~is_terminator inst.inst_opcode /\
  MEM dep (inst_all_deps bi order (dft_eda bi) inst) /\ ~is_pseudo dep.inst_opcode ==>
  id_before
    (MAP (\i. i.inst_id)
      (FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions))
    dep.inst_id inst.inst_id
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM dep bi` by metis_tac[inst_all_deps_mem, dft_eda_wf] >>
  drule_all dft_nonterminator_dep_cases >> strip_tac
  >- (irule dft_block_suffix_data_order >>
      gvs[inst_defs_def, inst_uses_def, pred_setTheory.DISJOINT_DEF,
          pred_setTheory.EXTENSION, MEM_operand_vars_eq_Var] >>
      qexists_tac `v` >> simp[]) >>
  qabbrev_tac `sched = FILTER (\i. ~is_pseudo i.inst_opcode)
                          (dft_block order bb).bb_instructions` >>
  `output_eda_before (dft_eda bi) sched` by
    (simp[Abbr `sched`] >> metis_tac[dft_block_suffix_dft_eda]) >>
  `?j. j < LENGTH sched /\ (EL j sched).inst_id = inst.inst_id` by
    metis_tac[dft_block_suffix_representative, flip_operands_inst_id, markerTheory.Abbrev_def] >>
  qpat_assum `(EL j sched).inst_id = inst.inst_id` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  irule abort_deps_at_output_indices >> metis_tac[]
QED

Theorem read_window_assert_abort_deps_before_read_unconditional:
  bb_well_formed bb /\
  bi = bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
  non_pseudo_defs_before_uses bi /\
  EVERY inst_wf bi /\
  read_window_anchored bi k m /\ k < p /\ p <= m /\
  (EL p bi).inst_opcode = ASSERT /\
  FLOOKUP (dft_eda bi) (EL p bi).inst_id = SOME ds /\ MEM dep ds ==>
  id_before
    (MAP (\i. i.inst_id)
      (FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions))
    dep.inst_id (EL k bi).inst_id
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < LENGTH bi /\ p < LENGTH bi /\ ~is_pseudo (EL p bi).inst_opcode /\
   MEM (EL k bi).inst_opcode [MLOAD; ILOAD; SHA3]` by
    (qpat_x_assum `bi = bb.bb_instructions` kall_tac >>
     fs[read_window_anchored_def, is_pseudo_def] >> decide_tac) >>
  `MEM (EL p bi) bi /\ MEM (EL k bi) bi` by metis_tac[EL_MEM] >>
  drule_all dft_eda_assert_dep_incompatible >> strip_tac >>
  `~is_pseudo dep.inst_opcode /\ ~is_pseudo (EL k bi).inst_opcode` by
    fs[is_pseudo_def] >>
  drule_all dftWfTheory.dft_eda_deps_backward >>
  disch_then (qx_choose_then `i` (qx_choose_then `j` strip_assume_tac)) >>
  `j = p` by
    (qpat_x_assum `bi = bb.bb_instructions` kall_tac >>
     qspecl_then [`MAP (\i. i.inst_id) bi`, `j`, `p`] mp_tac ALL_DISTINCT_EL_IMP >>
     fs[EL_MAP]) >>
  `i < k` by
    (spose_not_then assume_tac >>
     `i <= m` by decide_tac >>
     qpat_assum `read_window_anchored bi k m`
       (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
     Cases_on `i = k` >- gvs[] >>
     `k < i` by decide_tac >>
     qpat_x_assum `!u. k < u /\ u <= m ==> _` (qspec_then `i` mp_tac) >>
     gs[pure_decode_opcode_def, operand_only_opcode_def]) >>
  `MEM dep bi` by metis_tac[EL_MEM] >>
  `id_before (MAP (\i. i.inst_id) bi) dep.inst_id (EL k bi).inst_id` by
    (qpat_x_assum `bi = bb.bb_instructions` kall_tac >>
     simp[id_before_def] >> qexistsl_tac [`i`, `k`] >> simp[EL_MAP]) >>
  Cases_on `dep.inst_opcode = ASSERT_UNREACHABLE`
  >- (`dep.inst_outputs = []` by
        (qpat_x_assum `EVERY inst_wf bi`
           (qspec_then `dep` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         gvs[inst_wf_def]) >>
      irule dft_block_suffix_root_order >>
      gvs[read_effects_def, write_effects_def]) >>
  irule dft_block_suffix_effect_order >>
  `~effects_independent dep.inst_opcode (EL k bi).inst_opcode` by
    (`Eff_MEMORY IN write_effects dep.inst_opcode /\
      Eff_MEMORY IN read_effects (EL k bi).inst_opcode` by
       fs[read_effects_def, write_effects_def, all_effects_def] >>
     simp[effects_independent_def, pred_setTheory.DISJOINT_ALT] >>
     metis_tac[]) >>
  gvs[]
QED
