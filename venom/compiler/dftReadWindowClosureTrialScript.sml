Theory dftReadWindowClosureTrial
Ancestors dftReadWindowAbortTrial dftReadWindowProducerTrial
  dftReadWindowIntervalTrial decodeAbortDefs
  dftRunRel dftScheduleOrder dftStructural dftNonSsa dftDefs dftTopoSort
  venomWf venomWfProps venomInst venomEffects list relation
  arithmetic finite_map sorting

Triviality pure_decode_scheduling:
  pure_decode_opcode op ==>
  ~is_pseudo op /\ ~is_terminator op /\
  read_effects op = {} /\ write_effects op = {} /\ dft_abort_kind op = NoFail
Proof
  Cases_on `op` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def, is_pseudo_def,
       is_terminator_def, read_effects_def, write_effects_def, empty_effects_def, dft_abort_kind_def]
QED

Triviality pure_decode_excludes_assert[simp]:
  ~pure_decode_opcode ASSERT
Proof
  simp[pure_decode_opcode_def, operand_only_opcode_def]
QED

Triviality source_ordered_positions:
  i < j /\ j < LENGTH src ==>
  id_before (MAP (\i. i.inst_id) src) (EL i src).inst_id (EL j src).inst_id
Proof
  strip_tac >>
  `i < LENGTH src` by decide_tac >>
  simp[id_before_def] >> qexistsl_tac [`i`,`j`] >> simp[EL_MAP]
QED

Triviality source_producer_before_consumer:
  bb_well_formed bb /\ src = bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) src) /\ non_pseudo_defs_before_uses src /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) src)) /\
  d < LENGTH src /\ i < LENGTH src /\
  ~is_pseudo (EL d src).inst_opcode /\ ~is_pseudo (EL i src).inst_opcode /\
  MEM v (EL d src).inst_outputs /\ MEM (Var v) (EL i src).inst_operands ==>
  id_before
    (MAP (\i. i.inst_id)
      (FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions))
    (EL d src).inst_id (EL i src).inst_id
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule dft_block_suffix_data_order >>
  gvs[inst_defs_def, inst_uses_def, pred_setTheory.DISJOINT_DEF,
      pred_setTheory.EXTENSION, MEM_operand_vars_eq_Var, EL_MEM] >>
  qexists_tac `v` >> simp[]
QED

Theorem read_window_operand_dep_allowed:
  bb_well_formed bb /\ src = bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) src) /\ non_pseudo_defs_before_uses src /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) src)) /\ EVERY inst_wf src /\
  read_window_anchored src k m /\
  ((k < p /\ p <= m) \/
   (p < k /\ pure_decode_opcode (EL p src).inst_opcode /\
    !w. MEM (Var w) (EL p src).inst_operands ==> anchored_before src k p w)) /\
  d < LENGTH src /\ ~is_pseudo (EL d src).inst_opcode /\
  MEM v (EL d src).inst_outputs /\ MEM (Var v) (EL p src).inst_operands ==>
  id_before
    (MAP (\i. i.inst_id)
      (FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions))
    (EL d src).inst_id (EL k src).inst_id \/
  (k <= d /\ d < m) \/
  (d < k /\ pure_decode_opcode (EL d src).inst_opcode /\
   !w. MEM (Var w) (EL d src).inst_operands ==> anchored_before src k d w)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < LENGTH src /\ m < LENGTH src` by
    metis_tac[read_window_anchored_def, LESS_TRANS] >>
  `~is_pseudo (EL k src).inst_opcode` by
    fs[read_window_anchored_def, is_pseudo_def] >>
  qabbrev_tac `out = FILTER (\i. ~is_pseudo i.inst_opcode)
                           (dft_block order bb).bb_instructions` >>
  qabbrev_tac `ids = MAP (\i. i.inst_id) out` >>
  `ALL_DISTINCT ids` by
    (`ALL_DISTINCT (MAP (\i. i.inst_id) (FILTER (\i. ~is_pseudo i.inst_opcode) src))` by
       simp[dftPipelineInvarTheory.all_distinct_map_filter] >>
     `PERM ids (MAP (\i. i.inst_id) (FILTER (\i. ~is_pseudo i.inst_opcode) src))` by
       (simp[Abbr `ids`, Abbr `out`] >> metis_tac[dft_block_suffix_structure]) >>
     metis_tac[ALL_DISTINCT_PERM]) >>
  qabbrev_tac `prior = \i j. is_pseudo (EL j src).inst_opcode \/
    (~is_pseudo (EL i src).inst_opcode /\
     id_before ids (EL i src).inst_id (EL j src).inst_id)` >>
  `transitive prior` by
    (simp[Abbr `prior`, transitive_def] >> metis_tac[id_before_trans]) >>
  `!i j. pure_dda_step src i j ==> prior j i` by
    (simp[Abbr `prior`, pure_dda_step_def] >> rpt strip_tac >>
     Cases_on `is_pseudo (EL i src).inst_opcode` >> gvs[] >>
     `~is_pseudo (EL j bb.bb_instructions).inst_opcode` by metis_tac[pure_decode_scheduling] >>
     simp[Abbr `ids`, Abbr `out`] >>
     irule source_producer_before_consumer >>
     simp[] >> rename1 `MEM (Var used) (EL i bb.bb_instructions).inst_operands` >>
     qexists_tac `used` >> simp[]) >>
  `!i. i <= k /\ MEM (Var v) (EL i src).inst_operands ==> prior d i` by
    (simp[Abbr `prior`] >> rpt strip_tac >>
     Cases_on `is_pseudo (EL i src).inst_opcode` >> gvs[] >>
     simp[Abbr `ids`, Abbr `out`] >> irule source_producer_before_consumer >>
     simp[] >> qexists_tac `v` >> simp[]) >>
  `!j. j < k /\ (EL j src).inst_opcode = ASSERT ==> prior j k` by
    (simp[Abbr `prior`, is_pseudo_def] >> rpt strip_tac >>
     `j < LENGTH src` by decide_tac >>
     `(EL j src).inst_outputs = []` by
       (qpat_assum `EVERY inst_wf src`
         (qspec_then `j` mp_tac o REWRITE_RULE [EVERY_EL]) >>
        simp[inst_wf_def]) >>
     gvs[Abbr `ids`, Abbr `out`] >> irule dft_block_suffix_root_order >>
     gvs[read_effects_def, write_effects_def, EL_MEM, is_pseudo_def] >>
     irule source_ordered_positions >> simp[]) >>
  `!q. q < LENGTH src /\ MEM v (EL q src).inst_outputs ==> q = d` by
    (rpt strip_tac >> irule all_distinct_outputs_unique_pos >> metis_tac[]) >>
  mp_tac (Q.INST [`bi` |-> `src`, `k` |-> `k`, `m` |-> `m`,
    `p` |-> `p`, `d` |-> `d`, `v` |-> `v`, `prior` |-> `prior`]
    read_window_producer_source_cut) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  gvs[Abbr `prior`]
QED

Triviality dft_earlier_read_dep:
  bb_well_formed bb /\ src = bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) src) /\ non_pseudo_defs_before_uses src /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) src)) /\
  ids = MAP (\i. i.inst_id)
    (FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions) /\
  MEM read_inst src /\ ~is_pseudo read_inst.inst_opcode /\
  ~is_terminator read_inst.inst_opcode /\
  MEM inst src /\ ~is_pseudo inst.inst_opcode /\
  (inst.inst_id = read_inst.inst_id \/ id_before ids inst.inst_id read_inst.inst_id) /\
  MEM dep (inst_all_deps src order (dft_eda src) inst) /\ ~is_pseudo dep.inst_opcode ==>
  id_before ids dep.inst_id read_inst.inst_id
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `inst.inst_id = read_inst.inst_id`
  >- (`inst = read_inst` by
        metis_tac[Q.ISPEC `\i:instruction. i.inst_id` dftCorrectnessTheory.all_distinct_map_mem_inj] >>
      gvs[] >> irule dft_block_suffix_dep_order >> simp[]) >>
  `id_before ids inst.inst_id read_inst.inst_id` by metis_tac[] >>
  `ALL_DISTINCT ids` by
    (`ALL_DISTINCT (MAP (\i. i.inst_id) (FILTER (\i. ~is_pseudo i.inst_opcode) src))` by
       simp[dftPipelineInvarTheory.all_distinct_map_filter] >>
     `PERM ids (MAP (\i. i.inst_id) (FILTER (\i. ~is_pseudo i.inst_opcode) src))` by
       metis_tac[dft_block_suffix_structure] >>
     metis_tac[ALL_DISTINCT_PERM]) >>
  `~is_terminator inst.inst_opcode` by
    (strip_tac >>
     `id_before ids read_inst.inst_id inst.inst_id` by
       (gvs[] >> irule dft_block_suffix_terminator_order >> simp[]) >>
     metis_tac[id_before_asym]) >>
  `id_before ids dep.inst_id inst.inst_id` by
    (gvs[] >> irule dft_block_suffix_dep_order >> simp[]) >>
  metis_tac[id_before_trans]
QED

Theorem dft_read_window_cut_closed_unconditional:
  bb_well_formed bb /\ src = bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) src) /\ non_pseudo_defs_before_uses src /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) src)) /\ EVERY inst_wf src /\
  read_window_anchored src k m /\
  ids = MAP (\i. i.inst_id)
    (FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions) /\
  (!id. P id <=> ?q. q < LENGTH src /\ (EL q src).inst_id = id /\
     (is_pseudo (EL q src).inst_opcode \/
      q < m /\ (k < q \/
       q < k /\ pure_decode_opcode (EL q src).inst_opcode /\
       !w. MEM (Var w) (EL q src).inst_operands ==> anchored_before src k q w))) /\
  MEM inst src /\ ~is_pseudo inst.inst_opcode /\
  (P inst.inst_id \/ inst.inst_id = (EL k src).inst_id \/
   id_before ids inst.inst_id (EL k src).inst_id \/ inst.inst_id = (EL m src).inst_id) /\
  MEM dep (inst_all_deps src order (dft_eda src) inst) ==>
  MEM dep src /\
  (P dep.inst_id \/ dep.inst_id = (EL k src).inst_id \/
   id_before ids dep.inst_id (EL k src).inst_id)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM dep src` by metis_tac[inst_all_deps_mem, dft_eda_wf] >>
  simp[] >>
  `k < m /\ k < LENGTH src /\ m < LENGTH src` by
    metis_tac[read_window_anchored_def, LESS_TRANS] >>
  `?d. d < LENGTH src /\ EL d src = dep` by metis_tac[MEM_EL] >>
  Cases_on `is_pseudo dep.inst_opcode`
  >- (disj1_tac >> qpat_assum `!id. P id <=> _` (qspec_then `dep.inst_id` (fn th => PURE_REWRITE_TAC [th])) >>
      qexists_tac `d` >> gvs[]) >>
  Cases_on `inst.inst_id = (EL k src).inst_id \/
            id_before ids inst.inst_id (EL k src).inst_id`
  >- (disj2_tac >> disj2_tac >> irule dft_earlier_read_dep >>
      gvs[read_window_anchored_def, is_pseudo_def, is_terminator_def] >>
      qexistsl_tac [`bb`,`inst`,`order`] >>
      simp[EL_MEM]) >>
  `?p. p < LENGTH src /\ EL p src = inst /\
       ((k < p /\ p <= m) \/
        (p < k /\ pure_decode_opcode (EL p src).inst_opcode /\
         !w. MEM (Var w) (EL p src).inst_operands ==> anchored_before src k p w))` by
    (Cases_on `inst.inst_id = (EL m src).inst_id`
     >- (`EL m src = inst` by
           (qspecl_then [`\i:instruction. i.inst_id`,`src`,`EL m src`,`inst`]
              mp_tac dftCorrectnessTheory.all_distinct_map_mem_inj >> gvs[EL_MEM]) >>
         qexists_tac `m` >> fs[read_window_anchored_def]) >>
     `P inst.inst_id` by metis_tac[] >>
     qpat_assum `!id. P id <=> _` (qspec_then `inst.inst_id` mp_tac) >>
     simp[] >> disch_then (qx_choose_then `q` (map_every assume_tac o CONJUNCTS)) >>
     `EL q src = inst` by
       (qspecl_then [`\i:instruction. i.inst_id`,`src`,`EL q src`,`inst`]
          mp_tac dftCorrectnessTheory.all_distinct_map_mem_inj >> gvs[EL_MEM]) >>
     qexists_tac `q` >> gvs[] >> decide_tac) >>
  `pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT` by
    (fs[read_window_anchored_def] >> metis_tac[]) >>
  `~is_terminator inst.inst_opcode` by
    metis_tac[pure_decode_scheduling, is_terminator_def] >>
  (drule_all dft_nonterminator_dep_cases >> strip_tac
   >- (`id_before ids (EL d src).inst_id (EL k src).inst_id \/
        (k <= d /\ d < m) \/
        (d < k /\ pure_decode_opcode (EL d src).inst_opcode /\
         !w. MEM (Var w) (EL d src).inst_operands ==> anchored_before src k d w)` by
         (qpat_assum `ids = _` (fn th => PURE_REWRITE_TAC [th]) >>
          irule read_window_operand_dep_allowed >>
          fs[] >> qexistsl_tac [`p`,`v`] >> gvs[]) >>
       Cases_on `d = k` >> gvs[] >> disj1_tac >>
       qpat_assum `!id. P id <=> _` (qspec_then `dep.inst_id` (fn th => PURE_REWRITE_TAC [th])) >>
       qexists_tac `d` >> simp[] >> decide_tac) >>
   `inst.inst_opcode = ASSERT` by
     (Cases_on `inst.inst_opcode = ASSERT` >> simp[] >>
      `read_effects inst.inst_opcode = {} /\ write_effects inst.inst_opcode = {} /\
       dft_abort_kind inst.inst_opcode = NoFail` by metis_tac[pure_decode_scheduling] >>
      drule_all dft_eda_pure_lookup >> simp[] >> Cases_on `ds` >> fs[]) >>
   `k < p /\ p <= m` by gvs[] >>
   disj2_tac >> disj2_tac >>
   qpat_assum `ids = _` (fn th => PURE_REWRITE_TAC [th]) >>
   mp_tac (Q.INST [`bi` |-> `src`] read_window_assert_abort_deps_before_read_unconditional) >>
   gvs[] >>
   disch_then irule)
QED

Theorem dft_read_window_cut_closed:
  bb_well_formed bb /\ src = bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) src) /\ non_pseudo_defs_before_uses src /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) src)) /\ EVERY inst_wf src /\
  read_window_anchored src k m /\ read_after_assert src k /\
  ids = MAP (\i. i.inst_id)
    (FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions) /\
  (!id. P id <=> ?q. q < LENGTH src /\ (EL q src).inst_id = id /\
     (is_pseudo (EL q src).inst_opcode \/
      q < m /\ (k < q \/
       q < k /\ pure_decode_opcode (EL q src).inst_opcode /\
       !w. MEM (Var w) (EL q src).inst_operands ==> anchored_before src k q w))) /\
  MEM inst src /\ ~is_pseudo inst.inst_opcode /\
  (P inst.inst_id \/ inst.inst_id = (EL k src).inst_id \/
   id_before ids inst.inst_id (EL k src).inst_id \/ inst.inst_id = (EL m src).inst_id) /\
  MEM dep (inst_all_deps src order (dft_eda src) inst) ==>
  MEM dep src /\
  (P dep.inst_id \/ dep.inst_id = (EL k src).inst_id \/
   id_before ids dep.inst_id (EL k src).inst_id)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule dft_read_window_cut_closed_unconditional >>
  metis_tac[]
QED
