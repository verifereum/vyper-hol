Theory dftReadWindowClosureTrial
Ancestors dftReadWindowAbortTrial dftReadWindowProducerTrial
  dftReadWindowIntervalTrial decodeAbortDefs
  dftScheduleOrder dftStructural dftNonSsa dftDefs dftTopoSort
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
