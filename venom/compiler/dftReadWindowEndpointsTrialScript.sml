Theory dftReadWindowEndpointsTrial
Ancestors
  dftReadWindowAnchorTrial dftScheduleOrder dftStructural dftWf
  dftCorrectness dftDefs decodeAbortDefs
  venomWf venomInst venomEffects list rich_list relation sorting arithmetic

Triviality window_dep_rtc_order:
  !m u. RTC (window_dep_step is k) m u ==>
    !R:num -> num -> bool.
      transitive R /\
      (!i j. i <= m /\ window_dep_step is k i j ==> R j i) ==>
      u <= m /\ (u = m \/ R u m)
Proof
  ho_match_mp_tac RTC_INDUCT >> simp[] >>
  rw[window_dep_step_def] >> rename1 `pure_dda_step is high low` >>
  `!i j. i <= low /\ k < j /\ j < i /\ pure_dda_step is i j ==> R j i` by
    (rpt strip_tac >>
     qpat_x_assum `!i j. i <= high /\ _ ==> _` irule >> simp[] >>
     decide_tac) >>
  `R low high` by
    (qpat_x_assum `!i j. i <= high /\ _ ==> _` irule >> simp[]) >>
  qpat_x_assum `!R'. _ ==> _` (qspec_then `R` mp_tac) >> simp[] >> strip_tac >>
  `u <= high` by decide_tac >>
  simp[] >> metis_tac[transitive_def]
QED

Triviality window_opcode_not_pseudo:
  pure_decode_opcode op \/ op = ASSERT \/ MEM op [MLOAD; ILOAD; SHA3] ==>
  ~is_pseudo op
Proof
  Cases_on `op` >> simp[pure_decode_opcode_def, operand_only_opcode_def, is_pseudo_def]
QED

Theorem dft_block_read_window_endpoints:
  !order func bb k m.
    wf_ssa func /\ wf_function func /\ MEM bb func.fn_blocks /\
    read_window_anchored bb.bb_instructions k m /\
    read_feeds bb.bb_instructions k m ==>
    ?k' m'.
      k' < m' /\ m' < LENGTH (dft_block order bb).bb_instructions /\
      EL k' (dft_block order bb).bb_instructions = EL k bb.bb_instructions /\
      EL m' (dft_block order bb).bb_instructions = EL m bb.bb_instructions
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all wf_fn_initial_dft_inv >> strip_tac >>
  `bb_well_formed bb /\
   ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
   non_pseudo_defs_before_uses bb.bb_instructions /\
   ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions))` by
    fs[dft_inv_def, EVERY_MEM] >>
  drule_all dft_block_suffix_structure >>
  disch_then (qspec_then `order` strip_assume_tac) >>
  qpat_assum `read_window_anchored _ _ _`
    (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  qpat_x_assum `read_feeds _ _ _`
    (strip_assume_tac o REWRITE_RULE [read_feeds_def]) >>
  qabbrev_tac `src = bb.bb_instructions` >>
  `ALL_DISTINCT (MAP (\i. i.inst_id)
      (FILTER (\i. ~is_pseudo i.inst_opcode)
       (dft_block order bb).bb_instructions))` by
    (`ALL_DISTINCT (MAP (\i. i.inst_id)
          (FILTER (\i. ~is_pseudo i.inst_opcode) src))` by
       (irule dftPipelineInvarTheory.all_distinct_map_filter >> simp[]) >>
     metis_tac[ALL_DISTINCT_PERM]) >>
  qabbrev_tac `dst = (dft_block order bb).bb_instructions` >>
  `!i j. k < j /\ j < i /\ i <= m /\
         (?v. MEM v (EL j src).inst_outputs /\
              MEM (Var v) (EL i src).inst_operands) ==>
         id_before (MAP (\ins. ins.inst_id)
                      (FILTER (\ins. ~is_pseudo ins.inst_opcode) dst))
                   (EL j src).inst_id (EL i src).inst_id` by
    (rpt strip_tac >>
     `i < LENGTH src /\ j < LENGTH src` by decide_tac >>
     `k < i /\ j <= m` by decide_tac >>
     `!op. pure_decode_opcode op \/ op = ASSERT ==> ~is_pseudo op` by
       (Cases >> simp[pure_decode_opcode_def, operand_only_opcode_def,
                      is_pseudo_def]) >>
     `~is_pseudo (EL j src).inst_opcode /\ ~is_pseudo (EL i src).inst_opcode` by
       (qpat_x_assum `!p. k < p /\ p <= m ==> _` (fn th =>
          mp_tac (Q.SPEC `j` th) >> mp_tac (Q.SPEC `i` th)) >>
        simp[] >> metis_tac[]) >>
     `MEM (EL j src) src /\ MEM (EL i src) src` by
       (conj_tac >> irule EL_MEM >> simp[]) >>
     simp[Abbr `dst`, Abbr `src`] >>
     irule dft_block_suffix_data_order >>
     gvs[inst_defs_def, inst_uses_def, pred_setTheory.DISJOINT_DEF,
         pred_setTheory.EXTENSION, MEM_operand_vars_iff] >>
     qexists_tac `v` >> simp[]) >>
  qabbrev_tac `ids = MAP (\ins. ins.inst_id)
                       (FILTER (\ins. ~is_pseudo ins.inst_opcode) dst)` >>
  `u <= m /\ (u = m \/ id_before ids (EL u src).inst_id (EL m src).inst_id)` by
    (qpat_x_assum `RTC (window_dep_step src k) m u`
       (mp_tac o MATCH_MP window_dep_rtc_order) >>
     disch_then (qspec_then
       `\i j. id_before ids (EL i src).inst_id (EL j src).inst_id` mp_tac) >>
     simp[] >> disch_then irule >> conj_tac
     >- (simp[window_dep_step_def, pure_dda_step_def] >> rpt strip_tac >>
         qpat_x_assum `!i j. k < j /\ j < i /\ i <= m /\ _ ==> _` irule >>
         simp[] >> qexists_tac `v` >> simp[]) >>
     simp[transitive_def] >> rpt gen_tac >>
     rename1 `id_before ids (EL _ src).inst_id (EL mid src).inst_id /\ _ ==> _` >>
     strip_tac >> irule id_before_trans >> simp[] >>
     qexists_tac `(EL mid src).inst_id` >>
     simp[]) >>
  `id_before ids (EL k src).inst_id (EL m src).inst_id` by
    (`u < LENGTH src /\ k < LENGTH src` by decide_tac >>
     `MEM (EL k src) src /\ MEM (EL u src) src` by
       (conj_tac >> irule EL_MEM >> simp[]) >>
     `~is_pseudo (EL k src).inst_opcode /\ ~is_pseudo (EL u src).inst_opcode` by
       (qpat_x_assum `!p. k < p /\ p <= m ==> _` (qspec_then `u` mp_tac) >>
        simp[] >> strip_tac >>
        metis_tac[window_opcode_not_pseudo]) >>
     `id_before ids (EL k src).inst_id (EL u src).inst_id` by
       (simp[Abbr `ids`, Abbr `dst`, Abbr `src`] >>
        irule dft_block_suffix_data_order >>
        gvs[inst_defs_def, inst_uses_def, pred_setTheory.DISJOINT_DEF,
            pred_setTheory.EXTENSION, MEM_operand_vars_iff]) >>
     gvs[] >> irule id_before_trans >> simp[] >>
     qexists_tac `(EL u src).inst_id` >> simp[]) >>
  `k < LENGTH src` by decide_tac >>
  `MEM (EL k src) src /\ MEM (EL m src) src` by
    (conj_tac >> irule EL_MEM >> simp[]) >>
  `~is_flippable (EL k src).inst_opcode /\ ~is_flippable (EL m src).inst_opcode` by
    gvs[is_flippable_def, is_commutative_def, passSharedDefsTheory.is_comparator_def] >>
  qabbrev_tac `out_suffix = FILTER (\ins. ~is_pseudo ins.inst_opcode) dst` >>
  `?a b. a < b /\ b < LENGTH out_suffix /\
         (EL a out_suffix).inst_id = (EL k src).inst_id /\
         (EL b out_suffix).inst_id = (EL m src).inst_id` by
    (qpat_x_assum `id_before ids (EL k src).inst_id (EL m src).inst_id` mp_tac >>
     simp[Abbr `ids`, id_before_def] >> strip_tac >>
     rename1 `EL left (MAP _ out_suffix) = (EL k src).inst_id` >>
     rename1 `EL right (MAP _ out_suffix) = (EL m src).inst_id` >>
     `left < LENGTH out_suffix` by decide_tac >>
     qexistsl_tac [`left`,`right`] >> gvs[EL_MAP]) >>
  `a < LENGTH out_suffix` by decide_tac >>
  `from_block src (EL a out_suffix) /\ from_block src (EL b out_suffix)` by
    fs[EVERY_EL] >>
  `EL a out_suffix = EL k src /\ EL b out_suffix = EL m src` by
    (conj_tac >> irule from_block_nonflippable_identity >> simp[] >> qexists_tac `src` >> simp[]) >>
  qabbrev_tac `n = LENGTH (FILTER (\i. is_pseudo i.inst_opcode) src)` >>
  `!j. j < LENGTH out_suffix ==> EL (n+j) dst = EL j out_suffix` by
    (rpt strip_tac >>
     qspecl_then [`order`,`bb`] mp_tac dft_block_suffix_decomposition >>
     simp[Abbr `dst`, Abbr `out_suffix`, Abbr `src`, Abbr `n`] >>
     disch_then (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     simp[EL_APPEND2]) >>
  `n + LENGTH out_suffix = LENGTH dst` by
    (qspecl_then [`order`,`bb`] mp_tac dft_block_suffix_decomposition >>
     simp[Abbr `dst`, Abbr `out_suffix`, Abbr `src`, Abbr `n`] >>
     disch_then (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     simp[]) >>
  qexistsl_tac [`n+a`,`n+b`] >> simp[]
QED
