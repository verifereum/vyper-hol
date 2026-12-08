Theory dftReadWindowCutTrial
Ancestors dftScheduleOrder dftRunRel dftDefs venomInst list arithmetic

Triviality id_before_output_positions:
  a < b /\ b < LENGTH out /\
  (EL a out).inst_id = aid /\ (EL b out).inst_id = bid ==>
  id_before (MAP (\i. i.inst_id) out) aid bid
Proof
  strip_tac >>
  `a < LENGTH out` by metis_tac[LESS_TRANS] >>
  simp[id_before_def] >> qexistsl_tac [`a`,`b`] >> simp[EL_MAP]
QED

Theorem schedule_interval_cut:
  out = schedule_from_entries bi order eda om (pre ++ [end_inst] ++ post) /\
  ids = MAP (\i. i.inst_id) out /\ ALL_DISTINCT ids /\
  MEM end_inst bi /\ ~is_pseudo end_inst.inst_opcode /\
  a < b /\ b < LENGTH out /\ (EL a out).inst_id = start_id /\
  (EL b out).inst_id = end_inst.inst_id /\ ~P end_inst.inst_id /\
  EVERY (\i. MEM i bi /\ (P i.inst_id \/ i.inst_id = start_id \/
                        id_before ids i.inst_id start_id)) pre /\
  (!i d. MEM i bi /\ ~is_pseudo i.inst_opcode /\
         (P i.inst_id \/ i.inst_id = start_id \/ id_before ids i.inst_id start_id \/
          i.inst_id = end_inst.inst_id) /\
         MEM d (inst_all_deps bi order eda i) ==>
         MEM d bi /\ (P d.inst_id \/ d.inst_id = start_id \/
                      id_before ids d.inst_id start_id)) ==>
  !p. a < p /\ p < b ==> P (EL p out).inst_id
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  gen_tac >> strip_tac >>
  `p < LENGTH out /\ a < LENGTH out` by metis_tac[LESS_TRANS] >>
  qabbrev_tac `pid = (EL p out).inst_id` >>
  `id_before ids start_id end_inst.inst_id /\
   id_before ids start_id pid /\ id_before ids pid end_inst.inst_id` by
    (qpat_assum `Abbrev (pid = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     metis_tac[id_before_output_positions, LESS_TRANS]) >>
  `start_id <> end_inst.inst_id /\ pid <> start_id /\ pid <> end_inst.inst_id /\
   ~id_before ids end_inst.inst_id start_id /\ ~id_before ids pid start_id` by
    metis_tac[id_before_distinct_endpoints, id_before_asym] >>
  Cases_on `P pid` >> simp[] >>
  `MEM pid ids` by metis_tac[id_before_mem] >>
  `id_before ids end_inst.inst_id pid` by
    (qabbrev_tac `allowed = \id. P id \/ id = start_id \/ id_before ids id start_id` >>
     `MEM pid (MAP (\i. i.inst_id)
        (schedule_from_entries bi order eda om (pre ++ [end_inst] ++ post)))` by metis_tac[] >>
     `!i d. MEM i bi /\ ~is_pseudo i.inst_opcode /\
        (allowed i.inst_id \/ i.inst_id = end_inst.inst_id) /\
        MEM d (inst_all_deps bi order eda i) ==> MEM d bi /\ allowed d.inst_id` by
       (simp[Abbr `allowed`] >> metis_tac[]) >>
     `EVERY (\i. MEM i bi /\ allowed i.inst_id) pre /\
      ~allowed pid /\ ~allowed end_inst.inst_id` by
       (qpat_assum `Abbrev (allowed = _)`
          (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
        rpt conj_tac >> metis_tac[]) >>
     qpat_assum `ids = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     qpat_assum `out = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     match_mp_tac (Q.INST [`P` |-> `allowed`] schedule_cut_before) >>
     rpt conj_tac >> metis_tac[]) >>
  metis_tac[id_before_asym]
QED
