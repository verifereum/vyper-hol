Theory dftReadWindowScheduledIntervalTrial
Ancestors dftReadWindowAbortTrial dftReadWindowClosureTrial
  dftReadWindowCutTrial dftScheduleOrder dftStructural dftCorrectness
  dftWf dftDefs dftTopoSort decodeAbortDefs
  venomWf venomInst venomEffects list rich_list sorting arithmetic

val quantified_cut = Q.GENL [`out`, `bi`, `order`, `eda`, `om`,
  `pre`, `post`, `end_inst`, `ids`, `a`, `b`, `start_id`, `P`] schedule_interval_cut;

Theorem dft_block_read_window_interval:
  bb_well_formed bb /\ src = bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) src) /\ non_pseudo_defs_before_uses src /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) src)) /\ EVERY inst_wf src /\
  read_window_anchored src k m /\
  out_suffix = FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions /\
  a < b /\ b < LENGTH out_suffix /\
  (EL a out_suffix).inst_id = (EL k src).inst_id /\
  (EL b out_suffix).inst_id = (EL m src).inst_id ==>
  !pos. a < pos /\ pos <= b ==>
    ?q. q < LENGTH src /\ (EL q src).inst_id = (EL pos out_suffix).inst_id /\
        ((k < q /\ q <= m) \/
         (q < k /\ pure_decode_opcode (EL q src).inst_opcode /\
          !w. MEM (Var w) (EL q src).inst_operands ==> anchored_before src k q w))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `src = bb.bb_instructions`
    (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  `k < m /\ m < LENGTH src /\ k < LENGTH src` by
    metis_tac[read_window_anchored_def, LESS_TRANS] >>
  `(EL m src).inst_opcode = ASSERT /\ ~is_pseudo (EL k src).inst_opcode` by
    fs[read_window_anchored_def, is_pseudo_def] >>
  `MEM (EL k src) src` by metis_tac[EL_MEM] >>
  qabbrev_tac `dst = (dft_block order bb).bb_instructions` >>
  qpat_x_assum `out_suffix = FILTER _ dst`
    (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qabbrev_tac `stop_inst = EL m src` >>
  qabbrev_tac `start_id = (EL k src).inst_id` >>
  qabbrev_tac `ids = MAP (\i. i.inst_id) out_suffix` >>
  qabbrev_tac `allowed = \id. ?q. q < LENGTH src /\ (EL q src).inst_id = id /\
     (is_pseudo (EL q src).inst_opcode \/
      q < m /\ (k < q \/
       q < k /\ pure_decode_opcode (EL q src).inst_opcode /\
       !w. MEM (Var w) (EL q src).inst_operands ==> anchored_before src k q w))` >>
  `ALL_DISTINCT ids /\ EVERY (from_block src) out_suffix` by
    (`ALL_DISTINCT (MAP (\i. i.inst_id) (FILTER (\i. ~is_pseudo i.inst_opcode) src))` by
       simp[dftPipelineInvarTheory.all_distinct_map_filter] >>
     mp_tac (Q.INST [`order` |-> `order`, `bb` |-> `bb`] dft_block_suffix_structure) >>
     impl_tac >- fs[Abbr `src`] >>
     strip_tac >>
     metis_tac[ALL_DISTINCT_PERM, markerTheory.Abbrev_def]) >>
  `MEM stop_inst src /\ ~is_pseudo stop_inst.inst_opcode /\ stop_inst.inst_outputs = []` by
    (qpat_assum `EVERY inst_wf src` (qspec_then `m` mp_tac o REWRITE_RULE [EVERY_EL]) >>
     gvs[Abbr `stop_inst`, is_pseudo_def, inst_wf_def, EL_MEM]) >>
  `~allowed stop_inst.inst_id` by
    (qpat_assum `Abbrev (allowed = _)`
       (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `Abbrev (stop_inst = _)`
       (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     BETA_TAC >> strip_tac >>
     `q = m` by
       (qspecl_then [`MAP (\i. i.inst_id) src`,`q`,`m`] mp_tac ALL_DISTINCT_EL_IMP >>
        simp[EL_MAP]) >>
     fs[Abbr `stop_inst`]) >>
  `MEM start_id ids` by
    (`a < LENGTH out_suffix` by decide_tac >>
     simp[Abbr `ids`, MEM_EL, EL_MAP] >> qexists_tac `a` >> simp[Abbr `start_id`, EL_MAP]) >>
  qabbrev_tac `eda = dft_eda src` >>
  qabbrev_tac `entries = entry_instructions src order eda` >>
  `MEM stop_inst entries` by
    (simp[Abbr `entries`] >> irule root_is_entry_gen >>
     simp[Abbr `stop_inst`, read_effects_def, write_effects_def, is_pseudo_def]) >>
  `out_suffix = schedule_from_entries src order eda (build_offspring_map src order) entries` by
    (qspecl_then [`order`,`bb`] mp_tac dft_block_suffix_decomposition >>
     simp[Once dft_block_def, Abbr `out_suffix`, Abbr `dst`, Abbr `src`,
          Abbr `eda`, Abbr `entries`]) >>
  `?entry_pred. entries = FILTER entry_pred src` by
    (simp[Abbr `entries`, entry_instructions_def, FILTER_FILTER] >> metis_tac[]) >>
  `?pre post. entries = pre ++ [stop_inst] ++ post /\
    EVERY (\i. MEM i src /\ dft_root_cut src stop_inst.inst_id i.inst_id) pre` by
    metis_tac[dft_root_cut_entries] >>
  `EVERY (\i. MEM i src /\ (allowed i.inst_id \/ i.inst_id = start_id \/
          id_before ids i.inst_id start_id)) pre` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     rename1 `MEM inst pre` >>
     `MEM inst src /\ dft_root_cut src stop_inst.inst_id inst.inst_id /\ MEM inst entries` by
       (conj_tac
        >- (qpat_assum `EVERY (\i. MEM i src /\ _) pre`
              (qspec_then `inst` mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
        conj_tac
        >- (qpat_assum `EVERY (\i. MEM i src /\ _) pre`
              (qspec_then `inst` mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
        qpat_assum `entries = pre ++ [stop_inst] ++ post` (fn th => PURE_REWRITE_TAC [th]) >>
        simp[MEM_APPEND]) >>
     `~is_pseudo inst.inst_opcode` by
       (qpat_x_assum `MEM inst entries` mp_tac >>
        qpat_assum `Abbrev (entries = _)`
          (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
        SIMP_TAC (srw_ss()) [entry_instructions_def, LET_THM, MEM_FILTER]) >>
     `id_before (MAP (\i. i.inst_id) src) inst.inst_id stop_inst.inst_id` by
       metis_tac[dft_root_cut_non_pseudo] >>
     `?q. q < m /\ EL q src = inst` by
       (qpat_x_assum `id_before (MAP _ src) _ _` mp_tac >>
        simp[id_before_def, EL_MAP, Abbr `stop_inst`] >>
        disch_then (qx_choose_then `left` (qx_choose_then `right` strip_assume_tac)) >>
        `right < LENGTH src /\ left < LENGTH src` by decide_tac >>
        `right = m` by
          (qspecl_then [`MAP (\i. i.inst_id) src`,`right`,`m`] mp_tac
             ALL_DISTINCT_EL_IMP >> simp[EL_MAP]) >>
        `EL left src = inst` by
          (qspecl_then [`\i:instruction. i.inst_id`,`src`,`EL left src`,`inst`]
             mp_tac all_distinct_map_mem_inj >> fs[EL_MEM, EL_MAP]) >>
        qexists_tac `left` >> simp[]) >>
     Cases_on `k < q`
     >- (disj1_tac >> simp[Abbr `allowed`] >> qexists_tac `q` >> simp[] >> decide_tac) >>
     Cases_on `q = k` >- gvs[Abbr `start_id`] >>
     `q < k` by decide_tac >>
     `id_before (MAP (\i. i.inst_id) src) inst.inst_id start_id` by
       (simp[id_before_def, Abbr `start_id`] >> qexistsl_tac [`q`,`k`] >> simp[EL_MAP]) >>

     `eda_wf eda src /\ eda_topo_compatible src eda order` by
       (simp[Abbr `eda`, dft_eda_wf] >> irule eda_topo_compatible_dft_eda >>
        fs[Abbr `src`, bb_well_formed_def, non_pseudo_defs_before_uses_def]) >>
     disj2_tac >> disj2_tac >>
     `id_before (MAP (\i. i.inst_id)
           (schedule_from_entries src order eda (build_offspring_map src order)
             (entry_instructions src order eda))) inst.inst_id (EL k src).inst_id` suffices_by
       metis_tac[markerTheory.Abbrev_def] >>
     irule schedule_root_cut_before >>
     simp[] >> metis_tac[markerTheory.Abbrev_def]) >>
  `!i d. MEM i src /\ ~is_pseudo i.inst_opcode /\
       (allowed i.inst_id \/ i.inst_id = start_id \/
        id_before ids i.inst_id start_id \/ i.inst_id = stop_inst.inst_id) /\
       MEM d (inst_all_deps src order eda i) ==>
       MEM d src /\ (allowed d.inst_id \/ d.inst_id = start_id \/
                     id_before ids d.inst_id start_id)` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     mp_tac (Q.INST [`P` |-> `allowed`, `inst` |-> `i`, `dep` |-> `d`]
              dft_read_window_cut_closed_unconditional) >>
     let
       val expand =
         map (REWRITE_RULE [markerTheory.Abbrev_def] o Q.ASSUME)
           [`Abbrev (src = bb.bb_instructions)`,
            `Abbrev (dst = (dft_block order bb).bb_instructions)`,
            `Abbrev (out_suffix = FILTER (\i. ~is_pseudo i.inst_opcode) dst)`,
            `Abbrev (ids = MAP (\i. i.inst_id) out_suffix)`,
            `Abbrev (eda = dft_eda src)`,
            `Abbrev (start_id = (EL k src).inst_id)`,
            `Abbrev (stop_inst = (EL m src:instruction))`]
     in
       RULE_ASSUM_TAC (PURE_REWRITE_RULE expand) >> PURE_REWRITE_TAC expand
     end >>
     impl_tac
     >- (rpt conj_tac >> simp[Abbr `allowed`]) >>
     simp[]) >>
  `!pos. a < pos /\ pos < b ==> allowed (EL pos out_suffix).inst_id` by
    (qspecl_then [`out_suffix`, `src`, `order`, `eda`,
        `build_offspring_map src order`, `pre`, `post`, `stop_inst`,
        `ids`, `a`, `b`, `start_id`, `allowed`] mp_tac quantified_cut >>
     impl_tac
     >- (rpt conj_tac
         >- metis_tac[]
         >- simp[Abbr `ids`]
         >> simp[Abbr `start_id`, Abbr `stop_inst`] >> first_assum ACCEPT_TAC) >>
     simp[]) >>
  rpt strip_tac >> Cases_on `pos = b`
  >- (qexists_tac `m` >> fs[Abbr `stop_inst`]) >>
  `pos < b` by decide_tac >>
  qpat_x_assum `out_suffix = schedule_from_entries _ _ _ _ _` kall_tac >>
  `allowed (EL pos out_suffix).inst_id` by metis_tac[] >>
  qpat_x_assum `allowed ((EL pos out_suffix).inst_id)` mp_tac >>
  qpat_assum `Abbrev (allowed = _)`
    (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  BETA_TAC >>
  disch_then (qx_choose_then `q` (map_every assume_tac o CONJUNCTS)) >>
  `pos < LENGTH out_suffix` by decide_tac >>
  `MEM (EL pos out_suffix) out_suffix` by metis_tac[EL_MEM] >>
  `from_block src (EL pos out_suffix) /\ ~is_pseudo (EL pos out_suffix).inst_opcode` by
    (fs[EVERY_MEM, MEM_FILTER, Abbr `out_suffix`] >> metis_tac[]) >>
  `~is_pseudo (EL q src).inst_opcode` by
    (mp_tac (Q.INST [`bi` |-> `src`, `x` |-> `EL q src`, `x'` |-> `EL pos out_suffix`]
               from_block_id_cases) >>
     impl_tac >- metis_tac[EL_MEM] >>
     strip_tac >> fs[flip_operands_is_pseudo]) >>
  qexists_tac `q` >> fs[] >> decide_tac
QED
