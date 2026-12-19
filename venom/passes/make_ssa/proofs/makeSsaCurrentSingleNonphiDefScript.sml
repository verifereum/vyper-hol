Theory makeSsaCurrentSingleNonphiDef
Ancestors
  makeSsaCurrentPlacementDefs
  makeSsaCurrentPlacementCut makeSsaCurrentDefSupport makeSsaCurrentPlacement
  makeSsaCurrentLiveTransport makeSsaCurrentDemandDominance
  makeSsaCurrentDominanceBridge makeSsaCurrentFrontier
  makeSsaCurrentOccurrence livenessTransferProofs dominatorDefs
  venomWf venomInst venomExecProps cfgWf list

Theorem current_single_nonphi_def_no_live_frontier[local]:
  wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  all_reachable fn /\ first_block_no_preds fn /\
  MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\ MEM v di.inst_outputs /\
  di.inst_opcode <> PHI /\
  LENGTH (FILTER (\inst. MEM v inst.inst_outputs) (fn_insts fn)) <= 1 /\
  current_frontier_edge (current_frontier_map fn) db.bb_label y ==>
  ~current_placement_live
    (select_current_live_in (blocks_have_leading_phi fn.fn_blocks)
      (liveness_analyze fn) fn) v y
Proof
  simp[current_frontier_edge_def, current_placement_live_def] >> strip_tac >> CCONTR_TAC >> fs[] >>
  `MEM db.bb_label (fn_labels fn)` by
    (simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  drule_all current_frontier_target_support >> strip_tac >>
  drule_all current_frontier_elim >> strip_tac >>
  `?bb. lookup_block y fn.fn_blocks = SOME bb` by
    (fs[fn_labels_def, MEM_MAP, wf_function_def] >> metis_tac[MEM_lookup_block]) >>
  `fn_reachable fn y` by
    (fs[all_reachable_def, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `MEM v (live_vars_at (liveness_analyze fn) y
        (LENGTH (collect_phis bb.bb_instructions)))` by
    (drule_all current_selected_live_iff >> metis_tac[]) >>
  drule_all current_live_phi_cut_single_definition >> strip_tac >>
  `fn_dominates fn db.bb_label y` by metis_tac[current_single_def_occurrence] >>
  drule_all current_semantic_dominates >> strip_tac >>
  `db.bb_label = y` by fs[strict_dominates_def] >>
  `bb = db` by
    (`lookup_block y fn.fn_blocks = SOME db` suffices_by simp[] >>
     irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `?j. j < LENGTH (collect_phis db.bb_instructions) /\
       MEM v (EL j db.bb_instructions).inst_outputs` by
    metis_tac[current_single_def_occurrence] >>
  `j < LENGTH db.bb_instructions` by
    metis_tac[current_collect_phis_length, arithmeticTheory.LESS_LESS_EQ_TRANS] >>
  `EL j db.bb_instructions = di` by
    metis_tac[current_single_def_occurrence, EL_MEM] >>
  qspecl_then [`db.bb_instructions`, `j`] mp_tac
    current_wf_nonphi_after_collect >> simp[] >> decide_tac
QED

Theorem current_single_nonphi_def_not_inserted:
  wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  all_reachable fn /\ first_block_no_preds fn /\ entry_block fn = SOME entry /\
  MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\ MEM v di.inst_outputs /\
  di.inst_opcode <> PHI /\
  LENGTH (FILTER (\inst. MEM v inst.inst_outputs) (fn_insts fn)) <= 1 ==>
  !y. ~current_actual_inserted fn v y
Proof
  simp[current_actual_inserted_def] >> strip_tac >> rpt gen_tac >>
  CCONTR_TAC >> fs[] >>
  `!d. MEM d roots ==> d = db.bb_label` by
    metis_tac[current_compute_defs_single_support] >>
  `!y. current_pruned_reach (current_frontier_map fn)
        (select_current_live_in (blocks_have_leading_phi fn.fn_blocks)
          (liveness_analyze fn) fn) v roots y ==> F` suffices_by metis_tac[] >>
  ho_match_mp_tac current_pruned_reach_ind >>
  metis_tac[current_single_nonphi_def_no_live_frontier]
QED
