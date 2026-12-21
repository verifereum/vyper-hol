Theory firstRepeatMakeSsaRetained
Ancestors
  firstRepeatPhi firstRepeatCfg makeSsaCurrentPlacementDefs o2FnRowCheck
  o2PassContract makeSsaCurrentDominanceBridge fmpAnalysisProps
  makeSsaCurrentNonDegPlacement makeSsaCurrentDemandDominance makeSsaCurrentWfSsa
  makeSsaCurrentPlacement makeSsaCurrentLiveTransport makeSsaCurrentPlacementCut
  makeSsaCurrentOccurrence makeSsaCurrentAnalysis ssaAvailablePred cfgWf
  venomExecProofs venomWfProps venomWf venomInst relation arithmetic rich_list list

Theorem fn_dominates_back_edge_first_repeat:
  fn_dominates fn y p /\ fn_cfg_edge fn p y ==>
  fn_first_repeat_label fn y
Proof
  simp[fn_dominates_def, fn_reachable_def, arithmeticTheory.RTC_eq_NRC, NRC_LRC] >>
  strip_tac >> drule_then strip_assume_tac LRC_simple >>
  drule_then strip_assume_tac current_lrc_fn_path >>
  `?path. is_fn_path fn path /\ path <> [] /\ HD path = entry /\
          LAST path = p /\ ALL_DISTINCT path` by
    (Cases_on `MEM p qs`
     >- (qpat_x_assum `MEM p qs` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
         `n < LENGTH (qs ++ [p])` by simp[] >>
         drule_all_then strip_assume_tac is_fn_path_prefix_at >>
         qexists_tac `TAKE (SUC n) (qs ++ [p])` >>
         simp[TAKE_APPEND1, EL_APPEND1, ALL_DISTINCT_TAKE]) >>
     qexists_tac `qs ++ [p]` >> simp[ALL_DISTINCT_APPEND]) >>
  `MEM y path` by
    (qpat_x_assum `!path. is_fn_path _ path /\ _ ==> _`
       (qspec_then `path` mp_tac) >> simp[]) >>
  `is_fn_path fn (path ++ [y])` by metis_tac[is_fn_path_snoc] >>
  Cases_on `path` >> fs[fn_first_repeat_label_def] >>
  qexists_tac `t` >> gvs[]
QED

Theorem make_ssa_retained_from_first_repeat:
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
  all_reachable fn /\ fn_defs_reach_uses fn /\ fn_phi_outputs_single_def fn /\
  (!bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
     inst.inst_opcode = PHI ==>
     !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
       fn_cfg_edge fn l bb.bb_label) /\
  fn_first_repeat_phis_non_degenerate fn ==>
  make_ssa_retained_phis_non_degenerate fn
Proof
  strip_tac >> simp[make_ssa_retained_phis_non_degenerate_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH (FILTER (\i. MEM out i.inst_outputs) (fn_insts fn)) <= 1` by
    (qpat_x_assum `fn_phi_outputs_single_def fn` mp_tac >>
     simp[fn_phi_outputs_single_def_def] >> metis_tac[MEM]) >>
  `!b i. MEM b fn.fn_blocks /\ MEM i b.bb_instructions /\
         MEM out i.inst_outputs ==> b = bb` by
    (rpt strip_tac >> metis_tac[current_single_def_occurrence, MEM]) >>
  `fn_first_repeat_label fn bb.bb_label` by
    (irule fn_dominates_back_edge_first_repeat >>
     qpat_x_assum `current_actual_inserted _ _ _ \/ _` strip_assume_tac
     >- (`?entry. entry_block fn = SOME entry` by
           (Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
         drule_all_then strip_assume_tac nondeg_inserted_graph_witnesses >>
         `fn_cfg_edge fn p bb.bb_label` by fs[current_cfg_edge_preds] >>
         `MEM p (fn_labels fn)` by
           (fs[fn_cfg_edge_def, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
         `fn_dominates fn d p` by metis_tac[current_wf_analysis_dominates] >>
         qexists_tac `p` >> simp[]
         >- metis_tac[] >>
         `MEM d (fn_labels fn)` by metis_tac[current_actual_inserted_label] >>
         `?b. lookup_block d fn.fn_blocks = SOME b` by
           (fs[fn_labels_def, MEM_MAP, wf_function_def] >> metis_tac[MEM_lookup_block]) >>
         `fn_reachable fn d` by
           metis_tac[current_all_labels_reachable, current_cfg_reachable] >>
         `MEM out (live_vars_at (liveness_analyze fn) d
             (LENGTH (collect_phis b.bb_instructions)))` by
           (drule_all current_selected_live_iff >>
            qpat_x_assum `current_actual_inserted fn out d` mp_tac >>
            simp[current_actual_inserted_def, GSYM current_placement_live_def] >>
            metis_tac[current_pruned_reach_live]) >>
         drule_all_then strip_assume_tac current_live_phi_cut_single_definition >>
         `fn_dominates fn bb.bb_label d` by metis_tac[] >>
         metis_tac[fn_dominates_transitive]) >>
     `fn_cfg_edge fn l bb.bb_label` by metis_tac[] >>
     qexists_tac `l` >> simp[] >>
     `?pred. MEM pred fn.fn_blocks /\ pred.bb_label = l` by
       (fs[fn_cfg_edge_def] >> metis_tac[]) >>
     `def_on_all_paths fn pred NONE out` by
       (qpat_x_assum `fn_defs_reach_uses fn` mp_tac >>
        simp[fn_defs_reach_uses_def] >> metis_tac[]) >>
     simp[fn_dominates_def] >> conj_tac
     >- metis_tac[all_reachable_def] >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `def_on_all_paths fn pred NONE out`
       (mp_tac o Q.SPEC `path` o REWRITE_RULE [def_on_all_paths_def]) >>
     simp[] >> strip_tac
     >- (qpat_assum `!b i. _ ==> b = bb` (drule_all_then SUBST_ALL_TAC) >>
         `MEM (EL k path) path` by (irule EL_MEM >> decide_tac) >> metis_tac[]) >>
     `MEM (EL i pred.bb_instructions) pred.bb_instructions` by simp[EL_MEM] >>
     qpat_assum `!b i. _ ==> b = bb` (drule_all_then SUBST_ALL_TAC) >>
     metis_tac[MEM_LAST_NOT_NIL]) >>
  qpat_x_assum `fn_first_repeat_phis_non_degenerate fn`
    (mp_tac o REWRITE_RULE [fn_first_repeat_phis_non_degenerate_def]) >>
  disch_then (drule_all_then strip_assume_tac) >>
  gvs[phi_pairs_def] >> metis_tac[]
QED

Theorem o2_make_ssa_input_retained:
  MEM k [9; 38] /\ o2_fn_row k fn /\ o1_fn_shape_at ShapeO2 ctx fn /\
  fn_first_repeat_phis_non_degenerate fn ==>
  make_ssa_retained_phis_non_degenerate fn
Proof
  simp[] >> strip_tac >> irule make_ssa_retained_from_first_repeat >>
  gvs[o2_fn_row_def, o1_fn_shape_at_def] >> metis_tac[]
QED

Theorem o2_make_ssa_input_precondition:
  MEM k [9; 38] /\ o2_fn_row k fn /\ o1_fn_shape_at ShapeO2 ctx fn ==>
  make_ssa_precondition fn
Proof
  strip_tac >>
  `fn_first_repeat_phis_non_degenerate fn` by fs[o2_fn_row_def] >>
  drule_all_then assume_tac o2_make_ssa_input_retained >>
  gvs[make_ssa_precondition_def, o2_fn_row_def] >> first_assum ACCEPT_TAC
QED
