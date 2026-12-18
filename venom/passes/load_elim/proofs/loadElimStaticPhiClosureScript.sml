Theory loadElimStaticPhiClosure
Ancestors
  loadElimStaticPhiInputs loadElimStaticPhiPlacement loadElimRoundStructure
  makeSsaCurrentWfSsa cfgAnalysisProps loadElimPhiCapture codegenReadyCompute
  loadElimRoundWf loadElimDefs loadElimOriginHelpers passTransform
  loadElimKeyShapeInvariant analysisSimDefs passSimulationDefs passSimulationProps
  loadElimReachableSSA venomWf venomInst cfgDefs list pred_set

Theorem le_round_cfg_edge:
  le_configured_context ctx ==>
  (fn_cfg_edge (FST (load_elim_one su ctx g result original fn)) a b <=> fn_cfg_edge fn a b)
Proof
  strip_tac >> drule le_round_blocks_successors >>
  disch_then (qspecl_then [`su`, `result`, `original`, `g`, `fn`] assume_tac) >>
  simp[fn_cfg_edge_def] >> eq_tac >> strip_tac
  >- (drule_all LIST_REL_MEM_IMP_R >> simp[] >> metis_tac[]) >>
  drule_all LIST_REL_MEM_IMP >> simp[] >> metis_tac[]
QED

Theorem le_round_reachable:
  le_configured_context ctx ==>
  (fn_reachable (FST (load_elim_one su ctx g result original fn)) l <=> fn_reachable fn l)
Proof
  strip_tac >>
  `fn_cfg_edge (FST (load_elim_one su ctx g result original fn)) = fn_cfg_edge fn` by
    simp[FUN_EQ_THM, le_round_cfg_edge] >>
  simp[fn_reachable_def, le_round_entry]
QED

Theorem le_round_dominates:
  le_configured_context ctx ==>
  (fn_dominates (FST (load_elim_one su ctx g result original fn)) d n <=> fn_dominates fn d n)
Proof
  strip_tac >>
  `!xs. is_fn_path (FST (load_elim_one su ctx g result original fn)) xs <=> is_fn_path fn xs` by
    (Induct >> simp[is_fn_path_def] >> Cases_on `xs` >>
     simp[is_fn_path_def, le_round_cfg_edge]) >>
  `fn_cfg_edge (FST (load_elim_one su ctx g result original fn)) = fn_cfg_edge fn` by
    simp[FUN_EQ_THM, le_round_cfg_edge] >>
  simp[fn_dominates_def, fn_reachable_def, le_round_entry]
QED

Theorem le_configured_outputs_retained:
  le_configured_context ctx /\ inst_wf i ==>
  (load_elim_inst ctx actions ll i).inst_outputs = i.inst_outputs
Proof
  strip_tac >>
  Cases_on `load_elim_inst ctx actions ll i = i` >- simp[] >>
  drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx`, `actions`] mp_tac) >>
  simp[] >> strip_tac >>
  gvs[le_configured_context_def, memory_config_def, storage_config_def,
      transient_config_def, dload_config_def, calldataload_config_def,
      inst_wf_def, passSharedDefsTheory.mk_assign_inst_def,
      passSharedDefsTheory.mk_nop_inst_def]
QED

Theorem le_prepend_definition_retained:
  le_configured_context ctx /\ EVERY inst_wf bb.bb_instructions /\
  MEM i bb.bb_instructions /\ MEM v i.inst_outputs ==>
  ?j. MEM j (analysis_block_transform_prepend NONE result
      (load_phi_prepend actions) (\ll inst. [load_elim_inst ctx actions ll inst])
      bb).bb_instructions /\ MEM v j.inst_outputs
Proof
  strip_tac >>
  `?n. n < LENGTH bb.bb_instructions /\ EL n bb.bb_instructions = i` by
    metis_tac[MEM_EL] >>
  qexists `load_elim_inst ctx actions (df_at NONE result bb.bb_label n) i` >>
  reverse conj_tac
  >- metis_tac[le_configured_outputs_retained, EVERY_MEM] >>
  simp[analysis_block_transform_prepend_def, load_phi_prepend_def,
    flat_mapi_singleton, MEM_APPEND] >>
  `MEM (load_elim_inst ctx actions (df_at NONE result bb.bb_label n) i)
    (MAPi (\idx inst. load_elim_inst ctx actions
      (df_at NONE result bb.bb_label idx) inst) bb.bb_instructions)` by
    (simp[indexedListsTheory.MEM_MAPi] >> qexists `n` >> simp[]) >>
  metis_tac[TAKE_DROP, MEM_APPEND]
QED

Theorem le_round_endpoint_available:
  fn_inst_wf fn /\ le_configured_context ctx /\
  MEM pb fn.fn_blocks /\ def_available_at fn pb NONE v ==>
  ?pb'. MEM pb' (FST (load_elim_one su ctx g result original fn)).fn_blocks /\
    pb'.bb_label = pb.bb_label /\
    def_available_at (FST (load_elim_one su ctx g result original fn)) pb' NONE v
Proof
  strip_tac >>
  qabbrev_tac `collected = collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (assume_tac o MATCH_MP le_round_blocks o SYM) >>
  qabbrev_tac `fn' = FST (load_elim_one su ctx g result original fn)` >>
  `!bb. MEM bb fn.fn_blocks ==> ?bb'. MEM bb' fn'.fn_blocks /\
    bb'.bb_label = bb.bb_label /\
    !i. MEM i bb.bb_instructions ==> ?j. MEM j bb'.bb_instructions /\
      j.inst_outputs = i.inst_outputs` by
    (rpt strip_tac >> drule_all LIST_REL_MEM_IMP >> BETA_TAC >> strip_tac >>
     qexists `y` >> simp[] >> rpt strip_tac >>
     drule_all LIST_REL_MEM_IMP >> BETA_TAC >> strip_tac >>
     `inst_wf i` by metis_tac[fn_inst_wf_def, EVERY_MEM] >>
     qexists `y'` >> rpt strip_tac >> simp[] >>
     irule le_configured_outputs_retained >> fs[le_configured_context_def]) >>
  `?qb. MEM qb fn'.fn_blocks /\ qb.bb_label = pb.bb_label` by metis_tac[] >>
  qexists `qb` >> fs[def_available_at_def] >>
  `?db d. MEM db fn'.fn_blocks /\ db.bb_label = def_bb.bb_label /\
    MEM d db.bb_instructions /\ MEM v d.inst_outputs` by metis_tac[] >>
  qexistsl [`db`,`d`] >> simp[Abbr `fn'`,le_round_dominates]
QED

Theorem le_generated_phi_edge_uses_wf:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  le_configured_context snapshot /\ cfg_analyze fn = cfg_analyze original /\
  wf_function fn /\ fn_inst_wf fn /\ le_configured_context ctx /\
  (!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
    ?pb'. MEM pb' fn.fn_blocks /\ pb'.bb_label = pb.bb_label /\ def_available_at fn pb' NONE v) /\
  MEM phi (phis_for_block (FST (collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) tb.bb_label) ==>
  phi_edge_uses_wf (FST (load_elim_one su ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) tb phi
Proof
  strip_tac >> drule phis_for_block_member >> strip_tac >> gvs[] >>
  drule collect_phi_actions_member >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  simp[phi_edge_uses_wf_def, le_phi_ops_well_formed, le_phi_pairs_generated,
    cfg_analyze_preds_distinct, le_round_cfg_edge] >>
  conj_tac
  >- (gen_tac >>
      `MEM pred (cfg_preds_of (cfg_analyze original) pa.pa_join_lbl) <=>
       ?p. MEM p pairs /\ FST p = pred` by
        (qpat_x_assum `MAP FST pairs = _` (fn th => rewrite_tac[GSYM th]) >>
         simp[MEM_MAP] >> metis_tac[]) >>
      metis_tac[fn_cfg_edge_cfg_analyze, cfg_edge_symmetry_uncond]) >>
  rpt strip_tac >>
  `MEM (pred,v) (phi_pairs pa.pa_phi_ops)` by simp[le_phi_pairs_generated] >>
  drule_all le_collected_phi_input_available >> strip_tac >>
  `?live. MEM live fn.fn_blocks /\ live.bb_label = pred /\
    def_available_at fn live NONE v` by metis_tac[] >>
  drule_all le_round_endpoint_available >> strip_tac >>
  metis_tac[fn_cfg_edge_cfg_analyze, le_round_cfg_edge]
QED

Theorem le_round_original_phi_edge_uses_wf:
  fn_inst_wf fn /\ le_configured_context ctx /\
  phi_edge_uses_wf fn bb inst /\ tb.bb_label = bb.bb_label ==>
  phi_edge_uses_wf (FST (load_elim_one su ctx g result original fn)) tb inst
Proof
  strip_tac >>
  fs[phi_edge_uses_wf_def] >>
  simp[phi_edge_uses_wf_def, le_round_cfg_edge] >>
  rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule_all le_round_endpoint_available >> strip_tac >>
  metis_tac[]
QED

Theorem le_round_original_phi_reachable_input_available:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ MEM bb fn.fn_blocks /\
  MEM inst bb.bb_instructions /\ inst.inst_opcode = PHI /\
  MEM (pred,v) (phi_pairs inst.inst_operands) /\
  fn_reachable (FST (load_elim_one su ctx g result original fn)) pred ==>
  ?pb. MEM pb (FST (load_elim_one su ctx g result original fn)).fn_blocks /\
    pb.bb_label = pred /\
    fn_cfg_edge (FST (load_elim_one su ctx g result original fn)) pred bb.bb_label /\
    def_available_at (FST (load_elim_one su ctx g result original fn)) pb NONE v
Proof
  strip_tac >>
  `fn_reachable fn pred` by metis_tac[le_round_reachable] >>
  drule_all le_reachable_ssa_phi_available >> strip_tac >>
  drule_all le_round_endpoint_available >> strip_tac >>
  metis_tac[le_round_cfg_edge]
QED
