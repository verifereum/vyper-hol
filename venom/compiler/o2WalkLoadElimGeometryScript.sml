Theory o2WalkLoadElimGeometry
Ancestors
  loadElimDefs loadElimActionFreshness loadElimWf loadElimRoundWf loadElimRoundNames
  loadElimRoundStructure loadElimRoundUniqueness loadElimKeyShapeInvariant
  loadElimStaticPhiPlacement loadElimStaticPhiInputs loadElimOriginHelpers loadElimPhiCapture
  loadElimJoinPlacement loadElimPointReachability loadElimTargetWrites
  codegenReadyCompute makeSsaCurrentWfSsa loadElimStaticGeneration venomWf venomWfProps venomInst
  venomExecProps venomExecProofs cfgAnalysisProps cfgDefs
  irSupply venomFnScheduleRunner cfgTransform unitShapeDefs o1PassContract pred_set relation rich_list list pair arithmetic

Theorem le_distinct_cfg_path[local]:
  !src dst. RTC (fn_cfg_edge fn) src dst ==>
    ?path. path <> [] /\ HD path = src /\ LAST path = dst /\
           is_fn_path fn path /\ ALL_DISTINCT path
Proof
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >>
  conj_tac
  >- (gen_tac >>
      qexists_tac `[src]` >> simp[is_fn_path_def]) >>
  rpt strip_tac >>
  rename1 `?xs. xs <> [] /\ HD xs = src /\ LAST xs = end_lbl /\
             is_fn_path fn xs /\ ALL_DISTINCT xs` >>
  Cases_on `MEM end_lbl path`
  >- (fs[MEM_EL, is_fn_path_take] >>
      qexists_tac `TAKE (SUC n) path` >>
      simp[ALL_DISTINCT_TAKE, is_fn_path_take, LAST_EL, LENGTH_TAKE, EL_TAKE, HD_TAKE]) >>
  qexists_tac `SNOC end_lbl path` >>
  `is_fn_path fn (SNOC end_lbl path)` by (rewrite_tac[SNOC_APPEND] >> irule is_fn_path_snoc >> simp[]) >>
  simp[ALL_DISTINCT_SNOC] >>
  Cases_on `path` >> gvs[SNOC]
QED

Theorem le_join_preds_path[local]:
  !path visited. path <> [] /\ le_pred_path cfg path /\ ALL_DISTINCT path /\
    DISJOINT (set path) visited /\ cfg_preds_of cfg (HD path) = [] ==>
    find_join_block cfg visited (LAST path) = HD path \/
    2 <= LENGTH (cfg_preds_of cfg (find_join_block cfg visited (LAST path)))
Proof
  Induct using SNOC_INDUCT >- simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `path = []`
  >- gvs[SNOC, Once find_join_block_def, IN_DISJOINT] >>
  `HD (SNOC x path) = HD path` by (Cases_on `path` >> gvs[SNOC]) >>
  gvs[le_pred_path_snoc, ALL_DISTINCT_SNOC, IN_DISJOINT] >>
  `x NOTIN visited` by metis_tac[] >>
  Cases_on `cfg_preds_of cfg x`
  >- (qpat_x_assum `MEM (LAST path) []` mp_tac >> simp[]) >>
  Cases_on `t`
  >- (`h = LAST path` by
        (qpat_x_assum `MEM (LAST path) [h]` mp_tac >> simp[]) >>
      `find_join_block cfg visited x =
       find_join_block cfg (x INSERT visited) (LAST path)` by
        simp[Once find_join_block_def] >>
      asm_rewrite_tac[] >>
      first_x_assum (qspec_then `x INSERT visited` mp_tac) >>
      simp[] >> metis_tac[]) >>
  `find_join_block cfg visited x = x` by simp[Once find_join_block_def] >>
  simp[]
QED

Theorem le_collected_phi_preds[local]:
  wf_function original /\ first_block_no_preds original /\
  fn_labels fn = fn_labels original /\
  MEM pa (FST (collect_phi_actions su m ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) ==>
  fn_entry_label original <> SOME pa.pa_join_lbl /\
  2 <= LENGTH (cfg_preds_of (cfg_analyze original) pa.pa_join_lbl)
Proof
  strip_tac >> drule_all le_collected_phi_join_dominates_origin >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  `idx <= LENGTH orig.bb_instructions` by decide_tac >>
  `MEM bb.bb_label (cfg_analyze original).cfg_dfs_pre` by
    metis_tac[le_analyze_point_multivalue_reachable] >>
  `fn_reachable original bb.bb_label` by
    (drule cfg_analyze_reachable_sets >> simp[EXTENSION] >>
     metis_tac[fn_reachable_cfg_analyze]) >>
  fs[fn_reachable_def] >>
  drule le_distinct_cfg_path >> strip_tac >>
  `cfg_preds_of (cfg_analyze original) (HD path) = []` by
    (Cases_on `cfg_preds_of (cfg_analyze original) (HD path)` >> simp[] >>
     `MEM h (cfg_preds_of (cfg_analyze original) (HD path))` by simp[] >>
     `fn_cfg_edge original h (HD path)` by
       metis_tac[fn_cfg_edge_cfg_analyze, cfg_edge_symmetry_uncond] >>
     gvs[first_block_no_preds_def, fn_entry_label_def, entry_block_def, fn_cfg_edge_def, AllCaseEqs()] >>
     fs[EVERY_MEM] >> res_tac) >>
  `le_pred_path (cfg_analyze original) path` by metis_tac[le_fn_path_pred_path] >>
  mp_tac (Q.INST [`cfg` |-> `cfg_analyze original`]
    (Q.SPECL [`path`, `{}`] le_join_preds_path)) >>
  simp[] >> metis_tac[]
QED

Theorem le_round_structure[local]:
  wf_function original /\ first_block_no_preds original /\
  le_configured_context ctx /\ wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
  fn_labels fn = fn_labels original ==>
  wf_function (FST (load_elim_one s ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  fn_inst_wf (FST (load_elim_one s ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  cfg_analyze (FST (load_elim_one s ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) = cfg_analyze fn /\
  first_block_no_phi (FST (load_elim_one s ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn))
Proof
  strip_tac >>
  qabbrev_tac `result = load_analyze snapshot original` >>
  qabbrev_tac `dst = FST (load_elim_one s ctx (cfg_analyze original) result original fn)` >>
  `wf_function dst /\ fn_inst_wf dst /\ cfg_analyze dst = cfg_analyze fn` by
    metis_tac[le_round_preserves_wf_function, le_round_preserves_fn_inst_wf, le_round_cfg] >>
  simp[] >>
  qabbrev_tac `collected = collect_phi_actions s
    (MAX (fn_max_inst_id fn) (PRE s.irs_next_inst)) ctx (cfg_analyze original) result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  `!pa. MEM pa collected0 ==> fn_entry_label original <> SOME pa.pa_join_lbl` by
    (rpt strip_tac >> metis_tac[le_collected_phi_preds, FST]) >>
  `fn_entry_label dst = fn_entry_label fn /\ fn_entry_label fn = fn_entry_label original` by
    (conj_tac >- metis_tac[le_round_entry] >>
     Cases_on `fn.fn_blocks` >> Cases_on `original.fn_blocks` >>
     fs[fn_labels_def, fn_entry_label_def, entry_block_def]) >>
  `fn.fn_blocks <> [] /\ dst.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP le_round_blocks o SYM) >>
  qpat_assum `dst = FST _` (fn th => PURE_REWRITE_TAC [SYM th]) >>
  Cases_on `dst.fn_blocks` >> Cases_on `fn.fn_blocks` >>
  gvs[fn_entry_label_def, entry_block_def, first_block_no_phi_def] >>
  strip_tac >> gvs[EVERY_APPEND, EVERY_MEM] >>
  rpt strip_tac
  >- (drule phis_for_block_member >> strip_tac >> metis_tac[]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  gvs[] >> metis_tac[le_configured_phi_classification, le_configured_context_def,
                     load_context_accfupds]
QED

Theorem le_walk_collected_phi_operands:
  wf_function original /\ first_block_no_preds original /\
  fn_labels fn = fn_labels original /\
  MEM pa (FST (collect_phi_actions su m ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) ==>
  2 <= LENGTH (phi_pairs pa.pa_phi_ops) /\
  ALL_DISTINCT (MAP FST (phi_pairs pa.pa_phi_ops)) /\
  MAP FST (phi_pairs pa.pa_phi_ops) = cfg_preds_of (cfg_analyze original) pa.pa_join_lbl
Proof
  strip_tac >>
  drule_all le_collected_phi_preds >> strip_tac >>
  drule collect_phi_actions_member >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  gvs[le_phi_pairs_generated, cfg_analyze_preds_distinct] >>
  qpat_assum `MAP FST pairs = _` (mp_tac o AP_TERM ``LENGTH : string list -> num``) >>
  simp[]
QED

Theorem le_walk_round_geometry:
  (wf_function original /\ first_block_no_preds original /\ le_configured_context ctx) /\
  (wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\ ssa_form fn /\
   fn_labels fn = fn_labels original /\ cfg_analyze fn = cfg_analyze original /\
   le_round_name_bound original fn s) ==>
  wf_function (FST (load_elim_one s ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  fn_inst_wf (FST (load_elim_one s ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  first_block_no_phi (FST (load_elim_one s ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  ssa_form (FST (load_elim_one s ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  fn_labels (FST (load_elim_one s ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) = fn_labels original /\
  cfg_analyze (FST (load_elim_one s ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) = cfg_analyze original /\
  le_round_name_bound original
    (FST (load_elim_one s ctx (cfg_analyze original)
      (load_analyze snapshot original) original fn))
    (SND (load_elim_one s ctx (cfg_analyze original)
      (load_analyze snapshot original) original fn))
Proof
  strip_tac >>
  drule_all_then strip_assume_tac le_round_structure >>
  simp[] >> conj_tac
  >- metis_tac[le_round_name_bound_disjoint, le_round_preserves_ssa_disjoint] >>
  irule le_round_name_bound_step >> simp[] >>
  metis_tac[le_round_current_label_lookup]
QED
