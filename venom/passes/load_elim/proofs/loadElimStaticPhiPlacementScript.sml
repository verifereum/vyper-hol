Theory loadElimStaticPhiPlacement
Ancestors
  loadElimPointReachability loadElimJoinPlacement loadElimOriginHelpers
  loadElimPhiCapture loadElimRoundStructure loadElimDefs codegenReadyCompute cfgAnalysisProps cfgDefs
  simplifyCfgDataflow venomWf venomInst venomExecProofs dfAnalyzeDefs
  venomWfProps list rich_list finite_map pred_set

Theorem le_static_multivalue_join_dominates:
  wf_function fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl n)) k = SOME vs /\
  1 < LENGTH vs ==>
  fn_dominates fn (find_join_block (cfg_analyze fn) {} lbl) lbl /\
  fn_entry_label fn <> SOME (find_join_block (cfg_analyze fn) {} lbl)
Proof
  strip_tac >>
  `MEM lbl (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[le_analyze_point_multivalue_reachable] >>
  `fn_reachable fn lbl` by
    (drule cfg_analyze_reachable_sets >> simp[EXTENSION] >>
     metis_tac[fn_reachable_cfg_analyze]) >>
  `MEM lbl (fn_labels fn)` by
    (fs[lookup_block_def] >> drule venomExecPropsTheory.FIND_P >> simp[] >>
     strip_tac >> drule venomExecPropsTheory.FIND_MEM >>
     simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `!path. is_fn_path fn path /\ path <> [] /\
    fn_entry_label fn = SOME (HD path) /\ LAST path = lbl ==>
    MEM (find_join_block (cfg_analyze fn) {} lbl) path /\
    fn_entry_label fn <> SOME (find_join_block (cfg_analyze fn) {} lbl)` by
    (rpt strip_tac >>
     `le_pred_path (cfg_analyze fn) path` by metis_tac[le_fn_path_pred_path] >>
     `EVERY (\l. ?b. MEM b fn.fn_blocks /\ b.bb_label = l) path` by
       (`MEM (LAST path) (fn_labels fn)` by simp[] >>
        drule_all is_fn_path_member_labels >>
        simp[EVERY_MEM, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     metis_tac[le_multivalue_point_find_join]) >>
  conj_tac
  >- (simp[fn_dominates_def] >> metis_tac[]) >>
  qpat_x_assum `fn_reachable fn lbl` mp_tac >>
  simp[fn_reachable_def] >> strip_tac >>
  drule rtc_to_fn_path >> strip_tac >> metis_tac[]
QED

Theorem le_collected_phi_join_dominates_origin:
  wf_function original /\ fn_labels fn = fn_labels original /\
  MEM pa (FST (collect_phi_actions su max_id ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) ==>
  ?bb orig idx inst key vs visit_dfg visit_supply visit_supply'.
    MEM bb fn.fn_blocks /\
    lookup_block bb.bb_label original.fn_blocks = SOME orig /\
    idx < LENGTH orig.bb_instructions /\
    EL idx (DROP (LENGTH bb.bb_instructions - LENGTH orig.bb_instructions)
      bb.bb_instructions) = inst /\
    key = load_get_read_key visit_dfg ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand visit_dfg []) inst /\
    FLOOKUP (unwrap_load_lattice
      (df_at NONE (load_analyze snapshot original) bb.bb_label idx)) key = SOME vs /\
    1 < LENGTH vs /\
    compute_phi_action visit_supply max_id (cfg_analyze original)
      (load_analyze snapshot original) key bb.bb_label inst = SOME (pa,visit_supply') /\
    fn_dominates original pa.pa_join_lbl bb.bb_label /\
    fn_entry_label original <> SOME pa.pa_join_lbl
Proof
  strip_tac >> drule collect_phi_actions_member >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  drule_all le_round_current_label_lookup >> strip_tac >> gvs[] >>
  `idx < LENGTH orig.bb_instructions` by decide_tac >>
  `idx <= LENGTH orig.bb_instructions /\ 1 < LENGTH vs` by
    fs[arithmeticTheory.GREATER_DEF] >>
  drule_all le_static_multivalue_join_dominates >> strip_tac >>
  qexistsl [`bb`, `orig`, `idx`, `vs`,
    `visit_dfg`, `visit_supply`, `visit_supply'`] >> simp[]
QED

Theorem le_selected_phi_join_dominates:
  wf_function original /\ wf_function fn /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\
  (!b o'. MEM b fn.fn_blocks /\ lookup_block b.bb_label original.fn_blocks = SOME o' ==>
    LENGTH o'.bb_instructions <= LENGTH b.bb_instructions) /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  set selected SUBSET set (FST (collect_phi_actions su max_id ctx
    (cfg_analyze original) (load_analyze snapshot original) original fn)) /\
  phi_action_lookup selected inst.inst_id = SOME out ==>
  ?pa. MEM pa (FST (collect_phi_actions su max_id ctx
    (cfg_analyze original) (load_analyze snapshot original) original fn)) /\
    pa.pa_phi_out = out /\ fn_dominates fn pa.pa_join_lbl bb.bb_label
Proof
  strip_tac >> drule phi_action_lookup_member >> strip_tac >>
  `MEM pa (FST (collect_phi_actions su max_id ctx
    (cfg_analyze original) (load_analyze snapshot original) original fn))` by
    fs[SUBSET_DEF] >>
  drule_all le_collected_phi_join_dominates_origin >> strip_tac >>
  drule compute_phi_action_origin >> strip_tac >>
  rename1 `EL idx (DROP _ origin.bb_instructions) = src` >>
  `LENGTH orig.bb_instructions <= LENGTH origin.bb_instructions` by metis_tac[] >>
  `MEM src origin.bb_instructions` by
    (qpat_assum `EL idx (DROP _ origin.bb_instructions) = src` (fn th => REWRITE_TAC [GSYM th]) >>
     irule MEM_DROP_IMP >>
     qexists `LENGTH origin.bb_instructions - LENGTH orig.bb_instructions` >>
     irule EL_MEM >> simp[] >> decide_tac) >>
  `ALL_DISTINCT (FLAT (MAP (\b. MAP (\i. i.inst_id) b.bb_instructions)
     fn.fn_blocks))` by fs[wf_function_def, fn_inst_ids_distinct_def] >>
  `origin = bb` by
    (drule distinct_projection_member_eq >>
     disch_then (qspecl_then [`origin`, `bb`, `inst.inst_id`] mp_tac) >>
     simp[MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum `origin = bb` SUBST_ALL_TAC >>
  `fn_cfg_edge fn = fn_cfg_edge original` by
    (simp[FUN_EQ_THM] >> metis_tac[fn_cfg_edge_cfg_analyze]) >>
  `fn_entry_label fn = fn_entry_label original` by
    (Cases_on `fn.fn_blocks` >> Cases_on `original.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
  `!path. is_fn_path fn path <=> is_fn_path original path` by
    (Induct >> simp[is_fn_path_def] >> Cases_on `path` >> simp[is_fn_path_def]) >>
  qexists `pa` >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  fs[fn_dominates_def, fn_reachable_def]
QED
