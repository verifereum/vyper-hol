Theory loadElimActionPlacement
Ancestors
  loadElimJoinPlacement loadElimOccurrence loadElimOccurrenceCoverage
  loadElimActualGeneration loadElimOriginHelpers loadElimPhiCapture
  loadElimDefs loadElimOccurrenceInversion loadElimRoundStructure venomWf venomInst list rich_list
  o2RootOccurrence

Theorem le_reached_collected_action_join:
  le_occ_prefix C fn s0 es i s /\ wf_function fn /\ fn_inst_wf fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  wf_function original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  MEM pa (FST (collect_phi_actions su m ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  pa.pa_load_lbl = s.vs_current_bb ==>
  MEM pa.pa_join_lbl (le_occ_route es) /\
  fn_entry_label fn <> SOME pa.pa_join_lbl
Proof
  strip_tac >>
  drule_all le_occ_prefix_pred_route >> strip_tac >>
  drule_all le_occ_prefix_dfs >> strip_tac >>
  drule le_occ_prefix_route_blocks >> strip_tac >>
  drule collect_phi_actions_member >> strip_tac >>
  drule compute_phi_action_origin >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  drule_all le_round_current_label_lookup >> strip_tac >>
  `idx <= LENGTH orig.bb_instructions` by (gvs[] >> decide_tac) >>
  `!l. (?(b:basic_block). l = b.bb_label /\ MEM b fn.fn_blocks) <=>
       (?(b:basic_block). l = b.bb_label /\ MEM b original.fn_blocks)` by
    (pure_rewrite_tac [GSYM MEM_MAP] >> fs[fn_labels_def]) >>
  `EVERY (\l. ?(b:basic_block). MEM b original.fn_blocks /\ b.bb_label = l)
      (le_occ_route es)` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `pa.pa_join_lbl = find_join_block (cfg_analyze original) {} (LAST (le_occ_route es))` by
    metis_tac[] >>
  qpat_x_assum `pa.pa_join_lbl = find_join_block _ _ (LAST _)`
    (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_x_assum `fn_entry_label fn = fn_entry_label original`
    (fn th => PURE_REWRITE_TAC [th] >> assume_tac th) >>
  match_mp_tac (Q.INST [`fn` |-> `original`, `bb` |-> `orig`,
    `xs` |-> `le_occ_route es`, `ctx` |-> `snapshot`, `n` |-> `idx`,
    `ops` |-> `vs`, `k` |-> `load_get_read_key visit_dfg ctx.lctx_bp ctx.lctx_addr_space
                              (normalize_operand visit_dfg []) inst`]
    le_multivalue_point_find_join) >>
  fs[arithmeticTheory.GREATER_DEF] >> metis_tac[]
QED

Theorem le_collected_action_occurrence:
  le_occ_prefix C fn s0 es i s /\ wf_function fn /\ fn_inst_wf fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  wf_function original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  MEM pa (FST (collect_phi_actions su m ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  pa.pa_load_lbl = s.vs_current_bb ==>
  ?before after bb u v.
    es = before ++ [PhiOcc bb u v] ++ after /\ bb.bb_label = pa.pa_join_lbl
Proof
  metis_tac[le_reached_collected_action_join, le_route_phi_split]
QED

Theorem le_reached_collected_action_nonentry:
  le_occ_prefix C fn s0 es i s /\ wf_function fn /\ fn_inst_wf fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  wf_function original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  MEM pa (FST (collect_phi_actions su m ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  pa.pa_load_lbl = s.vs_current_bb ==>
  fn_entry_label fn <> SOME pa.pa_join_lbl
Proof
  metis_tac[le_reached_collected_action_join]
QED

Theorem le_reached_collected_action_before_nonempty:
  le_occ_prefix C fn s0 es i s /\ wf_function fn /\ fn_inst_wf fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  wf_function original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  MEM pa (FST (collect_phi_actions su m ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  pa.pa_load_lbl = s.vs_current_bb /\
  es = before ++ [PhiOcc bb u v] ++ after /\ bb.bb_label = pa.pa_join_lbl ==>
  before <> []
Proof
  strip_tac >> drule_all le_reached_collected_action_nonentry >> strip_tac >>
  Cases_on `before = []` >> gvs[] >>
  drule (Q.INST [`pre` |-> `[]`] le_occ_prefix_phi_inversion |> SRULE []) >>
  strip_tac >>
  drule (Q.INST [`pre` |-> `[]`] le_occ_prefix_phi_semantics |> SRULE []) >>
  strip_tac >>
  fs[lookup_block_def] >> drule venomExecProofsTheory.FIND_P >> gvs[]
QED

Theorem le_reached_collected_action_occurrence:
  le_occ_prefix C fn s0 es i s /\ wf_function fn /\ fn_inst_wf fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  wf_function original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  MEM pa (FST (collect_phi_actions su m ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  pa.pa_load_lbl = s.vs_current_bb ==>
  ?before after bb u v.
    es = before ++ [PhiOcc bb u v] ++ after /\
    bb.bb_label = pa.pa_join_lbl /\ before <> []
Proof
  metis_tac[le_collected_action_occurrence, le_reached_collected_action_before_nonempty]
QED
