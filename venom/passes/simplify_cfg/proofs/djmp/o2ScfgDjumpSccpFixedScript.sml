Theory o2ScfgDjumpSccpFixed
Ancestors
  o2ScfgDjumpSccpLattice o2ScfgDjumpInvariantDefs sccpDefs sccpConvergence
  dfAnalyzeDefs dfAnalyzeProofs worklistDefs worklistProofs
  cfgDefs cfgAnalysisProps cfgHelpers simplifyCfgCompute
  venomInst venomWf cfgTransform unitLabelMapIdentity venomExecProps
  finite_map pred_set list pair option

Triviality reachable_dfs_pre:
  wf_function f ==> (reachable f l <=> MEM l (cfg_analyze f).cfg_dfs_pre)
Proof
  strip_tac >> drule cfg_analyze_reachable_sets >>
  simp[reachable_cfg_analyze] >>
  simp[EXTENSION] >> metis_tac[IN_GSPEC_IFF]
QED

Triviality class_fold_block:
  wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\ reachable f lbl /\
  sccp_measure_inv f st /\ trial_class_state_reach local f st /\
  df_fold_block Forward (sccp_transfer_inst f) lbl
    (case lookup_block lbl f.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
    (sccp_joined f st lbl) = (fv, im) ==>
  trial_class_lattice local f fv /\
  !k v. FLOOKUP im k = SOME v ==> trial_class_lattice local f v
Proof
  strip_tac >>
  drule df_fold_block_forward_invariant >>
  disch_then (qspec_then `trial_class_lattice local f` mp_tac) >>
  simp[] >> impl_tac
  >- (conj_tac >- metis_tac[scfg_djmp_class_joined_reach] >>
      Cases_on `lookup_block lbl f.fn_blocks` >> simp[] >> rpt strip_tac >>
      irule scfg_djmp_class_transfer >>
      metis_tac[lookup_block_MEM, fn_insts_MEM]) >>
  simp[]
QED

Triviality scfg_djmp_sccp_process_class:
  wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\ reachable f lbl /\
  sccp_measure_inv f st /\ trial_class_state_reach local f st ==>
  trial_class_state_reach local f
    (df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst sccp_edge_transfer
      f (OPTION_MAP (\l. (l, sccp_bottom with sl_executable := T)) (fn_entry_label f))
      (cfg_analyze f) f.fn_blocks lbl st)
Proof
  strip_tac >> simp[sccp_process_eq, LET_THM] >> pairarg_tac >> simp[] >>
  `trial_class_lattice local f fv` by metis_tac[class_fold_block] >>
  IF_CASES_TAC >> simp[] >>
  fs[trial_class_state_reach_def, df_boundary_def, FLOOKUP_UPDATE] >>
  conj_tac >> rpt strip_tac >> IF_CASES_TAC >> gvs[]
  >- (irule scfg_djmp_class_join >> metis_tac[])
  >> metis_tac[]
QED

Triviality scfg_djmp_init_boundary:
  df_boundary sccp_bottom (init_df_state sccp_bottom ls) k = sccp_bottom
Proof
  simp[init_df_state_def, df_boundary_def] >>
  rpt CASE_TAC >> drule foldl_init_flookup >> simp[]
QED

val forward_reach_class = let
  val rule = INST_TYPE [alpha |-> ``:sccp_lattice df_state``, beta |-> ``:string``]
    wl_iterate_invariant_process_restricted
in
  Q.SPECL [`sccp_measure f`, `sccp_measure_bound f`, `changed`, `process`, `deps`, `wl0`, `st0`,
    `\st. sccp_measure_inv f st /\ trial_class_state_reach local f st /\ st.ds_inst = FEMPTY`,
    `\lbl. MEM lbl (cfg_analyze f).cfg_dfs_pre`] rule |> BETA_RULE |> GEN_ALL
end

Triviality sccp_worklist_class:
  wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\
  local_state = SND (wl_iterate
    (\lbl old new. df_boundary sccp_bottom new lbl <> df_boundary sccp_bottom old lbl)
    (df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
      sccp_edge_transfer f (OPTION_MAP (\lbl. (lbl,sccp_bottom with sl_executable := T)) (fn_entry_label f))
      (cfg_analyze f) f.fn_blocks)
    (cfg_succs_of (cfg_analyze f))
    (case fn_entry_label f of NONE => [] | SOME lbl => [lbl])
    (init_df_state sccp_bottom (fn_labels f))) ==>
  sccp_measure_inv f local_state /\ trial_class_state_reach local f local_state /\
  local_state.ds_inst = FEMPTY
Proof
  strip_tac >> pop_assum SUBST1_TAC >>
  match_mp_tac forward_reach_class >>
  rpt conj_tac
  >- (rpt gen_tac >> BETA_TAC >>
      metis_tac[SIMP_RULE std_ss [LET_THM] df_process_changed_equiv])
  >- (rpt strip_tac >> irule sccp_measure_monotone >> simp[])
  >- (rpt gen_tac >> strip_tac >> rpt conj_tac
      >- (irule sccp_measure_inv_preserved >> simp[])
      >- (irule scfg_djmp_sccp_process_class >> metis_tac[reachable_dfs_pre]) >>
      simp[sccp_process_eq] >> pairarg_tac >> simp[] >> IF_CASES_TAC >> simp[])
  >- (drule sccp_worklist_initial >> simp[])
  >- simp[trial_class_state_reach_def, scfg_djmp_init_boundary]
  >- simp[init_df_state_def]
  >- (rpt strip_tac >> irule sccp_measure_bounded >> fs[sccp_measure_inv_def])
  >- (Cases_on `fn_entry_label f` >>
      simp[GSYM reachable_dfs_pre, reachable_def]) >>
  simp[cfg_dfs_pre_succs_closed]
QED

Triviality funion_fold_lookup_property:
  !m k P ls acc v.
    FLOOKUP (FOLDL (\acc l. FUNION (m l) acc) acc ls) k = SOME v ==>
    (!w. FLOOKUP acc k = SOME w ==> P w) /\
    (!l w. MEM l ls /\ FLOOKUP (m l) k = SOME w ==> P w) ==> P v
Proof
  ntac 3 gen_tac >> Induct >> simp[] >> rpt gen_tac >> strip_tac >> strip_tac >>
  first_x_assum (qspecl_then [`FUNION (m h) acc`, `v`] mp_tac) >>
  simp[] >> disch_then irule >>
  simp[df_flookup_funion] >> conj_tac
  >- metis_tac[] >>
  rpt strip_tac >> Cases_on `FLOOKUP (m h) k` >> gvs[] >> metis_tac[]
QED

Triviality sccp_reachable_populate:
  wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\ reachable f l /\
  sccp_measure_inv f st /\ trial_class_state_reach local f st /\ st.ds_inst = FEMPTY ==>
  trial_class_lattice local f (df_at sccp_bottom
    (df_populate_inst Forward sccp_bottom sccp_join sccp_transfer_inst sccp_edge_transfer
      f (OPTION_MAP (\lbl. (lbl,sccp_bottom with sl_executable := T)) (fn_entry_label f))
      (cfg_analyze f) f.fn_blocks (fn_labels f) st) l k)
Proof
  strip_tac >> simp[df_at_def, populate_inst_ds_inst, sccp_joined_eq] >>
  CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >>
  CASE_TAC >> simp[] >>
  mp_tac (Q.ISPECL [
    `\label. SND (df_fold_block Forward (sccp_transfer_inst f) label
      (case lookup_block label f.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
      (sccp_joined f st label))`,
    `(l:string,k:num)`, `trial_class_lattice local f`,
    `fn_labels f`, `FEMPTY:(string # num) |-> sccp_lattice`, `x:sccp_lattice`] funion_fold_lookup_property) >>
  simp[] >> disch_then irule >> rpt strip_tac >>
  rename1 `FLOOKUP (SND (df_fold_block Forward _ label _ _)) (l,k) = SOME v` >>
  Cases_on `df_fold_block Forward (sccp_transfer_inst f) label
    (case lookup_block label f.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
    (sccp_joined f st label)` >> gvs[] >>
  `label = l` by metis_tac[df_fold_block_keys, FST, NOT_NONE_SOME] >>
  gvs[] >> metis_tac[class_fold_block]
QED

Theorem scfg_djmp_sccp_class_state_reach:
  !local f. wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f ==>
    trial_class_state_reach local f (sccp_df_analyze f) /\
    !l k. reachable f l ==> trial_class_lattice local f (df_at sccp_bottom (sccp_df_analyze f) l k)
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[sccp_analysis_worklist] >>
  qmatch_goalsub_abbrev_tac `SND (WHILE _ _ initial)` >>
  qabbrev_tac `process = df_process_block Forward sccp_bottom sccp_join
    sccp_transfer_inst sccp_edge_transfer f
    (OPTION_MAP (\lbl. (lbl,sccp_bottom with sl_executable := T)) (fn_entry_label f))
    (cfg_analyze f) f.fn_blocks` >>
  qabbrev_tac `queue = case fn_entry_label f of NONE => [] | SOME lbl => [lbl]` >>
  qabbrev_tac `result = wl_iterate
    (\lbl old new. df_boundary sccp_bottom new lbl <> df_boundary sccp_bottom old lbl)
    process (cfg_succs_of (cfg_analyze f)) queue (init_df_state sccp_bottom (fn_labels f))` >>
  `WHILE (\p. FST p <> []) (sccp_worklist_step f) initial = result` by
    (mp_tac (Q.SPECL [`f`, `process`, `queue`,
      `init_df_state sccp_bottom (fn_labels f)`, `result`] sccp_worklist_converges) >>
     simp[Abbr `process`, Abbr `queue`, Abbr `result`, Abbr `initial`]) >>
  `sccp_measure_inv f (SND result) /\ trial_class_state_reach local f (SND result) /\
   (SND result).ds_inst = FEMPTY` by
    (irule sccp_worklist_class >> simp[Abbr `result`, Abbr `queue`, Abbr `process`]) >>
  simp[] >>
  conj_tac >- fs[trial_class_state_reach_def, df_boundary_def, df_populate_inst_boundary] >>
  rpt strip_tac >> irule sccp_reachable_populate >> simp[]
QED
