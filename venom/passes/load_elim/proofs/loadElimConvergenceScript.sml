Theory loadElimConvergence
Ancestors
  loadElimDefs loadElimSupportHelpers loadElimOrderHelpers loadElimSolverHelpers
  loadElimOverwriteProofs dfOverwriteProofs worklistWfProofs
  dfAnalyzeDefs dfAnalyzeProofs cfgAnalysisProps worklistDefs worklistProofs
  venomInst finite_map pred_set list

Theorem le_solver_entry_init:
  wf_function fn ==>
  le_solver_inv (set (fn_labels fn)) (le_generated_keys ctx (fn_insts fn))
    (le_generated_operands (fn_insts fn))
    (case fn_entry_label fn of
       NONE => init_df_state NONE (fn_labels fn)
     | SOME lbl => (init_df_state NONE (fn_labels fn)) with
         ds_boundary := (init_df_state NONE (fn_labels fn)).ds_boundary |+
           (lbl, SOME FEMPTY))
Proof
  strip_tac >> Cases_on `fn_entry_label fn` >- simp[le_solver_init] >>
  `MEM x (fn_labels fn)` by
    (Cases_on `fn.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
  `le_solver_inv (set (fn_labels fn)) (le_generated_keys ctx (fn_insts fn))
    (le_generated_operands (fn_insts fn)) (init_df_state NONE (fn_labels fn))`
    by irule le_solver_init >>
  fs[le_solver_inv_def] >>
  simp[le_solver_inv_def, EXTENSION, FLOOKUP_UPDATE] >>
  conj_tac >- metis_tac[] >>
  rpt gen_tac >> Cases_on `x = lbl` >> gvs[] >> metis_tac[]
QED

Theorem le_solver_deps_complete:
  wf_function fn ==>
  wl_deps_complete
    (\lbl old new. df_boundary NONE new lbl <> df_boundary NONE old lbl)
    (le_solver_process ctx fn) (cfg_succs_of (cfg_analyze fn))
Proof
  strip_tac >> simp[le_solver_process_def] >>
  irule (SRULE [LET_THM] (Q.SPEC `Forward` df_process_deps_complete_proof)) >>
  simp[cfg_edge_symmetry_uncond, le_join_absorption]
QED

Theorem le_load_analyze_fixpoint:
  wf_function fn ==>
  is_fixpoint (le_overwrite_process ctx fn) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)
Proof
  strip_tac >>
  simp[load_analyze_def, df_analyze_with_def, le_overwrite_process_def] >>
  irule df_overwrite_fixpoint_populate >>
  simp[GSYM le_overwrite_process_def, GSYM fn_labels_def] >>
  irule wl_iterate_fixpoint_terminated >>
  simp[le_overwrite_terminates, le_overwrite_changed] >>
  simp[le_overwrite_process_def] >>
  irule df_process_overwrite_deps_complete >> simp[cfg_edge_symmetry_uncond]
QED

Theorem le_process_changed:
  (df_boundary NONE (le_solver_process ctx fn lbl st) lbl <>
     df_boundary NONE st lbl) <=> le_solver_process ctx fn lbl st <> st
Proof
  simp[le_solver_process_def, df_process_block_def] >>
  metis_tac[df_process_block_with_changed]
QED

Theorem le_solver_iterate_supported:
  wf_function fn ==>
  le_solver_inv (set (fn_labels fn)) (le_generated_keys ctx (fn_insts fn))
    (le_generated_operands (fn_insts fn))
    (SND (wl_iterate
      (\lbl old new. df_boundary NONE new lbl <> df_boundary NONE old lbl)
      (le_solver_process ctx fn) (cfg_succs_of (cfg_analyze fn))
      (cfg_analyze fn).cfg_dfs_pre
      (case fn_entry_label fn of
         NONE => init_df_state NONE (fn_labels fn)
       | SOME lbl => (init_df_state NONE (fn_labels fn)) with
           ds_boundary := (init_df_state NONE (fn_labels fn)).ds_boundary |+
             (lbl, SOME FEMPTY))))
Proof
  strip_tac >> irule wl_iterate_invariant >>
  simp[le_process_changed, le_solver_entry_init] >>
  conj_tac >- metis_tac[le_solver_process_closed] >>
  qexistsl [
    `CARD (set (fn_labels fn)) *
      (1 + CARD (le_generated_keys ctx (fn_insts fn)) *
        (CARD (le_generated_operands (fn_insts fn)) + 1))`,
    `le_solver_leq`,
    `le_solver_rank (set (fn_labels fn)) (le_generated_keys ctx (fn_insts fn))
      (le_generated_operands (fn_insts fn))`] >>
  conj_tac >- metis_tac[le_solver_process_inflationary] >>
  irule le_solver_bounded_measure >> simp[]
QED

Theorem le_populate_boundary:
  (df_populate_inst dir bottom join transfer edge_transfer ctx entry cfg bbs lbls st).
    ds_boundary = st.ds_boundary
Proof
  simp[df_populate_inst_def, df_populate_inst_with_boundary]
QED

Theorem le_analyze_boundary_result:
  df_boundary NONE (load_analyze ctx fn) lbl =
  df_boundary NONE
    (SND (wl_iterate (λlbl old new. df_boundary NONE new lbl <> df_boundary NONE old lbl)
      (le_overwrite_process ctx fn) (cfg_succs_of (cfg_analyze fn))
      (cfg_analyze fn).cfg_dfs_pre (init_df_state NONE (fn_labels fn)))) lbl
Proof
  simp[load_analyze_def, df_analyze_with_def, df_boundary_def,
       df_populate_inst_with_boundary, fn_labels_def, le_overwrite_process_def]
QED

Theorem le_analyze_boundary_unvisited:
  wf_function fn /\ ~MEM lbl (cfg_analyze fn).cfg_dfs_pre ==>
  df_boundary NONE (load_analyze ctx fn) lbl = NONE
Proof
  strip_tac >> simp[le_analyze_boundary_result] >>
  match_mp_tac (BETA_RULE (Q.INST
    [`P` |-> `λst. df_boundary NONE st lbl = NONE`]
    le_overwrite_result_invariant)) >>
  simp[df_init_boundary, le_overwrite_boundary] >> metis_tac[]
QED

Theorem le_input_map_invariant[local]:
  P NONE /\ P (SOME FEMPTY) /\ (!a b. P a /\ P b ==> P (load_join a b)) /\
  (!l. P (df_boundary NONE st l)) ==> P (SOME (le_input_map fn st lbl))
Proof
  strip_tac >> PURE_REWRITE_TAC [GSYM le_joined_with_entry] >>
  irule df_joined_val_with_P >> simp[load_edge_transfer_def] >>
  reverse conj_tac >- (Cases_on `fn_entry_label fn` >> simp[]) >>
  rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >>
  simp[df_boundary_def]
QED

Theorem le_analyze_invariant:
  wf_function fn /\ accepts NONE /\ accepts (SOME FEMPTY) /\
  (!a b. accepts a /\ accepts b ==> accepts (load_join a b)) /\
  (!i ll. MEM i (fn_insts fn) /\ accepts ll ==> accepts (load_transfer ctx i ll)) ==>
  (!lbl. accepts (df_boundary NONE (load_analyze ctx fn) lbl)) /\
  (!lbl. accepts (SOME (le_input_map fn (load_analyze ctx fn) lbl)))
Proof
  strip_tac >>
  `!lbl. accepts (df_boundary NONE (load_analyze ctx fn) lbl)` suffices_by
    metis_tac[le_input_map_invariant] >>
  simp[le_analyze_boundary_result] >>
  match_mp_tac (BETA_RULE (Q.INST
    [`P` |-> `λst. !l. accepts (df_boundary NONE st l)`]
    le_overwrite_result_invariant)) >>
  simp[df_init_boundary] >>
  rpt strip_tac >> simp[le_overwrite_boundary] >>
  Cases_on `l = lbl` >> gvs[] >>
  irule le_transfer_fold_invariant >>
  conj_tac >- metis_tac[le_input_map_invariant] >>
  qexists_tac `fn_insts fn` >> simp[EVERY_MEM] >>
  gen_tac >> BasicProvers.TOP_CASE_TAC >> simp[fn_insts_def] >>
  strip_tac >> irule fmp_fn_insts_blocks_intro >>
  metis_tac[venomExecPropsTheory.lookup_block_MEM]
QED

Theorem le_analyze_boundary_supported:
  wf_function fn ==>
  le_lattice_supported (le_generated_keys ctx (fn_insts fn))
    (le_generated_operands (fn_insts fn))
    (df_boundary NONE (load_analyze ctx fn) lbl)
Proof
  strip_tac >>
  mp_tac (Q.INST [`accepts` |->
    `le_lattice_supported (le_generated_keys ctx (fn_insts fn))
     (le_generated_operands (fn_insts fn))`] le_analyze_invariant) >>
  simp[le_join_supported, le_transfer_supported]
QED

Theorem le_analyze_input_supported:
  wf_function fn ==>
  le_lattice_supported (le_generated_keys ctx (fn_insts fn))
    (le_generated_operands (fn_insts fn))
    (SOME (le_input_map fn (load_analyze ctx fn) lbl))
Proof
  strip_tac >>
  mp_tac (Q.INST [`accepts` |->
    `le_lattice_supported (le_generated_keys ctx (fn_insts fn))
     (le_generated_operands (fn_insts fn))`] le_analyze_invariant) >>
  simp[le_join_supported, le_transfer_supported]
QED
