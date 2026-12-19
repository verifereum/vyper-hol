Theory cseReachability
Ancestors
  cfgReachability cseDefs cseSsaProps cseTransformProps
  passSharedDefs passSharedProps
  cfgWf venomWf venomInst list pred_set While

Triviality single_pass_reachable:
  all_reachable fn ==> all_reachable (cse_single_pass cutoff fn)
Proof
  strip_tac >> irule cfg_preserves_all_reachable >>
  qexists_tac `fn` >> simp[cse_single_pass_cfg]
QED

Triviality iterate_reachable:
  !fn fn'. cse_iterate cutoff fn = SOME fn' ==>
           wf_function fn /\ all_reachable fn ==>
           wf_function fn' /\ all_reachable fn'
Proof
  simp[cse_iterate_def] >>
  ho_match_mp_tac OWHILE_IND >> simp_tac std_ss [BETA_THM] >>
  rpt strip_tac >> metis_tac[single_pass_reachable, cse_single_pass_preserves_wf_function]
QED

Theorem clear_nops_cfg:
  wf_function func ==>
  fn_cfg_edge (clear_nops_function func) = fn_cfg_edge func /\
  fn_dominates (clear_nops_function func) = fn_dominates func
Proof
  strip_tac >>
  `fn_cfg_edge (clear_nops_function func) = fn_cfg_edge func` by (
    `!bb. MEM bb func.fn_blocks ==>
          bb_succs (clear_nops_block bb) = bb_succs bb` by
      metis_tac[clear_nops_succs, wf_function_def] >>
    simp[FUN_EQ_THM, fn_cfg_edge_def, clear_nops_function_def,
         MEM_MAP, PULL_EXISTS] >>
    rpt gen_tac >> eq_tac >> strip_tac >>
    rename1 `MEM bb func.fn_blocks` >>
    first_x_assum drule >> strip_tac >>
    qexists_tac `bb` >> fs[clear_nops_block_def]) >>
  `!path. is_fn_path (clear_nops_function func) path = is_fn_path func path` by (
    Induct >> simp[is_fn_path_def] >>
    gen_tac >> Cases_on `path` >> fs[is_fn_path_def]) >>
  simp[FUN_EQ_THM, fn_dominates_def, fn_reachable_def,
       clear_nops_preserves_entry_label]
QED

Triviality cleanup_reachable:
  wf_function fn /\ all_reachable fn ==>
  all_reachable (clear_nops_function fn)
Proof
  strip_tac >> drule clear_nops_cfg >> strip_tac >>
  irule cfg_preserves_all_reachable >> qexists_tac `fn` >>
  simp[clear_nops_preserves_entry_label] >>
  simp[fn_labels_def, clear_nops_function_def, MAP_MAP_o, combinTheory.o_DEF,
       clear_nops_block_def]
QED

Theorem cse_preserves_all_reachable:
  wf_function fn /\ all_reachable fn ==> all_reachable (cse_function cutoff fn)
Proof
  strip_tac >> simp[cse_function_def] >>
  Cases_on `cse_iterate cutoff fn` >> simp[cleanup_reachable] >>
  metis_tac[iterate_reachable, cleanup_reachable]
QED
