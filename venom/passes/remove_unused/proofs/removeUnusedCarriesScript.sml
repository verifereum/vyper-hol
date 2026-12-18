Theory removeUnusedCarries
Ancestors
  cfgReachability removeUnusedDefs removeUnusedProofs removeUnusedStructProofs
  removeUnusedFnProofs removeUnusedCorrectnessProofs
  cfgWf venomWf venomInst list pred_set While

Triviality rusp_reachable:
  wf_function fn /\ all_reachable fn ==>
  all_reachable (remove_unused_single_pass_with preserve fn)
Proof
  strip_tac >> irule cfg_preserves_all_reachable >> qexists_tac `fn` >>
  simp[rusp_preserves_entry_label, rusp_preserves_labels, rusp_cfg_edge_eq]
QED

Theorem remove_unused_preserves_wf_ssa:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  wf_ssa (remove_unused_function fn)
Proof
  strip_tac >> simp[remove_unused_function_instance, remove_unused_function_with_def] >>
  Cases_on `remove_unused_iterate_with remove_unused_must_preserve_op fn` >> simp[] >>
  fs[remove_unused_iterate_with_def] >>
  metis_tac[owhile_preserves_bundle, wf_ssa_def, fn_inst_wf_nop_outputs_empty]
QED

Triviality remove_unused_iterate_reachable:
  !fn fn'. remove_unused_iterate_with preserve fn = SOME fn' ==>
    wf_function fn /\ all_reachable fn ==> wf_function fn' /\ all_reachable fn'
Proof
  simp[remove_unused_iterate_with_def] >>
  ho_match_mp_tac OWHILE_IND >> simp_tac std_ss [BETA_THM] >>
  rpt strip_tac >> metis_tac[rusp_preserves_wf_function, rusp_reachable]
QED

Theorem remove_unused_preserves_all_reachable:
  wf_function fn /\ all_reachable fn ==>
  all_reachable (remove_unused_function fn)
Proof
  strip_tac >> simp[remove_unused_function_instance, remove_unused_function_with_def] >>
  Cases_on `remove_unused_iterate_with remove_unused_must_preserve_op fn` >>
  simp[] >> metis_tac[remove_unused_iterate_reachable]
QED
