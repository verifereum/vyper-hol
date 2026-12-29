Theory removeUnusedCarries
Ancestors
  cfgReachability removeUnusedDefs removeUnusedProofs removeUnusedStructProofs
  removeUnusedFnProofs removeUnusedCorrectnessProofs
  cfgWf venomWf venomInst list pred_set While

Theorem remove_unused_preserves_wf_ssa:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  wf_ssa (remove_unused_function fn)
Proof
  strip_tac >> simp[remove_unused_function_instance] >>
  metis_tac[remove_unused_worklist_structure]
QED

Theorem remove_unused_preserves_all_reachable:
  wf_function fn /\ all_reachable fn ==>
  all_reachable (remove_unused_function fn)
Proof
  strip_tac >> simp[remove_unused_function_instance] >>
  qabbrev_tac `fn' = remove_unused_function_with remove_unused_must_preserve_op fn` >>
  irule cfg_preserves_all_reachable >> qexists_tac `fn` >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by metis_tac[remove_unused_worklist_structure, markerTheory.Abbrev_def] >>
  simp[] >> conj_tac
  >- simp[Abbr `fn'`, ru_function_entry_label] >>
  mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn`, `preserve` |-> `remove_unused_must_preserve_op`]
    remove_unused_worklist_filter)) >>
  qpat_assum `Abbrev (fn' = _)` (fn th =>
    PURE_ONCE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  strip_tac >> simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]
QED
