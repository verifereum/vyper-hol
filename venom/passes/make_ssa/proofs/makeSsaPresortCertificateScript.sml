Theory makeSsaPresortCertificate
Ancestors
  makeSsaCurrentSourceCuts makeSsaCurrentTreeTrace makeSsaDefs venomInst venomWf

Theorem make_ssa_presort_stages:
  entry_block fn = SOME eb /\ make_ssa_current_fn s fn = (fn',s') ==>
  ?defs ins si ctrs renamed.
    defs = compute_defs (MAP THE (FILTER IS_SOME
      (MAP (\lbl. lookup_block lbl fn.fn_blocks) (current_dom_postorder fn)))) /\
    add_phi_nodes_supply s (current_frontier_map fn) (current_pred_map fn)
      (select_current_live_in (blocks_have_leading_phi fn.fn_blocks)
        (liveness_analyze fn) fn) fn.fn_blocks defs = (ins,si) /\
    rename_current_blocks si (init_current_rename_state defs) ins
      (current_succ_map fn) (current_dom_tree fn) = (ctrs,s',renamed) /\
    fn' = fn with fn_blocks :=
      MAP make_ssa_order_block
        (simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed)
Proof
  strip_tac >>
  `fn_entry_label fn = SOME eb.bb_label` by
    fs[entry_block_def, fn_entry_label_def, AllCaseEqs()] >>
  gvs[make_ssa_current_fn_def, current_frontier_map_def, current_pred_map_def,
    current_succ_map_def, current_dom_postorder_def, current_dom_tree_def] >>
  pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  metis_tac[]
QED

Theorem make_ssa_presort_certificate_exists:
  wf_function fn /\ all_reachable fn /\ entry_block fn = SOME eb /\
  make_ssa_current_fn s fn = (fn',s') ==>
  ?fn0 A H events.
    current_structural_certificate s fn fn0 s' A H events /\
    fn' = fn0 with fn_blocks := MAP make_ssa_order_block fn0.fn_blocks
Proof
  strip_tac >> drule_all make_ssa_presort_stages >> strip_tac >>
  qpat_x_assum `defs = _` SUBST_ALL_TAC >>
  drule_all current_actual_tree_trace >>
  disch_then (qspecl_then [`[]`, `CurrentDefault`] strip_assume_tac) >>
  qexistsl_tac [`fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed`,
    `current_annotation_map ins annsss`, `H'`, `events`] >>
  simp[current_structural_certificate_def] >> metis_tac[]
QED
