Theory concretizeReachability
Ancestors
  cfgReachability concretizeStepStructure concretizeStageShape concretizeMemLocDefs
  venomWf venomInst cfgWf list pred_set finite_map

Theorem concretize_preserves_all_reachable:
  wf_function fn /\ all_reachable fn /\
  concretize_function_fuel_in_context fuel ctx reserved fn = SOME fn' ==>
  all_reachable fn'
Proof
  strip_tac >>
  `EVERY bb_well_formed fn.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  Cases_on `fn.fn_eom`
  >- (drule_all concretize_function_fresh_positions >> strip_tac >>
  `fn'.fn_blocks = (concretize_function_with_positions layout.cl_positions fn).fn_blocks` by
    (Cases_on `ctx.ctx_entry = SOME fn.fn_name` >>
     gvs[apply_context_concretize_layout_def, apply_concretize_layout_def]) >>
  qpat_x_assum `fn' = _` kall_tac >>
  irule cfg_preserves_all_reachable >> qexists_tac `fn` >> simp[] >>
  `fn_labels fn' = fn_labels (concretize_function_with_positions layout.cl_positions fn) /\
   fn_entry_label fn' = fn_entry_label (concretize_function_with_positions layout.cl_positions fn) /\
   fn_cfg_edge fn' = fn_cfg_edge (concretize_function_with_positions layout.cl_positions fn)` by
    simp[fn_labels_def, fn_entry_label_def, entry_block_def, FUN_EQ_THM, fn_cfg_edge_def] >>
  simp[concretize_positions_labels, concretize_positions_entry_label, FUN_EQ_THM,
       concretize_positions_cfg_edge]) >>
  gvs[concretize_function_fuel_in_context_def, fn_has_static_layout_def, AllCaseEqs()]
QED
