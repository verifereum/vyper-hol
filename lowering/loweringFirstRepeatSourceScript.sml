Theory loweringFirstRepeatSource
Ancestors
  loweringFirstRepeatCompose loweringFirstRepeatPackage loweringShapeDefs
  firstRepeatCfg unitShapeDefs venomInst venomWf vyperCompiler
  list sorting pred_set

Triviality first_block_no_preds_edges:
  first_block_no_preds func /\ fn_entry_label func = SOME entry ==>
  !src. ~fn_cfg_edge func src entry
Proof
  Cases_on `func.fn_blocks` >>
  gvs[first_block_no_preds_def, fn_entry_label_def, entry_block_def, fn_cfg_edge_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem extracted_source_regions_first_repeat_preds:
  extract_context_with_internals entry internals st = SOME (unit.cu_context,data) /\
  o1_source_unit_ok unit /\
  EVERY (\func. func.fn_name IN exposed) unit.cu_context.ctx_functions /\
  lowering_loop_regions exposed (fn with fn_blocks := all_blocks st) ==>
  !func lbl. MEM func unit.cu_context.ctx_functions /\ fn_first_repeat_label func lbl ==>
    num_preds func lbl = 2
Proof
  strip_tac >> rpt strip_tac >>
  drule_all extracted_function_segment >> strip_tac >>
  `!lbl. fn_first_repeat_label raw lbl ==> num_preds raw lbl = 2` suffices_by
    metis_tac[permuted_blocks_first_repeat_preds] >>
  rpt strip_tac >> irule (MP_CANON lowering_loop_regions_segment_first_repeat) >> simp[] >>
  fs[o1_source_unit_ok_def, unit_shape_ok_def, fn_shape_ok_def, EVERY_MEM] >>
  conj_tac
  >- (drule PERM_MEM_EQ >> simp[fn_cfg_edge_def] >> strip_tac >>
      metis_tac[first_block_no_preds_edges, fn_cfg_edge_def]) >>
  qexistsl_tac [`exposed`,`post`,`pre`,`fn with fn_blocks := all_blocks st`] >>
  simp[] >> metis_tac[]
QED
