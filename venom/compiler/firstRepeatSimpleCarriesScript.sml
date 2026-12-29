Theory firstRepeatSimpleCarries
Ancestors
  firstRepeatCfg firstRepeatPhi firstRepeatCarry phiSsa phiTransform
  affineFoldingDefs affineFoldingProofs affineFoldingWfSsa
  assignElimPassProofs assignElimStructure assignElimDefs passTransform
  o2UnitShapeDefs unitShapeDefs passSharedDefs venomInst venomWf list

Theorem phi_elimination_first_repeat_carry:
  wf_function func /\
  fn_first_repeat_preds_bounded func /\ fn_first_repeat_phis_non_degenerate func ==>
  fn_first_repeat_preds_bounded (phiTransform$transform_function func) /\
  fn_first_repeat_phis_non_degenerate (phiTransform$transform_function func)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
  `fn_labels (phiTransform$transform_function func) = fn_labels func` by
    (simp[fn_labels_def, phiTransformTheory.transform_function_def, MAP_MAP_o, combinTheory.o_DEF,
          phi_guarded_block_label] >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
     Cases_on `cfg_reachable_of (cfg_analyze func) x.bb_label` >>
     simp[transform_block_def]) >>
  irule fn_first_repeat_carry >> qexists_tac `func` >>
  simp[phi_transform_cfg_edge] >>
  simp[phiTransformTheory.transform_function_def, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> BasicProvers.TOP_CASE_TAC >> gvs[] >>
  fs[transform_block_def, transform_insts_def, phi_partition_insts_def, MEM_MAP, MEM_FILTER] >>
  metis_tac[transform_inst_kept_phi]
QED

Theorem affine_folding_first_repeat_carry:
  ALL_DISTINCT (fn_labels func) /\
  fn_first_repeat_preds_bounded func /\ fn_first_repeat_phis_non_degenerate func ==>
  fn_first_repeat_preds_bounded (af_transform_function func) /\
  fn_first_repeat_phis_non_degenerate (af_transform_function func)
Proof
  strip_tac >>
  irule fn_first_repeat_carry >> qexists_tac `func` >>
  simp[fn_labels_def, af_transform_function_labels, af_cfg] >>
  rpt strip_tac >>
  qspec_then `func` assume_tac af_transform_blocks >>
  drule_all_then (qx_choose_then `old_bb` (strip_assume_tac o BETA_RULE)) LIST_REL_MEM_IMP_R >>
  qpat_x_assum `LIST_REL _ func.fn_blocks _` kall_tac >>
  drule_all_then (qx_choose_then `old` (strip_assume_tac o BETA_RULE)) LIST_REL_MEM_IMP_R >>
  `old.inst_opcode = PHI` by metis_tac[af_transform_inst_not_phi] >>
  qexistsl_tac [`old_bb`, `old`] >> fs[af_transform_inst_def]
QED

Theorem assign_elim_first_repeat_carry:
  wf_function func /\ fn_shape_ok_at ShapeO2 func /\
  fn_first_repeat_preds_bounded func /\ fn_first_repeat_phis_non_degenerate func ==>
  fn_first_repeat_preds_bounded (assign_elim_function func) /\
  fn_first_repeat_phis_non_degenerate (assign_elim_function func)
Proof
  strip_tac >>
  `assign_elim_pin_label_safe func` by
    (irule assign_elim_pin_shape_o2_label_safe >> fs[fn_shape_ok_at_def]) >>
  `fn_cfg_edge (assign_elim_function func) = fn_cfg_edge func` by
    (irule pin_cfg_edge >> fs[assign_elim_pin_label_safe_def] >> first_assum ACCEPT_TAC) >>
  `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
  `fn_labels (assign_elim_function func) = fn_labels func` by
    simp[fn_labels_def, assign_elim_function_def, function_map_transform_def,
         MAP_MAP_o, combinTheory.o_DEF] >>
  irule fn_first_repeat_carry >> qexists_tac `func` >>
  simp[pin_block_mem, pin_list_mem, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED
