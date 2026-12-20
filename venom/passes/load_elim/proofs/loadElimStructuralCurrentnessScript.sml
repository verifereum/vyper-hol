Theory loadElimStructuralCurrentness
Ancestors
  loadElimHomogeneousCurrentness loadElimGeneratorPostValidity
  loadElimReachedNormalize loadElimOperandValidity loadElimNormalizeHelpers
  loadElimSingletonAvailability loadElimSingletonSuffix loadElimOccurrence
  loadElimKeyShapeInvariant loadElimKeyRead loadElimTransferProvenance loadElimDefs
  analysisSimProofsBase dfgDefs dfAnalyzeDefs cfgDefs venomWf venomState
  basePtrDefs list finite_map

Theorem le_occ_step_operands_valid:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ MEM (StepOcc bb n k u t) es ==>
  le_inst_operands_valid (dfg_build_function fn) (EL n bb.bb_instructions) u
Proof
  strip_tac >> drule_all le_occ_prefix_step_before >> strip_tac >>
  drule_all le_occ_step_static >> strip_tac >>
  simp[le_inst_operands_valid_def, EVERY_MEM] >> rpt strip_tac >>
  irule le_frame_use_chain_valid >> metis_tac[le_occ_prefix_forget]
QED
