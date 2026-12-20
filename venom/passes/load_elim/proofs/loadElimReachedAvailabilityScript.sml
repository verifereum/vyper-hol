Theory loadElimReachedAvailability
Ancestors
  loadElimReachableSSA loadElimSingletonCurrentness loadElimExitCurrentness
  loadElimOccurrencePredecessor loadElimConfiguredGeneration
  loadElimGenerationSound loadElimTransferProvenance venomState
  loadElimSingletonSuffix loadElimOccurrence
  loadElimKeyRead loadElimActualGeneration venomExecProofs
  venomExecSemantics loadElimDefs finite_map words list
  o2RootOccurrence

Theorem le_configured_generation_available:
  le_configured_context ctx /\ le_transfer_generates ctx inst key op /\
  step_inst fuel C inst s = OK t ==> ?w. eval_operand op t = SOME w
Proof
  strip_tac >> fs[le_transfer_generates_def]
  >- (drule_all le_configured_load_opcode >> strip_tac >>
      drule_all le_generating_load_address_exists >> strip_tac >>
      drule_all le_generating_load_state >> strip_tac >>
      gvs[eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  drule_all le_configured_store_opcode >> strip_tac >>
  drule_all le_generating_store_address_exists >> strip_tac >>
  drule_all le_generating_store_state >> strip_tac >>
  Cases_on `op` >> gvs[eval_operand_def, lookup_var_def]
QED
