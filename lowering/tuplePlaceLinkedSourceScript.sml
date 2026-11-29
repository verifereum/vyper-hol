Theory tuplePlaceLinkedSource
Ancestors
  tuplePlaceWriteOutcome tuplePlaceSourceHead targetLocalLive
  vyperStoragePlaceProvenance vyperStoragePlaceObserved placeStoreStorage
  vyperStorageBackend vyperTypeInvariants words[qualified]
  exprSimHypsDefs exprSimPopNestedLocalSource vyperPlaceResultTyping
  vyperTargetPlaceWrite vyperPlaceWriteSoundness vyperPlaceTyping
  stmtPoppedKeys vyperPlaceFrames vyperTypeStoragePreservation
  vyperStoragePlaceRegion vyperValue vyperInterpreter vyperState
  finite_map list arithmetic tuplePlaceSource vyperTypeExprSoundness

Theorem tuple_place_linked_entry_type:
  expr_sim_inv_mods mods cenv cx env st /\
  lookup_scopes id st.scopes = SOME entry /\
  cenv.ce_var_type id = SOME ty ==>
  evaluate_type (get_tenv cx) ty = SOME entry.type
Proof
  strip_tac >>
  fs[expr_sim_inv_mods_def, env_consistent_def, env_scopes_consistent_def] >>
  `?ety. FLOOKUP env.var_types id = SOME ety` by
    metis_tac[optionTheory.IS_SOME_EXISTS] >>
  metis_tac[optionTheory.SOME_11]
QED
