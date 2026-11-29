(* Source and layout facts used when a widened tuple cursor writes a bare
 * immutable. The owner of the immutable need not be the active module. *)
Theory tupleImmutableCursorSource
Ancestors exprSimHypsDefs exprBodyPreProps tuplePlaceSource vyperPlaceWriteSoundness
  vyperPlaceTyping vyperPlaceStoragePreservation stmtPoppedKeys
  vyperTypeStoragePreservation compileEnv finite_map vyperState vyperTypeInvariants alist

Theorem tuple_place_write_inv_mods:
  expr_sim_inv_mods mods ce cx env st /\ runtime_place_typed cx st p tv /\
  value_has_type tv v /\ storage_place_region cx p /\
  write_place cx p v st = (res,st') ==>
  expr_sim_inv_mods mods ce cx env st'
Proof
  strip_tac >>
  drule_then assume_tac tuple_place_write_outcomes >>
  gvs[expr_sim_inv_mods_def] >>
  metis_tac[write_place_preserves_env_consistent,
            write_place_preserves_state_well_typed,
            write_place_preserves_accounts_well_typed,
            write_place_popped_keys_indexed]
QED

Theorem tuple_immutable_source_lookup:
  expr_sim_inv_mods mods ce cx env es /\
  FLOOKUP env.bare_globals (src,id) = SOME ty /\
  evaluate_type (get_tenv cx) ty = SOME tv ==>
  ?imms old. ALOOKUP es.immutables cx.txn.target = SOME imms /\
    FLOOKUP (get_source_immutables src imms) id = SOME (tv,old)
Proof
  strip_tac >>
  drule expr_sim_inv_mods_env >>
  simp[vyperTypeInvariantsTheory.env_consistent_def] >> strip_tac >>
  fs[vyperTypeInvariantsTheory.env_immutables_consistent_def] >>
  first_assum (drule_then assume_tac) >>
  Cases_on `ALOOKUP es.immutables cx.txn.target` >>
  gvs[vyperStateTheory.get_source_immutables_def] >>
  metis_tac[optionTheory.IS_SOME_EXISTS,pairTheory.pair_CASES]
QED
