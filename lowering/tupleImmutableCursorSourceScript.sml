(* Source and layout facts used when a widened tuple cursor writes a bare
 * immutable. The owner of the immutable need not be the active module. *)
Theory tupleImmutableCursorSource
Ancestors exprSimHypsDefs exprBodyPreProps tuplePlaceSource vyperPlaceWriteSoundness
  vyperPlaceTyping vyperPlaceStoragePreservation stmtPoppedKeys
  vyperTypeStoragePreservation compileEnv finite_map vyperState vyperTypeInvariants alist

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
