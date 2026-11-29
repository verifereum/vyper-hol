Theory tuplePlaceLinkedWrite
Ancestors
  tuplePlaceSource exprSimHypsDefs vyperPlaceWriteSoundness vyperPlaceTyping
  vyperTypeStoragePreservation vyperPlaceStoragePreservation stmtPoppedKeys

Theorem tuple_place_linked_write_inv:
  expr_sim_inv_mods mods cenv cx env st /\ runtime_place_typed cx st p tv /\
  value_has_type tv v /\ storage_place_region cx p /\
  write_place cx p v st = (res,st') ==>
  expr_sim_inv_mods mods cenv cx env st'
Proof
  strip_tac >>
  drule_then assume_tac tuple_place_write_outcomes >>
  gvs[expr_sim_inv_mods_def] >>
  metis_tac[write_place_preserves_env_consistent,
            write_place_preserves_state_well_typed,
            write_place_preserves_accounts_well_typed,
            write_place_popped_keys_indexed]
QED
