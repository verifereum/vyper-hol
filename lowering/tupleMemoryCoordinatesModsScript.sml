(* Geometry of memory targets; the linked invariant supplies local typing. *)
Theory tupleMemoryCoordinatesMods
Ancestors tuplePlaceReachable tuplePlacePointerReady stateRelProj exprBodyPreProps
  vyperTypeInvariants exprSimHypsDefs tuplePlaceGeometry bodySimAugPlaceLoad
  exprLoweringProps loweringPosts loweringStateRelDefs words finite_map exprSimProps

Theorem tuple_local_entry_type_mods:
  expr_sim_inv_mods mods cenv cx env s /\ lookup_scopes id s.scopes = SOME entry /\
  cenv.ce_var_type id = SOME ty ==>
  evaluate_type (get_tenv cx) ty = SOME entry.type
Proof
  strip_tac >> drule_then assume_tac expr_sim_inv_mods_env >>
  fs[env_consistent_def,env_scopes_consistent_def] >>
  `IS_SOME (FLOOKUP env.var_types id)` by
    (qpat_assum `!id entry. _` drule >> simp[]) >>
  Cases_on `FLOOKUP env.var_types id` >> gvs[expr_sim_inv_mods_def] >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem tuple_place_memory_coordinates_mods:
  expr_sim_inv_mods mods cenv cx env ee /\ stmt_state_rel H ctx func cenv cx ee s /\
  lookup_scopes id ee.scopes = SOME entry /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) dw
    (SOME LocMemory) (Type ty) ==>
  ?base sz root_tv off tv.
    local_region cenv ee.scopes s id base sz /\
    local_path_at cenv cx id off tv /\
    mem_path_offset root_tv path = SOME (off,tv) /\
    root_tv = entry.type /\
    evaluate_type (get_tenv cx) ty = SOME tv /\
    w2n dw = base + off /\ off + type_memory_size tv <= sz
Proof
  strip_tac >> gvs[place_ptr_rel_def] >>
  drule_all_then assume_tac tuple_local_entry_type_mods >> gvs[] >>
  drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  `w2n b + sz <= s.vs_alloca_next /\ type_memory_size entry.type <= sz` by
    (gvs[local_ptrs_rel_def] >>
     first_x_assum (drule_all_then strip_assume_tac) >> gvs[]) >>
  `s.vs_alloca_next < dimword (:256)` by
    metis_tac[alloca_room_next_lt,stmt_state_rel_alloca_room] >>
  drule mem_path_offset_sound >> strip_tac >>
  `k < dimword (:256) /\ w2n b + k < dimword (:256)` by decide_tac >>
  `w2n (b + n2w k) = w2n b + k` by
    (`w2n (b + n2w k) = w2n b + w2n ((n2w k):bytes32)` suffices_by simp[] >>
     irule wordsTheory.w2n_add_2 >> simp[] >> decide_tac) >>
  qexistsl [`w2n b`, `sz`] >>
  simp[local_region_def, local_path_at_def] >> metis_tac[]
QED
