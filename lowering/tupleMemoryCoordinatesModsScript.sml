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

Theorem tuple_place_writable_borrow_apart_mods:
  expr_sim_inv_mods mods cenv cx env ee /\ stmt_state_rel H ctx func cenv cx ee s /\
  local_region cenv ee.scopes s n b sz /\
  local_path_at cenv cx n k (TupleTV tvs) /\
  k + type_memory_size (TupleTV tvs) <= sz /\
  evaluate_type (get_tenv cx) (TupleT tys) = SOME (TupleTV tvs) /\
  i < LENGTH tys /\ writable_place_result cx ee (PlaceR p) /\
  place_ptr_rel cenv cx s (PlaceR p) dw (SOME LocMemory) (Type (EL i tys)) ==>
  b + k + type_memory_size (TupleTV tvs) <= w2n dw \/
  w2n dw + type_memory_size (EL i tvs) <= b + k
Proof
  rpt strip_tac >> Cases_on `p` >>
  gvs[place_ptr_rel_def, slot_loc_def, AllCaseEqs(),
      vyperTargetPlaceWriteTheory.writable_place_result_def,
      vyperPlaceWriteSoundnessTheory.runtime_place_writable_def] >>
  `place_ptr_rel cenv cx s (PlaceR (MemoryPlace s' l)) (b' + n2w k')
     (SOME LocMemory) (Type (EL i tys))` by
    (simp[place_ptr_rel_def] >> metis_tac[]) >>
  drule_all_then strip_assume_tac tuple_place_memory_coordinates_mods >>
  `evaluate_type (get_tenv cx) (EL i tys) = SOME (EL i tvs) /\ i < LENGTH tvs` by
    (gvs[vyperValueTheory.evaluate_type_def,
         vyperValueTheory.evaluate_types_OPT_MMAP, AllCaseEqs()] >>
     drule exprSimAttributeFieldsTheory.opt_mmap_el >>
     disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  gvs[] >> reverse (Cases_on `s' = n`)
  >- (`regions_disjoint b sz base' sz''` by
        (drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
         gvs[local_ptrs_rel_def] >> metis_tac[]) >>
      gvs[regions_disjoint_def] >> decide_tac) >>
  gvs[local_region_def,local_path_at_def] >>
  drule_all_then assume_tac tuple_local_entry_type_mods >> gvs[] >>
  `tuple_place_no_tuple_step entry.type l` by
    (irule tuple_place_mutable_path_barrier >> metis_tac[]) >>
  irule tuple_place_tuple_barrier_apart >>
  conj_tac >- metis_tac[listTheory.EL_MEM] >>
  qexistsl [`path`, `l`, `entry.type`] >> simp[]
QED
