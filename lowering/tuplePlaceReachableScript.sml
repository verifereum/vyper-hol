(* Actual target reachability and full borrowed extents. *)
Theory tuplePlaceReachable
Ancestors
  vyperLocalAccessFrame vyperTypeEnv vyperPlaceResultTyping vyperTypeInvariants vyperValue
  vyperTypeSystem vyperValueOperation targetPlaceSim targetPlaceSimCasesBase
  vyperInterpreter vyperState
  tuplePlaceGeometry tuplePlaceBorrow bodySimAugPlaceLoad
  exprSimPopNestedLocalSource vyperTargetPlaceWrite bodyExprPreFacts
  vyperTypeCallStackSoundness vyperTypeCallGraph exprSimHypsDefs supportedTargets
  vyperPlaceWriteSoundness exprLoweringProps compileEnv loweringStateRelDefs loweringPosts exprSimProps pair

Theorem tuple_place_local_path_extent:
  expr_sim_inv cenv cx env ee /\
  stmt_state_rel H ctx func cenv cx ee s /\
  local_region cenv ee.scopes s n b sz /\
  local_path_at cenv cx n k tv ==>
  k + type_memory_size tv <= sz
Proof
  rpt strip_tac >>
  gvs[local_region_def, local_path_at_def] >>
  `evaluate_type (get_tenv cx) t0 = SOME entry.type` by
    (drule aug_place_entry_type_agrees >> metis_tac[]) >>
  gvs[] >> drule mem_path_offset_sound >> strip_tac >>
  gvs[stmt_state_rel_def, state_rel_def, local_ptrs_rel_def] >>
  res_tac >> gvs[]
QED

Theorem tuple_place_base_target_adapter:
  eval_base_place cx bt ee = (INL (PlaceR p),ee) ==>
  eval_target_place cx bt ee = (INL p,ee)
Proof
  simp[vyperInterpreterTheory.eval_target_place_eq, vyperStateTheory.bind_def,
       vyperStateTheory.get_place_def, vyperStateTheory.return_def]
QED

(* Coordinate interface for live memory places; no write is needed. *)
Theorem tuple_place_memory_coordinates:
  expr_sim_inv cenv cx env ee /\ stmt_state_rel H ctx func cenv cx ee s /\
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
  rpt strip_tac >> gvs[place_ptr_rel_def] >>
  `evaluate_type (get_tenv cx) t0 = SOME entry.type` by
    (drule aug_place_entry_type_agrees >> metis_tac[]) >> gvs[] >>
  `local_ptrs_rel func cenv ee.scopes s` by
    metis_tac[stmt_state_rel_def, state_rel_def] >>
  `w2n b + sz <= s.vs_alloca_next /\ type_memory_size entry.type <= sz` by
    (gvs[local_ptrs_rel_def] >>
     first_x_assum (drule_all_then strip_assume_tac) >> gvs[]) >>
  `s.vs_alloca_next < dimword (:256)` by
    metis_tac[exprLoweringPropsTheory.alloca_room_next_lt, stmt_state_rel_def] >>
  drule mem_path_offset_sound >> strip_tac >>
  `k < dimword (:256) /\ w2n b + k < dimword (:256)` by decide_tac >>
  `w2n (b + n2w k) = w2n b + k` by
    (`w2n (b + n2w k) = w2n b + w2n ((n2w k):bytes32)` suffices_by simp[] >>
     irule wordsTheory.w2n_add_2 >> simp[] >> decide_tac) >>
  qexistsl [`w2n b`, `sz`] >>
  simp[local_region_def, local_path_at_def] >> metis_tac[]
QED

(* A successful memory target follows the checked path from its local root.
   The offset supplies the shape of the index value even when the index
   expression calls an internal function. *)
