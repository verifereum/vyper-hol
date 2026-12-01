Theory exprSimPopNestedLocalHandoff
Ancestors
  exprSimPopNestedLocalSource exprSimSource gasSummary targetPlaceSim
  stmtSimForArrayFrame vyperReadOnlyTargets vyperTypeContract vyperTypeSystem
  loweringPosts vyperState exprSimProps exprLoweringProps compileEnv loweringStateRelDefs
  exprSimAttributeFields valueEncoding finite_map words exprSimHypsDefs
  vyperTypeInvariants memoryValueEncoding

Theorem place_access_target_root:
  !bt attrs. FST (place_access bt attrs) = target_root bt
Proof
  completeInduct_on `base_assignment_target_size bt` >>
  Cases_on `bt` >> simp[place_access_def, target_root_def] >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

(* This boundary is independent of the path's final type.  Root type
   coherence is supplied by the source environment, not by pointer bytes. *)
Theorem memory_target_encoding_handoff:
  target_post H ctx func cenv cx es sa sb s0 es'
    (PlaceR (MemoryPlace id path)) (Type ty) (hdr,loc,pt) s /\
  lookup_scopes id es'.scopes = SOME entry /\
  value_has_type entry.type entry.value /\
  cenv.ce_var_type id = SOME root_ty /\
  evaluate_type (get_tenv cx) root_ty = SOME entry.type ==>
  loc = SOME LocMemory /\ pt = SOME (value_type_place (Type ty)) /\
  stmt_state_rel H ctx func cenv cx es' s /\
  wb_frame cenv es es' sa s0 s /\
  (!x. hdr = Var x ==> not_fresh_at sb x) /\
  ?p b sz k tv w.
    FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz) /\
    lookup_var p s = SOME b /\
    eval_operand hdr s = SOME w /\ w = b + n2w k /\
    w2n w = w2n b + k /\
    local_region cenv es'.scopes s id (w2n b) sz /\
    w2n b + sz < dimword (:256) /\
    type_memory_size entry.type <= sz /\
    val_wf entry.type entry.value /\
    val_in_memory entry.type entry.value (w2n b) s.vs_memory /\
    mem_path_offset entry.type path = SOME (k,tv) /\
    evaluate_type (get_tenv cx) ty = SOME tv /\
    local_path_at cenv cx id k tv /\
    k + type_memory_size tv <= sz
Proof
  strip_tac >>
  gvs[target_post_def, place_ptr_rel_def] >>
  `local_ptrs_rel func cenv es'.scopes s` by
    gvs[stmt_state_rel_def, state_rel_def] >>
  `?b'. lookup_var p s = SOME b' /\
     type_memory_size entry.type <= sz /\
     val_wf entry.type entry.value /\
     val_in_memory entry.type entry.value (w2n b') s.vs_memory` by
    (fs[local_ptrs_rel_def] >>
     qpat_x_assum `!name entry p sz. _` drule_all >> strip_tac >>
     gvs[] >> metis_tac[memory_value_rel_val_in_memory]) >>
  gvs[] >>
  `local_region cenv es'.scopes s id (w2n b) sz` by
    (simp[local_region_def] >> metis_tac[]) >>
  `w2n b + sz < dimword (:256)` by
    (drule stmt_state_rel_region_lt >> metis_tac[]) >>
  `k + type_memory_size tv <= sz` by
    (drule mem_path_offset_sound >> strip_tac >> decide_tac) >>
  `w2n (b + n2w k) = w2n b + k` by
    (irule buffer_offset_no_wrap >> qexists_tac `sz` >> simp[] >> decide_tac) >>
  simp[wb_frame_def] >> conj_tac
  >- first_assum ACCEPT_TAC >>
  simp[local_path_at_def] >> metis_tac[]
QED
