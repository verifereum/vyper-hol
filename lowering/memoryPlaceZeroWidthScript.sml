Theory memoryPlaceZeroWidth
Ancestors
  memoryPlaceStorePost placeMemoryStateRebuild exprSimPop exprSimProps
  stateRelProj valueEncodingProofs memoryValueEncoding loweringPosts
  vyperTypeStatePreservation vyperTypeValues exprLoweringProps
  loweringStateRelDefs bodyPtrDefs

(* Zero-width writes can change the source scope entry, but do not change
   any machine byte, even when the destination is below the ghost floor. *)
Theorem memory_place_zero_width_post:
  state_well_typed ee /\
  stmt_state_rel H ctx func cenv cx ee s /\
  ghost_inv_at D lo d cenv cx ee G tn s /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) dw (SOME LocMemory) (Type ty) /\
  evaluate_type (get_tenv cx) ty = SOME dtv /\
  type_memory_size dtv = 0 /\ value_has_type dtv v /\ val_wf dtv v /\
  write_place cx (MemoryPlace id path) v ee = (INL (),ff) /\
  (!en t0. lookup_scopes id ee.scopes = SOME en /\ cenv.ce_var_type id = SOME t0 ==>
    evaluate_type (get_tenv cx) t0 = SOME en.type) ==>
  stmt_state_rel H ctx func cenv cx ff s /\ ghost_inv_at D lo d cenv cx ff G tn s
Proof
  strip_tac >> drule write_memory_place_entry_update >> strip_tac >>
  qpat_x_assum `place_ptr_rel _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [place_ptr_rel_def]) >>
  `tv0 = entry.type /\ tv = dtv` by
    (fs[] >> metis_tac[optionTheory.SOME_11]) >>
  `value_has_type entry.type entry.value` by
    (irule lookup_scopes_state_well_typed_value_has_type >> qexistsl [`id`,`ee`] >> simp[]) >>
  `well_formed_type_value entry.type` by
    metis_tac[evaluate_type_well_formed_type_value] >>
  `mem_path_offset entry.type path = SOME (k,dtv)` by metis_tac[] >>
  `!a mem. val_in_memory dtv v a mem` by
    (irule return_zero_wf_memory >> simp[]) >>
  conj_tac >- suspend "state" >>
  suspend "ghost"
QED

Resume memory_place_zero_width_post[state]:
  `local_ptrs_rel func cenv ee.scopes s` by metis_tac[stmt_state_rel_local_ptrs_alloca] >>
  `local_ptrs_rel func cenv ff.scopes s` by
    (irule memory_place_write_local_ptrs >>
     goal_assum (drule_at (Pat `write_place _ _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `lookup_var _ _ = SOME b`)) >>
     goal_assum (drule_at (Pat `mem_path_offset entry.type _ = SOME (_,dtv)`)) >>
     qexists_tac `sz` >> simp[]) >>
  `immutable_base_zero cenv s` by metis_tac[stmt_state_rel_immutable_base_zero] >>
  irule exprSimPopTheory.pop_stmt_state_rel >> simp[] >>
  qexistsl [`ee`,`s`] >> simp[venomStateTheory.venom_state_component_equality] >>
  conj_tac
  >- (simp[local_region_def] >> qx_gen_tac `name` >> rpt gen_tac >>
      strip_tac >> qexists_tac `name` >> Cases_on `name = id` >> metis_tac[]) >>
  gen_tac >> disch_tac >>
  qpat_assum `stmt_state_rel _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [stmt_state_rel_def,state_rel_def]) >>
  Cases_on `src = cenv.ce_module` >> fs[optionTheory.IS_SOME_EXISTS] >> metis_tac[]
QED

Resume memory_place_zero_width_post[ghost]:
  qpat_x_assum `ghost_inv_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[ghost_inv_at_def] >> strip_tac >>
  `ptr_covers G tn p s sz /\
   (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
     val_in_memory entry.type entry.value (w2n b) mem)` by
    (first_x_assum (drule_all_then strip_assume_tac) >> simp[]) >>
  `!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory entry'.type entry'.value (w2n b) mem` by
    (rpt strip_tac >> irule memory_place_replace_robust >>
     goal_assum (drule_at (Pat `replace_memory_entry _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `mem_path_offset entry.type _ = SOME (_,dtv)`)) >>
     qexistsl [`s.vs_memory`,`s.vs_memory`,`tn.t_mem`,`tn.t_mem`] >> simp[]) >>
  map_every qx_gen_tac [`name`,`en`,`xp`,`cap`] >> strip_tac >>
  Cases_on `name = id`
  >- (gvs[] >> metis_tac[]) >>
  `lookup_scopes name ee.scopes = SOME en` by metis_tac[] >>
  metis_tac[]
QED
Finalise memory_place_zero_width_post
