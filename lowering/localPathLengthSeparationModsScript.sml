(* Local paths in typed memory avoid exempt dynamic-array length words. *)
Theory localPathLengthSeparationMods
Ancestors
  bodyRawLocalBytesLayoutMods exprSimProps loweringPosts exprSimHypsDefs
  vyperValue valueEncoding

Theorem local_path_at_dynarray_apart_mods:
  expr_sim_inv_mods mods cenv cx env es /\ local_path_at cenv cx n k tv /\
  dynarray_free tv /\ dynarray_len_at cenv n j ==>
  k + type_memory_size tv <= j \/ j + 32 <= k
Proof
  rw[local_path_at_def, dynarray_len_at_def] >> gvs[] >>
  drule_all type_path_offset_mem_mods >> strip_tac >>
  qpat_x_assum `evaluate_type _ (ArrayT _ _) = _` mp_tac >>
  simp[evaluate_type_def, AllCaseEqs()] >> strip_tac >>
  gvs[] >> drule_all mem_path_offset_dynarray_apart >> simp[]
QED

Theorem local_val_at_dynarray_apart_mods:
  expr_sim_inv_mods mods cenv cx env es /\ local_val_at cenv cx n k tv v /\
  val_wf tv v /\ dynarray_free tv /\ dynarray_len_at cenv n j ==>
  k + val_footprint tv v <= j \/ j + 32 <= k
Proof
  rw[local_val_at_def]
  >- (`dynarray_free src` by metis_tac[evaluated_memory_layout_dynarray_free] >>
      `type_memory_size src = type_memory_size tv` by metis_tac[evaluated_memory_layout_size] >>
      drule_all local_path_at_dynarray_apart_mods >> drule val_footprint_le >> decide_tac) >>
  `dynarray_free (BaseTV bt0)` by simp[dynarray_free_base] >>
  drule_all local_path_at_dynarray_apart_mods >> decide_tac
QED
