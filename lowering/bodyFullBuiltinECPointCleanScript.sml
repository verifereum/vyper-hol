Theory bodyFullBuiltinECPointClean
Ancestors
  bodyRawLocalBytesLayoutMods localPathLengthSeparationMods[qualified] exprSimProps representationCleanPtr vyperValue
  vyperABI contractABI loweringPosts exprLowering bodyPtrDefs valueEncoding
  bodyPtrPrecompileBuiltinsGhost vyperAST venomExecSemantics exprSimHypsDefs compileEnv

Theorem local_path_at_dynarray_apart_mods:
  expr_sim_inv_mods mods cenv cx env es /\ local_path_at cenv cx n k tv /\
  dynarray_free tv /\ dynarray_len_at cenv n k' ==>
  k + type_memory_size tv <= k' \/ k' + 32 <= k
Proof
  rw[local_path_at_def, dynarray_len_at_def] >> gvs[] >>
  drule_all type_path_offset_mem_mods >> strip_tac >>
  qpat_x_assum `evaluate_type _ (ArrayT _ _) = _` mp_tac >>
  simp[evaluate_type_def, AllCaseEqs()] >> strip_tac >>
  gvs[] >> drule_all mem_path_offset_dynarray_apart >> simp[]
QED

Theorem ec_point_interval_clean_kept_mods:
  expr_val_at cenv cx (ArrayT (BaseT (UintT 256)) (Fixed 2)) sa s1 es1 v x t /\
  expr_sim_inv_mods mods cenv cx env es /\ eval_operand x t = SOME w /\
  ghost_kept cenv es1 s1 G0 tn0 t G tn /\
  (!i. w2n w <= i /\ i < w2n w + 64 ==> i NOTIN tn0.t_mem) ==>
  !i. w2n w <= i /\ i < w2n w + 64 ==> i NOTIN tn.t_mem
Proof
  strip_tac >>
  `val_footprint (ArrayTV (BaseTV (UintT 256)) (Fixed 2)) v = 64` by
    (Cases_on `v` >> simp[val_footprint_def, type_memory_size_def]) >>
  qpat_x_assum `expr_val_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[expr_val_at_def, evaluate_type_def,
       is_word_type_def, type_slot_size_def, wordsTheory.dimword_def] >>
  strip_tac
  >- metis_tac[ghost_kept_alloca_clean] >>
  `!k. dynarray_len_at cenv n k ==>
       w2n w + 64 <= b + k \/ b + k + 32 <= w2n w` by
    (rpt strip_tac >>
     `dynarray_free (ArrayTV (BaseTV (UintT 256)) (Fixed 2))` by
       simp[dynarray_free_fixed, dynarray_free_base] >>
     drule_all localPathLengthSeparationModsTheory.local_val_at_dynarray_apart_mods >>
     decide_tac) >>
  drule ghost_kept_local_clean >>
  disch_then drule >> disch_then drule >> disch_then drule >>
  disch_then drule >> disch_then drule >> disch_then ACCEPT_TAC
QED

Theorem ec_point_clean_kept_mods:
  expr_val_at cenv cx (ArrayT (BaseT (UintT 256)) (Fixed 2)) sa s1 es1 v x t /\
  expr_sim_inv_mods mods cenv cx env es /\ eval_operand x t = SOME w /\
  ptr_val_ok cx (ArrayT (BaseT (UintT 256)) (Fixed 2)) v x G0 tn0 t /\
  value_has_type (ArrayTV (BaseTV (UintT 256)) (Fixed 2)) v /\
  ghost_kept cenv es1 s1 G0 tn0 t G tn ==>
  !i. w2n w <= i /\ i < w2n w + 64 ==> i NOTIN tn.t_mem
Proof
  strip_tac >>
  `!i. w2n w <= i /\ i < w2n w + 64 ==> i NOTIN tn0.t_mem` by
    (drule ptr_val_ok_static_clean >>
     simp[is_word_type_def, evaluate_type_def, vyper_to_abi_type_def,
          vyper_base_to_abi_type_def, is_dynamic_def,
          type_memory_size_def, type_slot_size_def, wordsTheory.dimword_def] >>
     disch_then drule >> simp[]) >>
  metis_tac[ec_point_interval_clean_kept_mods]
QED
