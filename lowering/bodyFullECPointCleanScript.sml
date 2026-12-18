(* A fixed EC operand does not overlap the mutable length words of a local. *)
Theory bodyFullECPointClean
Ancestors
  localPathLengthSeparationMods bodyMemEcArithOperands exprSimProps
  exprSimHypsDefs[qualified] loweringPosts bodyPtrPrecompileBuiltinsGhost
  valueEncoding vyperAST compileEnv venomState exprSimDefs

Theorem ec_point_interval_clean_kept_mods:
  post_value_type cenv e1 = expr_type e1 /\
  expr_post H ctx func cenv cx e1 es sa s1 s0 es1 v1 x t /\
  expr_type e1 = ArrayT (BaseT (UintT 256)) (Fixed 2) /\
  expr_sim_inv_mods mods cenv cx env es /\ eval_operand x t = SOME w /\
  ghost_kept cenv es1 s1 G0 tn0 t G tn /\
  (!i. w2n w <= i /\ i < w2n w + 64 ==> i NOTIN tn0.t_mem) ==>
  (!i. w2n w <= i /\ i < w2n w + 64 ==> i NOTIN tn.t_mem)
Proof
  strip_tac >>
  `expr_val_at cenv cx (expr_type e1) sa s1 es1 v1 x t` by
    gvs[expr_post_def] >>
  qpat_x_assum `post_value_type _ _ = _` kall_tac >>
  qpat_x_assum `expr_val_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[expr_val_at_def, vyperValueTheory.evaluate_type_def,
       is_word_type_def, vyperValueTheory.type_slot_size_def,
       wordsTheory.dimword_def, ec_point_footprint] >>
  strip_tac
  >- metis_tac[ghost_kept_alloca_clean] >>
  `!k. dynarray_len_at cenv n k ==>
       w2n w + 64 <= b + k \/ b + k + 32 <= w2n w` by
    (rpt strip_tac >>
     `dynarray_free (ArrayTV (BaseTV (UintT 256)) (Fixed 2))` by
       simp[dynarray_free_fixed, dynarray_free_base] >>
     drule_all local_val_at_dynarray_apart_mods >>
     simp[ec_point_footprint] >> decide_tac) >>
  drule ghost_kept_local_clean >>
  disch_then drule >> disch_then drule >> disch_then drule >>
  disch_then drule >> disch_then drule >> disch_then ACCEPT_TAC
QED
