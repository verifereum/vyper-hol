(* First-point preparation for the full EC arithmetic execution. *)
Theory bodyFullBuiltinECArithOperands
Ancestors
  bodyMemEcArithOperands loweringPosts valueEncoding bodyPtrDefs
  stateRelProj allocaSiteResource bodyMemoryDefs[qualified,ignore_grammar]
  exprSimHypsDefs[qualified] localPathLengthSeparationMods
  exprSimOperands exprSimProps vyperValue compileEnv

(* The first point is kept either in its own allocation or in a local
   region. The local case only needs the linked layout tables to rule out
   overlap with a dynamic-array length word. *)
Theorem ec_first_point_staging_ready:
  post_value_type cenv e1 = expr_type e1 /\
  expr_post H ctx func cenv cx e1 es sa s1 s0 es1 v1 x t /\
  expr_post H ctx func cenv cx e2 es1 s1 s2 t es' v2 y u /\
  expr_type e1 = ArrayT (BaseT (UintT 256)) (Fixed 2) /\
  expr_sim_inv_mods mods cenv cx env es /\
  (!w. eval_operand x t = SOME w ==> eval_operand x u = SOME w) /\
  local_ptrs_reserved cenv s1 /\ MAP FDOM es1.scopes = MAP FDOM es'.scopes /\
  s1.cs_next_id <= s2.cs_next_id /\
  expr_store_bound cx (expr_type e1) v1 x t /\
  t.vs_alloca_next <= u.vs_alloca_next ==>
  ?w. eval_operand x t = SOME w /\ eval_operand x u = SOME w /\
      w2n w + 64 <= u.vs_alloca_next /\
      expr_val_rel cx (expr_type e1) v1 x u /\
      expr_val_at cenv cx (expr_type e1) sa s2 es' v1 x u
Proof
  rpt strip_tac >>
  `expr_val_rel cx (expr_type e1) v1 x t /\
   expr_val_at cenv cx (expr_type e1) sa s1 es1 v1 x t` by
    (qpat_assum `expr_post _ _ _ _ _ e1 _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
     gvs[]) >>
  `?w. eval_operand x t = SOME w` by fs[expr_val_rel_def] >>
  `eval_operand x u = SOME w` by metis_tac[] >>
  qexists `w` >> simp[] >>
  conj_tac
  >- (irule ec_point_read_capacity >> metis_tac[]) >>
  qpat_x_assum `expr_val_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[expr_val_at_def, local_val_at_def, evaluate_type_def, is_word_type_def,
       type_slot_size_def, wordsTheory.dimword_def, ec_point_footprint] >>
  strip_tac
  >- (`expr_val_in_alloca cenv cx (expr_type e1) sa s1 es1 v1 x t` by
        (simp[expr_val_in_alloca_def, evaluate_type_def, is_word_type_def,
              type_slot_size_def, wordsTheory.dimword_def, ec_point_footprint] >>
         qexistsl_tac [`aid`, `b`, `sz`] >> simp[] >> first_assum ACCEPT_TAC) >>
      drule_all_then strip_assume_tac expr_post_operand_kept_stable >>
      conj_tac >- metis_tac[] >>
      qpat_assum `expr_val_in_alloca _ _ _ _ _ _ _ _ u`
        (mp_tac o MATCH_MP (SPEC_ALL expr_val_in_alloca_at)) >>
      simp[expr_val_at_def, local_val_at_def, evaluate_type_def,
           is_word_type_def, type_slot_size_def, wordsTheory.dimword_def,
           ec_point_footprint]) >>
  conj_tac
  >- (drule_at (Pat `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`)
        expr_post_operand_local_kept >>
      simp[is_word_type_def, evaluate_type_def, type_slot_size_def,
           wordsTheory.dimword_def, ec_point_footprint] >>
      disch_then irule >>
      simp[is_word_type_def, evaluate_type_def, type_slot_size_def,
           wordsTheory.dimword_def, ec_point_footprint] >>
      conj_tac >- gvs[expr_post_def] >>
      qexistsl_tac [`b`, `n`, `sz`] >> simp[] >>
      rpt strip_tac >>
      `dynarray_free (ArrayTV (BaseTV (UintT 256)) (Fixed 2))` by
        simp[dynarray_free_fixed, dynarray_free_base] >>
      drule_all local_path_at_dynarray_apart_mods >>
      simp[type_memory_size_def]) >>
  `local_region cenv es'.scopes u n b sz` by
    (irule local_region_frame_fwd >>
     qexistsl_tac [`t`, `s1`, `es1.scopes`] >> simp[] >> gvs[expr_post_def]) >>
  simp[expr_val_at_def, local_val_at_def, evaluate_type_def, is_word_type_def,
       type_slot_size_def, wordsTheory.dimword_def, ec_point_footprint] >>
  disj2_tac >> qexistsl_tac [`n`, `b`, `sz`] >> simp[]
QED

(* The staging writes introduce no taint into live input regions. *)
Theorem ec_staging_ghost_kept_at:
  stmt_state_rel H ctx func cenv cx es s /\
  (!x. not_fresh_at sa x ==>
    FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
  (!i. i < s.vs_alloca_next /\ i IN tn'.t_mem ==> i IN tn.t_mem) ==>
  ghost_kept_at lo cenv es sa G tn s G' tn'
Proof
  strip_tac >>
  qpat_assum `stmt_state_rel _ _ _ _ _ _ s`
    (assume_tac o CONJUNCT2 o MATCH_MP stmt_state_rel_local_ptrs_alloca) >>
  rewrite_tac[ghost_kept_at_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (rpt strip_tac >> drule_all alloca_site_registered_below >> strip_tac >>
      qpat_assum `!i. i < s.vs_alloca_next /\ _ ==> _` irule >>
      simp[] >> decide_tac) >>
  rpt strip_tac >> drule_all bodyMemoryDefsTheory.body_local_region_frontier >>
  strip_tac >>
  qpat_assum `!i. i < s.vs_alloca_next /\ _ ==> _` irule >>
  simp[] >> decide_tac
QED
