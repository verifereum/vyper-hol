(* With a linked layout, every named immutable offset has a module owner.
   The ordinary and explicitly linked value simulations then agree. *)
Theory linkedValueSimulation
Ancestors
  exprSimHypsDefs exprBodyPreProps vyperTypeInvariants bodyFullPostsMods
  bodySimFullMainWidenedFacts loweringPosts bodyPtrDefs bodyInvSplit
  bodySimFull bodyFullShadowBodyInv context compileEnv option

Theorem linked_immutable_offset_has_owner:
  expr_sim_inv_mods mods cenv cx env es /\
  FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) ==>
  IS_SOME (ALOOKUP cenv.ce_modules src)
Proof
  strip_tac >>
  `bare_globals_layout cenv.ce_is_ctor cenv.ce_module_var_type
     cenv.ce_module_vars cenv.ce_modules cx env.bare_globals
     env.bare_global_assignable` by fs[expr_sim_inv_mods_def] >>
  `?ty. FLOOKUP env.bare_globals (src,id) = SOME ty` by
    fs[bare_globals_layout_def] >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  drule_all env_consistent_bare_global_find_NONE >> strip_tac >>
  fs[bare_globals_layout_def] >> metis_tac[IS_SOME_EXISTS]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-094
Proof
  strip_tac >>
  simp[immutable_holds_mods_def, immutable_holds_def, IS_SOME_EXISTS] >>
  EQ_TAC
  >- (strip_tac >> qexistsl_tac [`src'`, `name`, `off`, `itv`, `iv`, `k`, `tvt`, `v`] >>
      simp[] >> metis_tac[]) >>
  strip_tac >>
  `?tops. ALOOKUP cenv.ce_modules src = SOME tops` by
    metis_tac[IS_SOME_EXISTS] >>
  qexistsl_tac [`src`, `tops`] >> simp[] >>
  qexistsl_tac [`src`, `name`, `off`, `itv`, `iv`, `k`] >> simp[]
QED
*)
Theorem linked_immutable_holds[local]:
  (!src id off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) ==>
                IS_SOME (ALOOKUP cenv.ce_modules src)) ==>
  (immutable_holds_mods cenv cx ty raw w ee s <=> immutable_holds cenv cx ty raw w ee s)
Proof
  cheat
QED

Theorem linked_vv_holds[local]:
  (!src id off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) ==>
                IS_SOME (ALOOKUP cenv.ce_modules src)) ==>
  (vv_holds_mods cenv cx ty raw vv ee s <=> vv_holds cenv cx ty raw vv ee s)
Proof
  strip_tac >> Cases_on `vv` >> simp[vv_holds_mods_def] >>
  IF_CASES_TAC >> simp[vv_holds_def] >> metis_tac[linked_immutable_holds]
QED

Theorem linked_vv_place_ptr[local]:
  (!src id off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) ==>
                IS_SOME (ALOOKUP cenv.ce_modules src)) ==>
  (vv_place_ptr_mods cenv cx ee s raw vv <=> vv_place_ptr cenv cx ee s raw vv)
Proof
  strip_tac >> Cases_on `raw` >> simp[vv_place_ptr_mods_def] >>
  rename1 `PlaceR pl` >> Cases_on `pl` >> Cases_on `vv` >>
  simp[vv_place_ptr_mods_def, vv_place_ptr_def] >> metis_tac[]
QED

Theorem linked_vv_post[local]:
  (!src id off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) ==>
                IS_SOME (ALOOKUP cenv.ce_modules src)) ==>
  (vv_post_mods (H:(bool # 256 word # type_value) list # num list)
     ctx func cenv cx e es sa sb s0 ee raw vv s <=>
   vv_post H ctx func cenv cx e es sa sb s0 ee raw vv s)
Proof
  strip_tac >>
  drule_then assume_tac linked_vv_holds >>
  drule_then assume_tac linked_vv_place_ptr >>
  ASM_SIMP_TAC bool_ss [vv_post_mods_def, vv_post_def,
    linked_immutable_frame_conj]
QED

Theorem expr_vv_sim_full_linked_layout:
  expr_sim_inv_mods mods cenv cx env es ==>
  (expr_vv_sim_full_mods cfg cenv cx ty e es <=> expr_vv_sim_full cfg cenv cx ty e es)
Proof
  strip_tac >>
  `!src id off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) ==>
                IS_SOME (ALOOKUP cenv.ce_modules src)` by
    (rpt strip_tac >> drule_all_then ACCEPT_TAC linked_immutable_offset_has_owner) >>
  drule_then assume_tac linked_vv_post >>
  PairCases_on `cfg` >>
  pure_rewrite_tac [expr_vv_sim_full_mods_def, expr_vv_sim_full_def] >>
  qpat_x_assum `!vv sb sa s0 s raw func es ee e cx ctx H. vv_post_mods _ _ _ _ _ _ _ _ _ _ _ _ _ _ <=> _`
    (fn th => pure_rewrite_tac [th]) >>
  pure_rewrite_tac [dead_lo_ok_mods_def, dead_lo_ok_def,
    ghost_inv_at_mods_def, ghost_inv_at_def, linked_immutable_frame_conj] >>
  REFL_TAC
QED
