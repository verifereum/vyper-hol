Theory bodySavedImmutableRead
Ancestors
  bodyPtrDefs bodyFullShadowBodyInv immutableRegionFrameProps loweringPosts
  loweringStateRelDefs vyperImmutableMetadataFrame vyperPlaceWriteSoundness
  words arithmetic finite_map alist

(* A target walk preserves the type of the immutable, not necessarily its
   value. Use the entry invariant for the layout and the reached state for
   the bytes and the source read. *)
Theorem immutable_held_ctor_read_from_entry:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env entry /\
  immutable_metadata_frame entry ee /\ cenv.ce_is_ctor /\
  state_rel H func cenv cx ee u /\ dead_lo_ok H D lo cenv cx /\
  ghost_inv_at D lo d cenv cx ee Gu tnu u /\
  immutable_holds cenv cx t tv w ee u /\
  (immutable_holds (cenv with ce_is_ctor := F) cx t tv w ee u \/
   (immutable_base_zero cenv u /\
    !v rt. read_result cx tv ee = (INL v,ee) /\
      evaluate_type (get_tenv cx) t = SOME rt ==>
      w2n w + type_memory_size rt <= lo /\
      (!mem. mem_agree_outside tnu.t_mem u.vs_memory mem ==>
        val_in_memory rt v (w2n w) mem))) ==>
  ?v. read_result cx tv ee = (INL v,ee) /\
      !rt. evaluate_type (get_tenv cx) t = SOME rt ==>
           w2n w + type_memory_size rt <= lo /\
           (!mem. mem_agree_outside tnu.t_mem u.vs_memory mem ==>
                  val_in_memory rt v (w2n w) mem)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `immutable_holds (cenv with ce_is_ctor := F) cx t tv w ee u`
  >| [ALL_TAC,
      fs[] >> qpat_x_assum `immutable_holds cenv _ _ _ _ _ _` mp_tac >>
      simp[immutable_holds_def] >> strip_tac >> qexists_tac `v` >> simp[]] >>
  qpat_x_assum `immutable_holds (cenv with ce_is_ctor := F) _ _ _ _ _ _`
    (qx_choosel_then [`src`,`name`,`off`,`itv`,`iv`,`k`,`tvt`,`v`]
      (map_every assume_tac o CONJUNCTS) o REWRITE_RULE[immutable_holds_def]) >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
  Cases_on `ALOOKUP ee.immutables cx.txn.target`
  >- fs[FLOOKUP_EMPTY] >>
  RULE_ASSUM_TAC (BETA_RULE o REWRITE_RULE[optionTheory.option_case_def]) >>
  `?oldimms oldv. ALOOKUP entry.immutables cx.txn.target = SOME oldimms /\
      FLOOKUP (get_source_immutables src oldimms) name = SOME (itv,oldv)` by
    (`IS_SOME (ALOOKUP entry.immutables cx.txn.target)` by
       (qpat_assum `immutable_metadata_frame _ _`
         (mp_tac o cj 1 o REWRITE_RULE[immutable_metadata_frame_def]) >>
        disch_then (qspec_then `cx.txn.target` mp_tac) >> simp[]) >>
     pop_assum (strip_assume_tac o REWRITE_RULE[optionTheory.IS_SOME_EXISTS]) >>
     drule immutable_metadata_frame_value_lookup >>
     disch_then (qspecl_then [`cx.txn.target`,`src`,`name`,`itv`,`iv`] mp_tac) >>
     simp[optionTheory.option_case_def] >>
     metis_tac[]) >>
  `dead_lo_ok_mods H D lo cenv cx /\ ghost_inv_at_mods D lo d cenv cx ee Gu tnu u` by
    (pure_rewrite_tac[dead_lo_ok_mods_def, GSYM dead_lo_ok_def,
                      ghost_inv_at_mods_def, GSYM ghost_inv_at_def] >> simp[]) >>
  drule_all_then strip_assume_tac immutable_region_value_layout_mods >>
  `immutables_rel cenv cx.txn.target src cenv.ce_is_ctor ee u` by
    (qpat_assum `state_rel _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE[state_rel_def]) >>
     metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  `immutable_value_admissible itv iv /\ val_in_memory itv iv off u.vs_memory` by
    (qpat_x_assum `immutables_rel _ _ src _ _ _`
       (mp_tac o REWRITE_RULE[immutables_rel_def, LET_THM]) >>
     simp[] >> disch_then (qspecl_then [`name`,`itv`,`iv`,`off`] mp_tac) >> simp[]) >>
  `!mem. mem_agree_outside tnu.t_mem u.vs_memory mem ==>
         val_in_memory itv iv off mem` by
    (gen_tac >> disch_tac >> irule immutable_region_mem_frame_mods >>
     metis_tac[]) >>
  qexists_tac `v` >> simp[] >>
  `k + type_memory_size tvt <= type_memory_size itv` by fs[sub_layout_def] >>
  `off + k < dimword(:256)` by decide_tac >>
  simp[w2n_n2w, arithmeticTheory.LESS_MOD] >>
  rpt strip_tac >>
  qpat_x_assum `sub_layout _ _ _ _ _` mp_tac >>
  simp[NoAsms, sub_layout_def] >> metis_tac[arithmeticTheory.ADD_COMM]
QED
