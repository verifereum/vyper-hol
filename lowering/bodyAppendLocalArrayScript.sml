(* Recover the live local array and its clean length word after RHS evaluation. *)
Theory bodyAppendLocalArray
Ancestors vyperState[qualified,ignore_grammar]
  exprSimHypsDefs exprBodyPreProps vyperTypeEnv vyperTypeValues
  reasonCopySourcePtr
  vyperTypeSystem vyperTypeInvariants vyperTyping vyperValue vyperAST
  exprLoweringProps stateRelProj loweringStateRelDefs bodyMemoryDefs bodyPtrDefs
  representationCleanPtr ptrDiscipline valueEncoding valueEncodingDefs
  entryDecodeStaticProps supportedTypes venomState finite_map list words arithmetic

Theorem append_local_array_live:
  expr_sim_inv_mods mods ce cx env es /\
  FLOOKUP env.var_types id = SOME (ArrayT elem (Dynamic cap)) /\
  is_word_type elem /\ stmt_state_rel H ctx func ce cx es s /\
  ghost_inv_at D lo d ce cx es G tn s ==>
  ?entry p sz bp tv vs.
    lookup_scopes id es.scopes = SOME entry /\
    entry.type = ArrayTV tv (Dynamic cap) /\
    entry.value = ArrayV (DynArrayV vs) /\
    evaluate_type (get_tenv cx) elem = SOME tv /\
    FLOOKUP ce.ce_vars id = SOME (PtrVar (Var p) sz) /\
    lookup_var p s = SOME bp /\ type_memory_size tv = 32 /\
    well_formed_type_value (ArrayTV tv (Dynamic cap)) /\
    32*(1+cap) <= sz /\
    value_has_type (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs))
      (w2n bp) s.vs_memory /\
    ptr_covers G tn p s (32*(1+cap)) /\
    (!i. w2n bp <= i /\ i < w2n bp+32 ==> i NOTIN tn.t_mem) /\
    w2n bp+32*(1+cap) <= s.vs_alloca_next /\ cap < dimword (:256)
Proof
  strip_tac >>
  `well_typed_expr env (Name (ArrayT elem (Dynamic cap)) id)` by
    simp[Once well_typed_expr_def] >>
  `env_consistent env cx es /\ state_well_typed es` by fs[expr_sim_inv_mods_def] >>
  drule_all_then strip_assume_tac well_typed_Name_lookup >>
  `env.type_defs = get_tenv cx` by fs[env_consistent_def, env_context_consistent_def] >>
  `?p sz. FLOOKUP ce.ce_vars id = SOME (PtrVar (Var p) sz)` by
    fs[expr_sim_inv_mods_def] >>
  `well_formed_type_value entry.type` by
    metis_tac[evaluate_type_well_formed_type_value] >>
  `?tv. evaluate_type (get_tenv cx) elem = SOME tv /\
        entry.type = ArrayTV tv (Dynamic cap)` by
    gvs[evaluate_type_def, AllCaseEqs()] >>
  rename1 `evaluate_type (get_tenv cx) elem = SOME eltv` >>
  `value_has_type (ArrayTV eltv (Dynamic cap)) entry.value` by metis_tac[] >>
  `?vs. entry.value = ArrayV (DynArrayV vs)` by
    (Cases_on `entry.value` >> gvs[value_has_type_def] >>
     rename1 `entry.value = ArrayV arr` >> Cases_on `arr` >> gvs[value_has_type_def]) >>
  `type_memory_size eltv = 32` by metis_tac[word_type_memory_size] >>
  drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  `?bp. lookup_var p s = SOME bp /\ type_memory_size entry.type <= sz` by
    (qpat_x_assum `local_ptrs_rel _ _ _ _` mp_tac >>
     simp[local_ptrs_rel_def] >> strip_tac >> first_x_assum drule_all >> strip_tac >>
     qexists `w` >> simp[] >> metis_tac[]) >>
  `local_region ce es.scopes s id (w2n bp) sz` by simp[local_region_def] >>
  drule_all_then assume_tac body_local_region_frontier >>
  `ptr_covers G tn p s sz /\
   !mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
     val_in_memory entry.type entry.value (w2n bp) mem` by
    (qpat_x_assum `ghost_inv_at _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[ghost_inv_at_def] >> strip_tac >> metis_tac[]) >>
  `!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    mem_word_at (w2n bp) mem = n2w (LENGTH vs)` by
    (rpt strip_tac >> first_x_assum drule >> simp[val_in_memory_def]) >>
  drule_then strip_assume_tac robust_mem_word_at_clean >>
  `val_in_memory entry.type entry.value (w2n bp) s.vs_memory` by
    (first_x_assum irule >> simp[mem_agree_outside_def]) >>
  `s.vs_alloca_next < dimword (:256)` by
    metis_tac[stmt_state_rel_alloca_room, alloca_room_next_lt] >>
  `32*(1+cap) <= sz` by
    (qpat_assum `type_memory_size entry.type <= sz` mp_tac >>
     qpat_assum `entry.type = ArrayTV _ _` (PURE_REWRITE_TAC o single) >>
     simp[type_memory_size_def] >> decide_tac) >>
  `ptr_covers G tn p s (32*(1+cap))` by
    metis_tac[ptr_covers_mono] >>
  qexistsl_tac [`entry`, `p`, `sz`, `bp`, `eltv`, `vs`] >>
  gvs[] >> decide_tac
QED
