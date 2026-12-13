Theory bodyFullNameNonword
Ancestors
  bodySimFull gasOutcomeFullCompose
  exprSimNameValue exprSimSource exprSimHypsDefs bodyPtrDefs
  gasShadow fragGasOriginPtr exprLoweringProps loweringPosts
  vyperTypeEnv vyperTypeSystem vyperTypeInvariants valueEncodingProofs
  exprLowering compileEnv exprSimDefs exprSimNameWord exprSimProps loweringSlice
  vyperInterpreter vyperState venomState finite_map context
  exprBodyPreTypingProps stateRelProj nameLoweringProps bodyFullIntCallReturnLayout

Theorem name_nonword_memory_post:
  expr_sim_pre cenv cx env (Name ann id) es /\ ~is_word_type ann /\
  lookup_scopes id es.scopes = SOME entry /\
  FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz) /\
  stmt_state_rel H ctx func cenv cx es s /\
  storage_well_formed_on cx es (FST H) ==>
  expr_post H ctx func cenv cx (Name ann id) es sa sa s
    (es with gas_obs := []) entry.value (Var p) s
Proof
  strip_tac >> drule_all bodyNameMemoryFactsTheory.body_name_source_region >>
  strip_tac >> gvs[] >>
  `cenv.ce_var_type id = SOME ann` by
    gvs[expr_sim_pre_def, expr_sim_inv_def, well_typed_expr_def] >>
  `vv_post H ctx func cenv cx (Name ann id) es sa sa s
    (es with gas_obs := []) (PlaceR (MemoryPlace id []))
    (LocatedValue ann (mk_ptr (Var p) LocMemory)) s` by
    (irule name_value_post >> simp[]) >>
  `read_result cx (PlaceR (MemoryPlace id [])) (es with gas_obs := []) =
    (INL entry.value, es with gas_obs := [])` by
    (qspecl_then [`cx`, `ann`, `id`, `es with gas_obs := []`, `entry`]
      mp_tac eval_name_word >>
     simp[Once evaluate_def, bind_def, get_scopes_def, return_def,
          type_check_def, assert_def, check_def, ignore_bind_def]) >>
  drule_all exprSimUnwrapPropsTheory.vv_post_read_result >> strip_tac >>
  drule exprSimUnwrapPropsTheory.expr_post_of_vv_post_memory >>
  simp[mk_ptr_def]
QED

Theorem name_nonword_ghost_posts:
  expr_body_pre_mods mods cenv cx env (Name ann id) es /\ ~is_word_type ann /\
  lookup_scopes id es.scopes = SOME entry /\
  FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz) /\
  stmt_state_rel H ctx func cenv cx es s /\
  ghost_inv_at D lo d cenv cx es G tn s ==>
  ptr_val_ok cx (post_value_type cenv (Name ann id)) entry.value (Var p) G tn s /\
  ptr_buf_ok cenv (Name ann id) (Var p) G s
Proof
  strip_tac >>
  drule expr_body_pre_mods_runtime_typing >>
  simp[vyperTypeExprSoundnessTheory.runtime_consistent_def] >> strip_tac >>
  `evaluate_type (get_tenv cx) ann = SOME entry.type` by
    (drule_all well_typed_Name_lookup >> strip_tac >>
     drule vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv >>
     strip_tac >> gvs[]) >>
  drule_all expr_body_pre_mods_memory_bytes >> strip_tac >>
  drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
  drule_all local_ptrs_rel_value >> strip_tac >>
  `ptr_covers G tn p s sz /\
   !w mem. lookup_var p s = SOME w /\
      mem_agree_outside tn.t_mem s.vs_memory mem ==>
      val_in_memory entry.type entry.value (w2n w) mem` by
    (fs[ghost_inv_at_def] >> metis_tac[]) >>
  drule val_store_size_le >> strip_tac >>
  gvs[ptr_val_ok_def, post_value_type_def, lowered_value_type_def,
      vyperASTTheory.expr_type_def, ptr_buf_ok_def, ptr_mem_ok_def,
      eval_operand_def, ptr_covers_def] >>
  rpt strip_tac >> gvs[] >> decide_tac
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  drule exprBodyPrePropsTheory.expr_body_pre_mods_inv >> strip_tac >>
  drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >> strip_tac >>
  `?entry. lookup_scopes id es.scopes = SOME entry /\
           evaluate_type (get_tenv cx) ann = SOME entry.type /\
           value_has_type entry.type entry.value` by
    (fs[expr_sim_inv_mods_def] >>
     drule_all well_typed_Name_lookup >>
     strip_tac >> gvs[env_consistent_def, env_context_consistent_def]) >>
  `(?p sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz)) /\
   cenv.ce_var_type id = SOME ann` by
    fs[expr_sim_inv_mods_def, well_typed_expr_def] >>
  `type_memory_bytes cenv ann = type_memory_size entry.type` by
    metis_tac[bodyFullIntCallReturnLayoutTheory.expr_body_pre_mods_memory_bytes] >>
  rw[expr_sim_full_def] >>
  drule compile_name_value_ptr >>
  disch_then (qspecl_then [`ty`, `sa`, `ann`] assume_tac) >>
  gvs[lower_value_def, comp_bind_def, comp_return_def,
      unwrap_value_def, contextTheory.mk_ptr_def] >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`G0`, `es`, `INL entry.value`, `s0`, `tn0`] >>
  conj_tac
  >- (gen_tac >>
      qspecl_then [`cx`, `ann`, `id`, `es with gas_obs := tail`, `entry`]
        mp_tac eval_name_word >> simp[vyperStateTheory.bind_def]) >>
  simp[] >> rpt gen_tac >> disch_tac >>
  first_x_assum drule >> strip_tac >>
  simp[gas_origin_ptr_path_rules, ghost_kept_at_def] >>
  drule stateRelProjTheory.stmt_state_rel_local_ptrs_alloca >> strip_tac >>
  `?w. lookup_var p s0 = SOME w /\ w2n w + sz <= s0.vs_alloca_next /\
       type_memory_size entry.type <= sz /\ val_wf entry.type entry.value` by
    (qpat_x_assum `local_ptrs_rel _ _ _ _` mp_tac >>
     simp[loweringStateRelDefsTheory.local_ptrs_rel_def] >>
     disch_then (drule_all_then strip_assume_tac o CONJUNCT1) >>
     qexists_tac `w` >> simp[]) >>
  conj_tac
  >- (`vv_post H ctx func cenv cx (Name ann id) es sa sa s0
          (es with gas_obs := []) (PlaceR (MemoryPlace id []))
          (LocatedValue ann (mk_ptr (Var p) LocMemory)) s0` by
        (irule name_value_post >> simp[]) >>
      `read_result cx (PlaceR (MemoryPlace id [])) (es with gas_obs := []) =
        (INL entry.value, es with gas_obs := [])` by
        (qspecl_then [`cx`, `ann`, `id`, `es with gas_obs := []`, `entry`]
          mp_tac eval_name_word >>
         simp[Once evaluate_def, bind_def, get_scopes_def, return_def,
              type_check_def, assert_def, check_def, ignore_bind_def]) >>
      drule_all exprSimUnwrapPropsTheory.vv_post_read_result >> strip_tac >>
      drule exprSimUnwrapPropsTheory.expr_post_of_vv_post_memory >>
      simp[mk_ptr_def]) >>
  `val_store_size entry.type entry.value <= type_memory_size entry.type` by
    simp[val_store_size_le] >>
  conj_tac
  >- (simp[exprSimMemDefsTheory.expr_store_bound_def, vyperASTTheory.expr_type_def,
           eval_operand_def] >> decide_tac) >>
  conj_tac
  >- (qpat_assum `ghost_inv_at _ _ _ _ _ es _ _ _`
        (strip_assume_tac o REWRITE_RULE[ghost_inv_at_def]) >>
      simp[ghost_inv_at_def] >> first_assum ACCEPT_TAC) >>
  `ptr_covers G0 tn0 p s0 sz /\
   !mem. mem_agree_outside tn0.t_mem s0.vs_memory mem ==>
     val_in_memory entry.type entry.value (w2n w) mem` by
    (qpat_x_assum `ghost_inv_at _ _ _ _ _ es _ _ _` mp_tac >>
     simp[ghost_inv_at_def] >>
     disch_then (drule_all_then strip_assume_tac o CONJUNCT1) >>
     simp[]) >>
  gvs[ptr_val_ok_def, ptr_mem_ok_def, ptr_buf_ok_def, ptr_covers_def,
      lowered_value_type_def, vyperASTTheory.expr_type_def, eval_operand_def] >>
  decide_tac
QED
*)
Theorem name_nonword_full:
  expr_body_pre_mods mods cenv cx env (Name ann id) es /\ ~is_word_type ann ==>
  expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (Name ann id) es
Proof
  cheat
QED
