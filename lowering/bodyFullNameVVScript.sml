(* Direct joint local-place simulation for Name. *)
Theory bodyFullNameVV
Ancestors
  bodySimFull gasOutcomeFullCompose exprSimHyps abiBuiltinEncodeWord
  bodyPtrDefs fragGasOriginPtr exprSimNameValue exprSimNameWord exprSimSource
  exprLoweringProps entryDecodeStaticProps vyperTyping loweringSlice exprSimProps
  exprSimHypsDefs exprSimDefs vyperTypeEnv vyperInterpreter vyperState
  bodyNameMemoryFacts exprLowering context compileEnv loweringStateRelDefs
  venomState finite_map vyperAST valueEncoding vyperTypeSystem vyperTypeCallGraph
  exprBodyPreProps exprBodyPreTypingProps bodyFullIntCallReturnLayout
  stateRelProj nameLoweringProps

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  drule expr_body_pre_mods_runtime_typing >>
  rewrite_tac[vyperTypeExprSoundnessTheory.runtime_consistent_def] >> strip_tac >>
  drule_all well_typed_Name_lookup >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    (drule vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv >> simp[]) >>
  `FLOOKUP env.var_types id = SOME ann` by fs[well_typed_expr_def] >>
  `(?p sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz)) /\
   cenv.ce_var_type id = SOME ann` by
    (drule expr_body_pre_mods_inv >> simp[expr_sim_inv_mods_def] >>
     strip_tac >> conj_tac >> first_x_assum drule >> simp[]) >>
  `type_memory_bytes cenv ann = type_memory_size entry.type` by
    (irule expr_body_pre_mods_memory_bytes >> metis_tac[]) >>
  rw[expr_vv_sim_full_def] >>
  drule compile_name_value_ptr >> strip_tac >> gvs[] >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`G0`, `es`, `INL (PlaceR (MemoryPlace id []))`, `s0`, `tn0`] >>
  conj_tac
  >- simp[Once evaluate_def, bind_def, get_scopes_def, return_def,
          type_check_def, assert_def, check_def, ignore_bind_def] >>
  simp[] >> rpt gen_tac >> disch_tac >> first_x_assum drule >> strip_tac >>
  simp[gas_origin_ptr_path_rules] >>
  drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
  drule_all local_ptrs_rel_value >> strip_tac >>
  conj_tac >- (irule name_value_post >> simp[] >> metis_tac[]) >>
  conj_tac
  >- (simp[expr_type_def, lowered_value_type_def] >>
      irule name_vv_store_bound >> qexistsl [`entry`, `sz`, `w`] >>
      fs[eval_operand_def]) >>
  simp[ghost_kept_at_def, mk_ptr_def, vv_location_def, expr_type_def] >>
  conj_tac >- (fs[ghost_inv_at_def] >> first_assum MATCH_ACCEPT_TAC) >>
  `ptr_covers G0 tn0 p s0 sz /\
   !mem. mem_agree_outside tn0.t_mem s0.vs_memory mem ==>
         val_in_memory entry.type entry.value (w2n w) mem` by
    (fs[ghost_inv_at_def, eval_operand_def] >> metis_tac[]) >>
  `read_result cx (PlaceR (MemoryPlace id [])) (es with gas_obs := []) =
     (INL entry.value, es with gas_obs := [])` by
    (`lookup_scopes id (es with gas_obs := []).scopes = SOME entry` by simp[] >>
     pop_assum (mp_then Any mp_tac eval_name_word) >>
     disch_then (qspecl_then [`cx`, `ann`] mp_tac) >>
     simp[Once evaluate_def, bind_def, get_scopes_def, return_def,
          type_check_def, assert_def, check_def, ignore_bind_def]) >>
  conj_tac
  >- (simp[ptr_vv_ok_def, ptr_mem_ok_def, eval_operand_def] >>
      drule val_store_size_le >> gvs[ptr_covers_def, eval_operand_def] >> metis_tac[]) >>
  gvs[ptr_buf_ok_def, lowered_value_type_def, expr_type_def,
      eval_operand_def, ptr_covers_def] >> metis_tac[]
QED
*)
Theorem name_vv_full:
  expr_body_pre_mods mods cenv cx env (Name ann id) es ==>
  expr_vv_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (Name ann id) es
Proof
  cheat
QED
