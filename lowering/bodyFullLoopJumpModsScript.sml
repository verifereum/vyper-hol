(* A loop jump has a zero-mark execution and does not touch either
 * the linked immutable frame or the ghost resources. *)
Theory bodyFullLoopJumpMods
Ancestors
  bodyFullPostsMods bodyFullShadowBodyInv bodyForRangeScalarFrameMods
  bodyFullShared gasOutcomeFullCompose fragGasEmitCtrl
  bodyMemoryDefs stmtSimProps stmtSimDefs loweringPosts
  emitHelper emitHelperProps exprLoweringProps stmtLowering
  compileEnv allocaHistory vyperStorageFootprint gasContext
  vyperInterpreter vyperState venomState ptrDiscipline

Theorem compile_loop_jump_frag_full_action_mods:
  !DF lo d ctx shadow_ctx PG func shadow_func cx lctx RetQ cenv ty st es shadow_action.
    (st = Break \/ st = Continue) ==>
    stmt_frag_full_mods F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (bodyPtrDefs$stmts_accesses cenv.ce_modules [st]) (stmt_env cenv lctx ty st) shadow_action
      (eval_stmt cx st) es
Proof
  rpt gen_tac >> disch_tac >>
  pure_rewrite_tac[stmt_frag_full_mods_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `lctx`
  >- (qpat_x_assum `st = Break \/ st = Continue`
        (DISJ_CASES_THEN SUBST_ALL_TAC) >>
      gvs[gas_admissible_def, Once evaluate_def, raise_def, stmt_res_ok_def]) >>
  rename1 `stmt_env cenv (InLoop exit incr) ty st sa = _` >>
  qabbrev_tac `lbl = if st = Break then exit else incr` >>
  qabbrev_tac `exc = if st = Break then BreakException else ContinueException` >>
  `eval_stmt cx st = raise exc` by
    (qpat_x_assum `st = Break \/ st = Continue` (DISJ_CASES_THEN SUBST_ALL_TAC) >>
     simp[Abbr `exc`, FUN_EQ_THM, Once evaluate_def]) >>
  `cenv' = cenv /\ emit_inst JMP [Label lbl] [] sa = ((), sb)` by
    (qpat_x_assum `stmt_env _ _ _ _ sa = _` mp_tac >>
     qpat_x_assum `st = Break \/ st = Continue` (DISJ_CASES_THEN SUBST_ALL_TAC) >>
     simp[Abbr `lbl`, stmt_env_def, declare_stmt_local_def, comp_ignore_bind_def,
          comp_bind_def, compile_stmt_def, comp_return_def] >>
     pairarg_tac >> simp[]) >>
  irule gas_outcome_full_mods_pure >> simp[] >>
  qexistsl_tac [`G0`, `es`, `INR exc`, `jump_to lbl s0`, `tn0`] >>
  simp[raise_def] >> qx_gen_tac `H` >> strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> _` (qspec_then `H` mp_tac) >>
  simp[] >> strip_tac >>
  conj_tac
  >- (irule emit_jmp_origin_ptr >> simp[] >>
      conj_tac >- fs[ghost_inv_at_mods_def] >>
      qexistsl_tac [`sa`, `sb`] >> simp[]) >>
  `stmt_lands (InLoop exit incr) sb (INR exc) (jump_to lbl s0)` by
    (qpat_x_assum `st = Break \/ st = Continue` (DISJ_CASES_THEN SUBST_ALL_TAC) >>
     simp[Abbr `exc`, Abbr `lbl`, stmt_lands_def, jump_to_def]) >>
  `stmt_state_rel H ctx func cenv cx (es with gas_obs := []) (jump_to lbl s0)` by
    (simp[stmt_state_rel_jump_to] >> drule msg_gas_state_frame >>
     disch_then (qspecl_then [`s0.vs_gas_readings`, `s0.vs_inst_idx`, `[]`] mp_tac) >>
     simp[NoAsms]) >>
  `storage_well_formed_on cx (es with gas_obs := []) (FST H)` by
    (`(es with gas_obs := []).accounts = es.accounts /\
      (es with gas_obs := []).tStorage = es.tStorage` by simp[] >>
     metis_tac[storage_well_formed_on_backends]) >>
  qexists_tac `cenv` >>
  simp[cenv_top_ext_refl, return_buf_sep_jump, return_buf_sep_gas_obs,
       return_buf_frame_jump_to, allocas_below_fmp_def, stmt_state_rel_jump_to] >>
  simp[jump_to_def, lookup_var_def] >>
  rpt conj_tac
  >- (irule immutable_frame_mods_exterior_frame >>
      qexistsl_tac [`es`, `s0`, `sa`] >> simp[lookup_var_def])
  >- (irule return_buf_frame_frame >> qexistsl_tac [`cenv`, `s0`, `sa`] >>
      drule emit_inst_extends >> simp[])
  >- (irule alloca_history_jump >> simp[] >> qexists_tac `s0` >> simp[])
  >- fs[allocas_below_fmp_def]
  >- (fs[ghost_sites_placed_def] >> first_assum ACCEPT_TAC)
  >- (irule ghost_inv_at_mods_exterior_frame >>
      qexistsl_tac [`G0`, `es`, `s0`, `sa`, `tn0`] >>
      fs[ret_pc_ok_def, lookup_var_def])
  >- (irule alloca_frame_same >> simp[]) >>
  simp[bodyPtrDefsTheory.ctor_immutable_kept_def]
QED
