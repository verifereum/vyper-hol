(* Request-prefix companion to bodyFullAssignAttrStorage. *)
Theory s1PrefixAssignAttrStorage
Ancestors
  s1PrefixPreds s1PrefixDefs s1PrefixCompose s1PrefixProps bodySimFull
  stmtSimAssignAttrStorage stmtSimProps exprSimTopLevelProps exprSimHyps exprSimDefs
  exprLoweringProps fragExec compileEnv loweringPosts stateRelProj
  gasShadowCompileStmtHelpers gasShadowState gasShadow gasOutcomeFull
  gasOutcomeFullCompose tuplePlaceStep vyperStorageFootprint vyperStorageTrace
  vyperInterpreter vyperState sum list
  s1PrefixAssignAttrStorageTrace s1PrefixInvalidTraceDomain
Libs monadsyntax

Theorem compile_assign_attr_storage_prefix:
  !DF lo d ctx shadow_ctx PG func shadow_func cx lctx RetQ cenv ty env
   src id fld sid fty fsz e es ts tr id_str slot.
  get_module_code cx src = SOME ts /\
  find_var_decl_by_name id ts = SOME (StorageVarDecl tr (StructT sid),id_str) /\
  lookup_var_slot_from_layout cx tr src id_str = SOME slot /\
  cenv.ce_hashmap_info (src,id) = NONE /\
  cenv.ce_module_var_type (src,id) = SOME (StructT sid) /\
  ALOOKUP (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fld =
      SOME (fty,fsz) /\
  is_word_type fty /\
  expr_type e = fty /\
  expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e) e es /\
  expr_vv_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e) e es /\
  expr_body_pre cenv cx env e es ==>
  stmt_frag_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ty
        (Assign (BaseTarget (AttributeTarget (TopLevelNameTarget (src,id)) fld)) e))
      (stmt_env (gas_shadow_env T cenv) lctx ty
        (gas_shadow_stmt
          (Assign (BaseTarget (AttributeTarget (TopLevelNameTarget (src,id)) fld)) e)))
      (eval_stmt cx
        (Assign (BaseTarget (AttributeTarget (TopLevelNameTarget (src,id)) fld)) e)) es
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[stmt_frag_prefix_def, stmt_frag_full_pre_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `storage_trace_domain cx st0 es.storage_trace`
  >- suspend "valid" >>
  irule gas_prefix_full_invalid_trace_domain >> simp[evaluate_storage_trace_frame]
QED

Resume compile_assign_attr_storage_prefix[valid]:
  `valid_horizon cx st0 (storage_trace_horizon es.storage_trace)
     es.storage_trace` by fs[storage_trace_domain_def] >>
  `stmt_state_rel (storage_trace_horizon es.storage_trace)
     ctx func cenv cx es s0` by metis_tac[] >>
  `FLOOKUP cenv.ce_module_vars (src,id) =
     SOME (if tr then TransientLoc (n2w slot) else StorageLoc (n2w slot))` by
    (drule stmt_state_rel_vars_rels >> strip_tac >>
     irule toplevel_storage_ce_vars >> goal_assum (drule_at Any) >> simp[]) >>
  `is_word_type (expr_type e)` by simp[] >>
  drule_all assign_attr_storage_code_parts >> strip_tac >> gvs[] >>
  rename1 `emit_void _ _ su = ((),sb)` >>
  `ci_mono sa sm /\ ci_mono sm sn /\ ci_mono sn su /\ ci_mono su sb` by
    metis_tac[compile_expr_ci_mono, ci_mono_emit_op, ci_mono_unwrap_value,
              ci_mono_emit_void, pairTheory.SND] >>
  `fn_has_code sa sm func` by
    (fs[ci_mono_def] >> metis_tac[fn_has_code_split, cs_extends_trans]) >>
  `?shadow_sm. compile_expr (gas_shadow_env T cenv) (expr_type e)
                  (gas_shadow_expr e) shadow_sa = (vv,shadow_sm) /\
                gas_shadow_state sm shadow_sm` by
    (`gas_shadow_compiles (compile_expr cenv (expr_type e) e)
       (compile_expr (gas_shadow_env T cenv) (expr_type e) (gas_shadow_expr e))`
       by irule gas_shadow_stmt_compile_expr_env >>
     qpat_x_assum `gas_shadow_compiles _ _`
       (qspecl_then [`sa`,`shadow_sa`] mp_tac o REWRITE_RULE [gas_shadow_compiles_def]) >>
     Cases_on `compile_expr (gas_shadow_env T cenv) (expr_type e)
                 (gas_shadow_expr e) shadow_sa` >> simp[]) >>
  `cs_extends shadow_sa shadow_sm /\ cs_extends shadow_sm shadow_sb` by
    (qpat_x_assum `stmt_env _ _ _ (gas_shadow_stmt _) _ = _` mp_tac >>
     simp[gas_shadow_stmt_def, gas_shadow_assignment_def, gas_shadow_expr_def] >>
     strip_tac >>
     drule_at (Pat `stmt_env _ _ _ _ _ = _`) assign_attr_storage_code_parts >>
     simp[] >> strip_tac >>
     qpat_x_assum `!tr' slot'. _` (qspecl_then [`tr`,`n2w slot`] strip_assume_tac) >>
     gvs[] >>
     rename1 `emit_op ADD _ shadow_sm = (shadow_dst,shadow_sn)` >>
     rename1 `unwrap_value cenv vv shadow_sn = (shadow_op,shadow_su)` >>
     `ci_mono shadow_sa shadow_sm /\ ci_mono shadow_sm shadow_sn /\
      ci_mono shadow_sn shadow_su /\ ci_mono shadow_su shadow_sb` by
       metis_tac[compile_expr_ci_mono, ci_mono_emit_op, ci_mono_unwrap_value,
                 ci_mono_emit_void, pairTheory.SND] >>
     fs[ci_mono_def] >> metis_tac[cs_extends_trans]) >>
  `fn_has_code shadow_sa shadow_sm shadow_func` by
    metis_tac[fn_has_code_split] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
          not_fresh_at sa x` by fs[ret_pc_ok_def] >>
  `gas_admissible (eval_expr cx e) expr_vv_res_ok es` by
    metis_tac[expr_body_pre_vv_gas_admissible] >>
  `gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cx st0 (eval_expr cx e) (es,s0,G0,tn0)` by
    (qpat_x_assum `expr_vv_sim_prefix _ _ _ _ _ _`
      (qspecl_then [`st0`,`sa`,`sm`,`shadow_sa`,`shadow_sm`,`vv`,`s0`,`G0`,`tn0`]
       mp_tac o REWRITE_RULE [expr_vv_sim_prefix_def, expr_vv_sim_full_pre_def]) >>
     simp[] >> disch_then irule >> first_assum ACCEPT_TAC) >>
  rewrite_tac[eval_assign_attr_toplevel_action] >>
  irule gas_prefix_full_bind_no_new_outcome >> simp[] >>
  rpt gen_tac >> strip_tac >>
  drule_all storage_attr_assign_suffix_no_outcome >> simp[]
QED

Finalise compile_assign_attr_storage_prefix
