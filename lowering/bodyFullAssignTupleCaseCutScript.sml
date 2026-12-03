(* Dispatch linked tuple assignment with the owner's layout and main-module support. *)
Theory bodyFullAssignTupleCaseCut
Ancestors
  bodyFullAssignTuple bodyFullTupleLocalLayout bodyFullPredsMods bodyFullPostsMods
  bodyFullShadowBodyInv bodyInvSplit bodyInvCodeProps bodySim bodySimFull
  compileUnit compileEnv exprLowering exprSimHypsDefs gasShadow gasContext
  supportedStmts supportedStmtTraverse supportedExprTraverse loweringShapeSource
  constSubst constSubstMods vyperTypeSystem vyperTypeCallGraph vyperInterpreter
  vyperContext vyperAST vyperState list alist finite_map

Theorem tuple_stmt_const_name_free[local]:
  contract_inv mods exps ctx cenv cx /\ stmt_exprs_ok cenv s ==>
  ~supported_stmt_expr_exists (const_name_root cx) s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!x. const_name_root cx x ==> const_name_root_mods cenv.ce_modules x` by
    (drule_then assume_tac contract_inv_cenv_modules >>
     drule_then assume_tac contract_inv_module_codes >>
     Cases >> simp[const_name_root_def,const_name_root_mods_def] >>
     rename1 `cx_const_name cx nsid` >> PairCases_on `nsid` >>
     simp[cx_const_name_def,cx_const_name_mods_def] >>
     Cases_on `ALOOKUP mods NONE` >> fs[cx_tops_def,module_consts_env_def]) >>
  strip_tac >> drule stmt_exprs_ok_module_const_name_free >> disch_then irule >>
  irule (cj 1 supported_stmt_expr_exists_mono) >>
  qexists_tac `const_name_root cx` >> simp[]
QED

Theorem assign_tuple_frag_full_main:
  (!s'' tv t s'3' v t'.
     eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
     body_tuple_target_full_ok_mods mods exps cx (TupleTarget gs) v) /\
  body_expr_full_ok_mods mods exps cx e /\
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (Assign (TupleTarget gs) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Assign (TupleTarget gs) e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
  locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Assign (TupleTarget gs) e) = SOME env' /\
  stmt_exprs_ok cenv (Assign (TupleTarget gs) e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Assign (TupleTarget gs) e) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (Assign (TupleTarget gs) e)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (Assign (TupleTarget gs) e)) /\
  frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx RetQ cenv ret_ty ==>
  stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func) cx lctx RetQ cenv
    (stmt_env cenv lctx ret_ty (Assign (TupleTarget gs) e))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Assign (TupleTarget gs) e)))
    (eval_stmt cx (Assign (TupleTarget gs) e)) es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `EXISTS (\g. ?t. g = BaseTarget t /\ immutable_root cx t /\
                        ~(?nsid. t = TopLevelNameTarget nsid)) gs`
  >- (drule_all_then assume_tac tuple_stmt_const_name_free >>
      irule body_assign_tuple_nested_immutable_full >> asm_rewrite_tac[] >>
      qexistsl_tac [`bindings`, `env`, `env'`, `exps`, `mods`, `cenv.ce_module`,
                    `main_module mods`, `tops`] >> simp[] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `lowered_value_type cenv e = expr_type e`
  >- (Cases_on `?ids. gs = MAP (BaseTarget o NameTarget) ids /\ ids <> [] /\
                     EVERY (\id. ?ty. FLOOKUP env.var_types id = SOME ty) ids`
      >- (gvs[] >>
          drule_all_then assume_tac assign_tuple_locals_bytes_pos_mods >>
          `EVERY (\id. ?ty. FLOOKUP env.var_types id = SOME ty /\
                            0 < type_memory_bytes cenv ty) ids` by
            (fs[EVERY_MEM] >> metis_tac[]) >>
          irule body_assign_tuple_locals_full >> asm_rewrite_tac[] >>
          qexistsl_tac [`bindings`, `env`, `env'`, `exps`, `mods`, `main_module mods`, `tops`] >>
          simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      drule_all_then assume_tac tuple_stmt_const_name_free >>
      irule body_assign_tuple_other_full >> asm_rewrite_tac[] >>
      qexistsl_tac [`bindings`, `env`, `env'`, `exps`, `mods`, `main_module mods`, `tops`] >>
      asm_rewrite_tac[] >> simp[] >> first_assum ACCEPT_TAC) >>
  drule_all_then assume_tac tuple_stmt_const_name_free >>
  irule body_assign_tuple_widened_full >> asm_rewrite_tac[] >>
  qexistsl_tac [`bindings`, `env`, `env'`, `exps`, `mods`, `main_module mods`, `tops`] >>
  simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
