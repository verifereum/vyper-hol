(* Dispatch linked tuple assignment with the owner's layout and main-module support. *)
Theory bodyFullAssignTupleCaseCut
Ancestors
  bodyFullAssignTuple bodyFullTupleLocalLayout bodyFullPredsMods bodyFullPostsMods
  bodyFullShadowBodyInv bodyInvSplit bodyInvCodeProps bodySim bodySimFull
  compileUnit compileEnv exprLowering exprSimHypsDefs gasShadow gasContext
  supportedStmts supportedStmtTraverse supportedExprTraverse loweringShapeSource
  constSubst constSubstMods vyperTypeSystem vyperTypeCallGraph vyperInterpreter
  vyperContext vyperAST vyperState list alist finite_map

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
  frame_ret_ok_full_mods F mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx RetQ cenv ret_ty ==>
  stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func) cx lctx RetQ cenv
    (bodyPtrDefs$stmts_accesses cenv.ce_modules [Assign (TupleTarget gs) e]) (stmt_env cenv lctx ret_ty (Assign (TupleTarget gs) e))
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
  Cases_on `lowered_value_type cenv e = expr_type e /\
            well_typed_atarget env (TupleTarget gs) (lowered_value_type cenv e)`
  >- (qpat_x_assum `lowered_value_type cenv e = _ /\ _`
        (map_every assume_tac o CONJUNCTS) >>
      Cases_on `?ids. gs = MAP (BaseTarget o NameTarget) ids /\ ids <> [] /\
                     EVERY (\id. ?ty. FLOOKUP env.var_types id = SOME ty) ids`
      >- (gvs[] >>
          drule_all_then assume_tac assign_tuple_locals_bytes_pos_mods >>
          `EVERY (\id. ?ty. FLOOKUP env.var_types id = SOME ty /\
                            0 < type_memory_bytes cenv ty) ids` by
            (fs[EVERY_MEM] >> metis_tac[]) >>
          irule body_assign_tuple_locals_full >> asm_rewrite_tac[] >>
          qexistsl_tac [`bindings`, `env`, `env'`, `exps`, `mods`, `main_module mods`, `tops`] >>
          simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qpat_assum `lowered_value_type cenv e = expr_type e` (fn ty =>
        qpat_assum `well_typed_atarget env (TupleTarget gs) (lowered_value_type cenv e)`
          (assume_tac o PURE_REWRITE_RULE [ty])) >>
      drule_all_then assume_tac tuple_stmt_const_name_free >>
      irule body_assign_tuple_other_full >> asm_rewrite_tac[] >>
      qexistsl_tac [`bindings`, `env`, `env'`, `exps`, `mods`, `main_module mods`, `tops`] >>
      asm_rewrite_tac[] >> simp[] >> first_assum ACCEPT_TAC) >>
  drule_all_then assume_tac tuple_stmt_const_name_free >>
  qpat_assum `~(lowered_value_type cenv e = expr_type e /\ _)`
    (assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
  irule body_assign_tuple_widened_full >> asm_rewrite_tac[] >>
  qexistsl_tac [`bindings`, `env`, `env'`, `exps`, `mods`, `main_module mods`, `tops`] >>
  simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
