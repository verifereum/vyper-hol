(* Dispatch base-target assignment with linked-unit support and owner layout. *)
Theory bodyFullAssignBaseCaseCut
Ancestors
  bodyFullAssign bodyFullAssignLocalLayout bodyInvModuleProps
  bodyFullPredsMods bodyFullShadowBodyInv bodyInvSplit bodyFullPreds
  compileUnit exprSimHypsDefs bodySim gasShadow stmtLowering
  supportedStmtTraverse supportedStmts vyperTypeSystem vyperInterpreter
  vyperTypeCallGraph vyperAST finite_map list alist

fun project_assign th = PURE_REWRITE_RULE [COND_CLAUSES]
  (Q.INST [`project` |-> `T`] th)

Theorem assign_base_frag_full_main:
  (!src tops. ALOOKUP mods src = SOME tops ==> struct_args_unique tops) /\
  (!s'' pv t' s'3' v t''.
     eval_expr cx e s'' = (INL pv,t') /\ read_result cx pv s'3' = (INL v,t'') ==>
     body_base_target_full_ok_mods mods exps cx t) /\
  body_expr_full_ok_mods mods exps cx e /\
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods src tops cenv cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (Assign (BaseTarget t) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Assign (BaseTarget t) e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  ce_locals_declared cenv env /\ locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Assign (BaseTarget t) e) = SOME env' /\
  stmt_exprs_ok cenv (Assign (BaseTarget t) e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
     (Assign (BaseTarget t) e) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
             (vyperSubscriptOverlap$accesses_stmt (Assign (BaseTarget t) e)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (Assign (BaseTarget t) e)) /\
  frame_ret_ok_full_mods F mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx RetQ cenv ret_ty ==>
  stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx lctx RetQ cenv
    (bodyPtrDefs$stmts_accesses cenv.ce_modules [Assign (BaseTarget t) e]) (stmt_env cenv lctx ret_ty (Assign (BaseTarget t) e))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Assign (BaseTarget t) e)))
    (eval_stmt cx (Assign (BaseTarget t) e)) es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `struct_args_unique tops` by
    (drule_then assume_tac module_body_inv_lookup >> first_x_assum drule >> simp[]) >>
  `src = cenv.ce_module` by fs[module_body_inv_def] >>
  pop_assum SUBST_ALL_TAC >>
  Cases_on `?id ty. t = NameTarget id /\ FLOOKUP env.var_types id = SOME ty /\
                    is_word_type ty`
  >- (qpat_x_assum `?id ty. _` strip_assume_tac >>
      qpat_x_assum `t = NameTarget _` SUBST_ALL_TAC >>
      irule (project_assign body_assign_local_word_full) >>
      rpt (CHANGED_TAC (first_assum (irule_at Any))) >>
      asm_rewrite_tac[]) >>
  Cases_on `?id ty. t = NameTarget id /\ FLOOKUP env.var_types id = SOME ty /\
                    ~is_word_type ty /\
                    (expr_type e = ty \/ lowered_value_type cenv e = ty \/
                     is_bytestring_type ty \/
                     has_length_word (expr_type e) /\ is_empty_value_expr e)`
  >- (qpat_x_assum `?id ty. _`
        (qx_choosel_then [`id`,`ty`] (map_every assume_tac o CONJUNCTS)) >>
      qpat_x_assum `t = NameTarget _` SUBST_ALL_TAC >>
      `0 < type_memory_bytes cenv ty` by
        (drule_all_then ACCEPT_TAC assign_local_memory_bytes_pos_mods) >>
      Cases_on `lowered_value_type cenv e = expr_type e \/
                is_bytestring_type (expr_type e) /\
                is_bytestring_type (lowered_value_type cenv e) /\
                arg_type_fits (lowered_value_type cenv e) (expr_type e)`
      >- (`lowered_value_type cenv e = ty \/ is_bytestring_type ty \/
           has_length_word (expr_type e) /\ is_empty_value_expr e` by metis_tac[] >>
          irule (project_assign body_assign_local_memory_full) >>
          rpt (CHANGED_TAC (first_assum (irule_at Any))) >>
          asm_rewrite_tac[]) >>
      irule (project_assign body_assign_local_widened_full) >>
      rpt (CHANGED_TAC (first_assum (irule_at Any))) >>
      asm_rewrite_tac[]) >>
  Cases_on `?id fld sid fty.
              t = AttributeTarget (NameTarget id) fld /\
              FLOOKUP env.var_types id = SOME (StructT sid) /\
              attribute_type env.type_defs (StructT sid) fld = SOME fty /\
              is_word_type fty`
  >- (qpat_x_assum `?id fld sid fty. _` strip_assume_tac >>
      qpat_x_assum `t = AttributeTarget _ _` SUBST_ALL_TAC >>
      irule (project_assign body_assign_attr_local_full) >>
      rpt (CHANGED_TAC (first_assum (irule_at Any))) >>
      asm_rewrite_tac[]) >>
  irule (project_assign body_assign_nonlocal_linked_full) >>
  rpt (CHANGED_TAC (first_assum (irule_at Any))) >>
  asm_rewrite_tac[]
QED
