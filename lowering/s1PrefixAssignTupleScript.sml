(* Request-prefix companion to bodyFullAssignTuple. *)
Theory s1PrefixAssignTuple
Ancestors
  s1PrefixPreds bodyFullAssignTuple s1PrefixDefs s1PrefixAssignTupleLocalsCode s1PrefixAssignTupleLocalsTrace tupleTargetStoreProps bodySimStmtFacts exprSimSource bodyFullPreds bodySimFull s1PrefixAssignTupleRhsCode s1PrefixAssignTupleFlatTrace stmtSimAssignTuple loweringPosts s1PrefixCompose gasOutcomeFullCompose s1PrefixProps vyperStorageTrace exprSimDefs list s1PrefixTupleWidenedHeads
  s1PrefixAssignTupleExactLayout s1PrefixTupleWidenedLayout tuplePlaceBorrow
  bodyFullTargetDefs bodyFullSimProjection targetPlaceSim valueEncoding
  bodySim supportedStmtTraverse

Theorem body_assign_tuple_targets_word_prefix:
  !cx gs e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
  (!s'' tv t s'3' v t'.
       eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
       body_tuple_target_full_ok cx (TupleTarget gs) v) /\
  (!s'' tv t s'3' v t'.
       eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
       body_tuple_target_prefix_ok cx (TupleTarget gs) v) /\
  body_expr_full_ok cx e /\
  body_expr_prefix_ok cx e /\
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
  supported_stmt tops bindings (Assign (TupleTarget gs) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (Assign (TupleTarget gs) e) ==>
       occurs_abi_decode_target target tops) /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_sim_inv cenv cx env es /\
  ce_locals_declared cenv env /\
  locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Assign (TupleTarget gs) e) = SOME env' /\
  ~supported_stmt_expr_exists (const_name_root cx) (Assign (TupleTarget gs) e) /\
  stmt_exprs_ok cenv (Assign (TupleTarget gs) e) /\
  call_evaluation_safe cx (int_calls_stmt (Assign (TupleTarget gs) e)) /\
  frame_ret_ok_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
  lowered_value_type cenv e = expr_type e /\
  EVERY (\g. (?id ty. g = BaseTarget (NameTarget id) /\
                        FLOOKUP env.var_types id = SOME ty /\
                        0 < type_memory_bytes cenv ty) \/
               (?nsid dty. g = BaseTarget (TopLevelNameTarget nsid) /\
                           supported_scalar_target tops nsid /\
                           type_place_target env (TopLevelNameTarget nsid) = SOME (Type dty) /\
                           is_word_type dty) \/
               (?nsid fld fty.
                  g = BaseTarget (AttributeTarget (TopLevelNameTarget nsid) fld) /\
                  supported_storage_field_write tops nsid fld /\
                  type_place_target env
                    (AttributeTarget (TopLevelNameTarget nsid) fld) =
                    SOME (Type fty) /\ is_word_type fty)) gs ==>
  stmt_frag_prefix (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (Assign (TupleTarget gs) e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Assign (TupleTarget gs) e)))
      (eval_stmt cx (Assign (TupleTarget gs) e)) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then (qx_choose_then `tys` assume_tac) tuple_targets_rhs_type >>
  drule_then assume_tac body_inv_mcopy >>
  qpat_assum `body_inv _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [body_inv_split_def]) >>
  `cenv.ce_module = NONE /\ cenv.ce_modules = [(NONE,tops)]` by
    fs[cenv_module_pins_def] >>
  `~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
     (Assign (TupleTarget gs) e)` by
    (drule_then assume_tac bodySingletonAllocationGuardsTheory.expr_sim_inv_unallocated_root_const >>
     metis_tac[cj 1 loweringShapeSourceTheory.supported_stmt_expr_exists_mono]) >>
  drule_then strip_assume_tac bodyInvCodePropsTheory.body_inv_main_code >>
  `expr_sim_inv_mods [(NONE,tops)] cenv cx env es` by
    fs[exprSimHypsDefsTheory.expr_sim_inv_split_def] >>
  `expr_body_pre_mods [(NONE,tops)] cenv cx env e es` by
    (irule tuple_assignment_rhs_pre >> simp[] >>
     conj_tac >- (qexistsl_tac [`ctx`,`[]`] >> simp[]) >>
     qexistsl_tac [`bindings`,`env'`,`gs`,`ret_ty`,`tops`] >> simp[]) >>
  `expr_body_pre cenv cx env e es` by
    (irule (Q.INST [`tops` |-> `tops`, `ctx` |-> `ctx`,
                     `s` |-> `Assign (TupleTarget gs) e`]
       stmtExprAllocationPrePropsTheory.body_inv_stmt_expr_pre_singleton) >>
     simp[supported_stmt_expr_exists_def, supported_assignment_exists_def] >>
     conj_tac >- (qexists_tac `gs` >> first_assum ACCEPT_TAC) >>
     qexistsl_tac [`ctx`,`tops`] >> simp[]) >>
  drule_then assume_tac expr_body_pre_gas_admissible >>
  `expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (TupleT tys) e es` by metis_tac[body_expr_full_ok_simulations] >>
  `expr_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (TupleT tys) e es` by metis_tac[cj 1 body_expr_prefix_ok_def] >>
  rewrite_tac[stmt_frag_prefix_def, stmt_frag_full_pre_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `(EXISTS (\ty. ~is_word_type ty) tys ==> cenv.ce_target CapMcopy)` by simp[] >>
  drule_all assign_tuple_rhs_code_slices >>
  disch_then (qx_choosel_then [`op`,`su`,`shadow_su`] strip_assume_tac) >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x`
    by fs[ret_pc_ok_def] >>
  qpat_x_assum `expr_sim_full _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE[expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`su`,`shadow_sa`,`shadow_su`,`op`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  simp[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >> strip_tac >>
  qpat_x_assum `expr_sim_prefix _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE[expr_sim_prefix_def, expr_sim_full_pre_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`su`,`shadow_sa`,`shadow_su`,`op`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  `gas_outcome_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     tops cx st0 (bind (eval_expr cx e) (read_result cx)) (es,s0,G0,tn0)
     (\H res ee G tn t. ~t.vs_halted) (\H res ee gt r. ISR res)` by
    (qpat_assum `gas_outcome_full _ _ _ _ _ _ _ _`
       (mp_then Any irule gas_outcome_full_post_source) >>
     simp[] >> rpt strip_tac >> Cases_on `res` >> fs[expr_exit_def]) >>
  rewrite_tac[eval_assign_tuple_action] >>
  pop_assum (mp_then Any irule gas_prefix_full_bind_no_outcome) >>
  simp[storage_trace_frame_bind_all, evaluate_storage_trace_frame,
       storage_trace_frame_read_result, requests_outcomes_frame_bind_all,
       evaluate_requests_outcomes_frame, requests_outcomes_frame_read_result] >>
  rpt gen_tac >> strip_tac >>
  `EVERY (\g. (?id. g = BaseTarget (NameTarget id)) \/
              (?ns. g = BaseTarget (TopLevelNameTarget ns)) \/
              (?ns fld. g = BaseTarget (AttributeTarget (TopLevelNameTarget ns) fld))) gs` by
    (simp[EVERY_MEM] >> gvs[EVERY_MEM] >> metis_tac[]) >>
  drule_all assign_tuple_flat_no_outcome >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Theorem body_assign_tuple_locals_prefix:
  !cx ids e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
  (!s'' tv t s'3' v t'.
       eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
       body_tuple_target_full_ok cx (TupleTarget (MAP (BaseTarget o NameTarget) ids)) v) /\
  (!s'' tv t s'3' v t'.
       eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
       body_tuple_target_prefix_ok cx (TupleTarget (MAP (BaseTarget o NameTarget) ids)) v) /\
  body_expr_full_ok cx e /\
  body_expr_prefix_ok cx e /\
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
  supported_stmt tops bindings (Assign (TupleTarget (MAP (BaseTarget o NameTarget) ids)) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (Assign (TupleTarget (MAP (BaseTarget o NameTarget) ids)) e) ==>
       occurs_abi_decode_target target tops) /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_sim_inv cenv cx env es /\
  ce_locals_declared cenv env /\
  locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Assign (TupleTarget (MAP (BaseTarget o NameTarget) ids)) e) = SOME env' /\
  stmt_exprs_ok cenv (Assign (TupleTarget (MAP (BaseTarget o NameTarget) ids)) e) /\
  call_evaluation_safe cx (int_calls_stmt (Assign (TupleTarget (MAP (BaseTarget o NameTarget) ids)) e)) /\
  frame_ret_ok_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
  ids <> [] /\
  EVERY (\id. ?ty. FLOOKUP env.var_types id = SOME ty /\
                     0 < type_memory_bytes cenv ty) ids /\
  lowered_value_type cenv e = expr_type e ==>
  stmt_frag_prefix (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (Assign (TupleTarget (MAP (BaseTarget o NameTarget) ids)) e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Assign (TupleTarget (MAP (BaseTarget o NameTarget) ids)) e)))
      (eval_stmt cx (Assign (TupleTarget (MAP (BaseTarget o NameTarget) ids)) e)) es
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `gs = MAP (BaseTarget o NameTarget) ids` >>
  `~supported_stmt_expr_exists (const_name_root cx) (Assign (TupleTarget gs) e)` by
    metis_tac[bodySimTheory.body_inv_stmt_const_name_free] >>
  `~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (Assign (TupleTarget gs) e)` by
    (drule_then assume_tac bodySingletonAllocationGuardsTheory.expr_sim_inv_unallocated_root_const >>
     metis_tac[cj 1 loweringShapeSourceTheory.supported_stmt_expr_exists_mono]) >>
  drule_then strip_assume_tac bodyInvCodePropsTheory.body_inv_main_code >>
  drule_then strip_assume_tac (iffLR bodySimTheory.body_inv_split_def) >>
  `cenv.ce_module = NONE` by fs[bodySimTheory.cenv_module_pins_split_def] >>
  `expr_sim_inv_mods [(NONE,tops)] cenv cx env es` by
    fs[exprSimHypsDefsTheory.expr_sim_inv_split_def] >>
  `expr_body_pre_mods [(NONE,tops)] cenv cx env e es` by
    (mp_tac (Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`,
        `ctx` |-> `ctx`, `bindings` |-> `bindings`, `gs` |-> `gs`,
        `ret_ty` |-> `ret_ty`, `env'` |-> `env'`] tuple_assignment_rhs_pre) >>
     simp[]) >>
  `expr_body_pre cenv cx env e es` by
    (mp_tac (Q.INST [`tops` |-> `tops`, `ctx` |-> `ctx`,
         `s` |-> `Assign (TupleTarget gs) e`]
        stmtExprAllocationPrePropsTheory.body_inv_stmt_expr_pre_singleton) >>
     fs[supportedStmtTraverseTheory.supported_stmt_expr_exists_def]) >>
  `expr_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (expr_type e) e es` by metis_tac[cj 1 body_expr_prefix_ok_def] >>
  qpat_x_assum `Abbrev (gs = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  pure_rewrite_tac[stmt_frag_prefix_def, stmt_frag_full_pre_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all assign_tuple_locals_rhs_code >>
  disch_then (qx_choosel_then [`tys`,`op`,`su`,`shadow_su`] strip_assume_tac) >>
  irule assign_tuple_locals_prefix_from_rhs >>
  qpat_x_assum `expr_sim_prefix _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [expr_sim_prefix_def, expr_sim_full_pre_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`su`,`shadow_sa`,`shadow_su`,
                           `op`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[expr_body_pre_gas_admissible, ret_pc_ok_def])) >>
  simp[]
QED

Theorem body_assign_tuple_other_prefix:
  !cx gs e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
  (!s'' tv t s'3' v t'.
       eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
       body_tuple_target_full_ok cx (TupleTarget gs) v) /\
  (!s'' tv t s'3' v t'.
       eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
       body_tuple_target_prefix_ok cx (TupleTarget gs) v) /\
  body_expr_full_ok cx e /\
  body_expr_prefix_ok cx e /\
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
  supported_stmt tops bindings (Assign (TupleTarget gs) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (Assign (TupleTarget gs) e) ==>
       occurs_abi_decode_target target tops) /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_sim_inv cenv cx env es /\
  ce_locals_declared cenv env /\
  locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Assign (TupleTarget gs) e) = SOME env' /\
  ~supported_stmt_expr_exists (const_name_root cx) (Assign (TupleTarget gs) e) /\
  stmt_exprs_ok cenv (Assign (TupleTarget gs) e) /\
  call_evaluation_safe cx (int_calls_stmt (Assign (TupleTarget gs) e)) /\
  frame_ret_ok_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
  ~EXISTS (\g. ?t. g = BaseTarget t /\ immutable_root cx t /\
                     ~(?nsid. t = TopLevelNameTarget nsid)) gs /\
  lowered_value_type cenv e = expr_type e /\
  ~(?ids. gs = MAP (BaseTarget o NameTarget) ids /\ ids <> [] /\
            EVERY (\id. ?ty. FLOOKUP env.var_types id = SOME ty) ids) ==>
  stmt_frag_prefix (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (Assign (TupleTarget gs) e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Assign (TupleTarget gs) e)))
      (eval_stmt cx (Assign (TupleTarget gs) e)) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `well_typed_atarget env (TupleTarget gs) (lowered_value_type cenv e)`
  >- (irule tuple_assign_exact_with_borrowed_frame_prefix >> simp[] >>
      rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      map_every qexists_tac [`bindings`,`env`,`env'`,`tops`] >> gvs[]) >>
  irule tuple_assign_widened_prefix_from_heads >> simp[] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`bindings`,`env`,`env'`,`tops`] >> gvs[]
QED

Theorem body_assign_tuple_widened_prefix:
  !cx gs e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
  (!s'' tv t s'3' v t'.
       eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
       body_tuple_target_full_ok cx (TupleTarget gs) v) /\
  (!s'' tv t s'3' v t'.
       eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
       body_tuple_target_prefix_ok cx (TupleTarget gs) v) /\
  body_expr_full_ok cx e /\
  body_expr_prefix_ok cx e /\
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
  supported_stmt tops bindings (Assign (TupleTarget gs) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (Assign (TupleTarget gs) e) ==>
       occurs_abi_decode_target target tops) /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_sim_inv cenv cx env es /\
  ce_locals_declared cenv env /\
  locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Assign (TupleTarget gs) e) = SOME env' /\
  ~supported_stmt_expr_exists (const_name_root cx) (Assign (TupleTarget gs) e) /\
  stmt_exprs_ok cenv (Assign (TupleTarget gs) e) /\
  call_evaluation_safe cx (int_calls_stmt (Assign (TupleTarget gs) e)) /\
  frame_ret_ok_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
  ~EXISTS (\g. ?t. g = BaseTarget t /\ immutable_root cx t /\
                     ~(?nsid. t = TopLevelNameTarget nsid)) gs /\
  (lowered_value_type cenv e <> expr_type e \/
     ~well_typed_atarget env (TupleTarget gs) (lowered_value_type cenv e)) ==>
  stmt_frag_prefix (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (Assign (TupleTarget gs) e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Assign (TupleTarget gs) e)))
      (eval_stmt cx (Assign (TupleTarget gs) e)) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  irule tuple_widened_prefix_from_nested_heads >> simp[] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`bindings`,`env`,`env'`,`tops`] >> asm_rewrite_tac[] >>
  (reverse conj_tac >-
    (disch_then (fn eq =>
       qpat_assum `lowered_value_type cenv e <> expr_type e \/ _`
         (mp_tac o PURE_REWRITE_RULE [eq])) >> simp[NoAsms])) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM (BaseTarget head) gs` by
    (qpat_assum `EL j gs = BaseTarget head` (SUBST1_TAC o SYM) >> simp[EL_MEM]) >>
  `F` suffices_by simp[] >>
  qpat_x_assum `~EXISTS _ gs` (irule o NOT_ELIM) >>
  pure_once_rewrite_tac[EXISTS_MEM] >> qexists_tac `BaseTarget head` >> simp[]
QED

Theorem body_assign_tuple_nested_immutable_prefix:
  !cx gs e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
  (!s'' tv t s'3' v t'.
       eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
       body_tuple_target_full_ok cx (TupleTarget gs) v) /\
  (!s'' tv t s'3' v t'.
       eval_expr cx e s'' = (INL tv,t) /\ read_result cx tv s'3' = (INL v,t') ==>
       body_tuple_target_prefix_ok cx (TupleTarget gs) v) /\
  body_expr_full_ok cx e /\
  body_expr_prefix_ok cx e /\
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
  supported_stmt tops bindings (Assign (TupleTarget gs) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (Assign (TupleTarget gs) e) ==>
       occurs_abi_decode_target target tops) /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_sim_inv cenv cx env es /\
  ce_locals_declared cenv env /\
  locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Assign (TupleTarget gs) e) = SOME env' /\
  ~supported_stmt_expr_exists (const_name_root cx) (Assign (TupleTarget gs) e) /\
  stmt_exprs_ok cenv (Assign (TupleTarget gs) e) /\
  call_evaluation_safe cx (int_calls_stmt (Assign (TupleTarget gs) e)) /\
  frame_ret_ok_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
  EXISTS (\g. ?t. g = BaseTarget t /\ immutable_root cx t /\
                    ~(?nsid. t = TopLevelNameTarget nsid)) gs ==>
  stmt_frag_prefix (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (Assign (TupleTarget gs) e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Assign (TupleTarget gs) e)))
      (eval_stmt cx (Assign (TupleTarget gs) e)) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `lowered_value_type cenv e = expr_type e /\
            well_typed_atarget env (TupleTarget gs) (lowered_value_type cenv e)`
  >- (qpat_x_assum `lowered_value_type cenv e = _ /\ _`
        (map_every assume_tac o CONJUNCTS) >>
      irule tuple_assign_exact_with_borrowed_frame_prefix >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qexistsl_tac [`bindings`,`env`,`env'`,`tops`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      strip_tac >> qpat_x_assum `gs = MAP _ _` SUBST_ALL_TAC >>
      qpat_x_assum `EXISTS _ _` (mp_tac o PURE_REWRITE_RULE [EXISTS_MAP]) >>
      simp[EVERY_MEM,immutable_root_def,target_root_def]) >>
  qpat_assum `~(lowered_value_type cenv e = expr_type e /\ _)`
    (assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
  irule tuple_assign_widened_prefix_from_heads >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  qexistsl_tac [`bindings`,`env`,`env'`,`tops`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
