Theory loweringTypedReturnScratch
Ancestors
  loweringReturnArity loweringShapeProps loweringShapeRules loweringShapeDefs loweringShapeSource
  compileUnitPackageShape
  stmtLowering stmtLoweringMono compileEnv compilerInstructionSuffix exprLoweringProps
  vyperTypeSystem supportedTraverseFalse supportedExprTraverse context emitHelper
  callLayoutDefs vyperAST unitShapeDefs list pair

val return_arity_ok = ``\ty ce i.
  is_raw_return_opcode i.inst_opcode ==>
  raw_return_user_arity i = SOME
    (returns_stack_count
      (\s. MAP (FST o SND) (get_struct_fields ce.ce_struct_fields s)) ty)``

val typed_returns_ok = ``\env next ce lc ty stmt input.
  type_stmt env ty stmt = SOME next /\
  shape_state input /\ cenv_shape_mode_ok F input ce /\ loop_ctx_shape_ok lc /\
  (?pc. ce.ce_return_pc = SOME (PtrVar pc 0)) /\
  ce.ce_returns_count = returns_stack_count
    (\s. MAP (FST o SND) (get_struct_fields ce.ce_struct_fields s)) ty``

Theorem typed_internal_return_statement_arity:
  ^typed_returns_ok env next ce lc ty (Return value) input ==>
  EVERY (^return_arity_ok ty ce)
    (added_insts input
      (SND (compile_stmt ce lc (if ty = NoneT then BaseT BoolT else ty)
        (Return value) input)))
Proof
  BETA_TAC >> Cases_on `value` >> simp[type_stmt_def, AllCaseEqs()] >> strip_tac
  >- (mp_tac (BETA_RULE (Q.INST [`src_ty` |-> `NoneT`, `ty` |-> `BaseT BoolT`,
          `env'` |-> `env`, `n` |-> `0`] compile_void_internal_return_arity)) >>
      simp[type_stmt_def]) >>
  imp_res_tac (BETA_RULE compile_value_internal_return_arity) >>
  first_x_assum (qspecl_then [`lc`,`x`] mp_tac) >> simp[]
QED

Triviality statement_declaration_return_frame:
  declare_stmt_local ce stmt input = (ce',declared) ==>
  ce'.ce_returns_count = ce.ce_returns_count /\
  ce'.ce_struct_fields = ce.ce_struct_fields /\
  added_insts input declared = [] /\ cs_extends input declared
Proof
  Cases_on `stmt` >>
  simp[declare_stmt_local_def, comp_return_def, added_insts_def, cs_extends_refl] >>
  simp[declare_local_def, comp_bind_def] >> IF_CASES_TAC >>
  simp[comp_bind_def, fresh_var_def, comp_return_def] >>
  strip_tac >> gvs[added_insts_def, state_insts_def, all_blocks_def, cs_extends_def]
QED

Triviality statement_shape_preserves_env:
  shape_state input /\ cenv_shape_mode_ok F input ce /\ loop_ctx_shape_ok lc ==>
  shape_state (SND (compile_stmt ce lc ty stmt input)) /\
  cenv_shape_mode_ok F (SND (compile_stmt ce lc ty stmt input)) ce
Proof
  strip_tac >>
  mp_tac (Q.INST [`static` |-> `F`] (cj 1 compile_stmt_shape_mode)) >>
  simp[expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape, shape_mode_step_def] >>
  disch_then (qspecl_then [`ce`,`lc`,`ty`,`stmt`,`input`,
    `SND (compile_stmt ce lc ty stmt input)`] mp_tac) >>
  Cases_on `compile_stmt ce lc ty stmt input` >> simp[] >>
  strip_tac >>
  mp_tac (SIMP_RULE (srw_ss()) [shape_mode_stable_def]
    (Q.INST [`static` |-> `F`, `cenv` |-> `ce`] cenv_shape_ok_stable_mode)) >>
  disch_then (qspecl_then [`ce`,`IS_SOME ce.ce_return_pc`,`compiler_label`,`input`,`r`] mp_tac) >>
  simp[]
QED

Theorem typed_internal_statement_list_return_arity:
  !stmts.
    (!stmt env next ce lc input.
       MEM stmt stmts /\ ^typed_returns_ok env next ce lc ty stmt input ==>
       EVERY (^return_arity_ok ty ce)
         (added_insts input (SND (compile_stmt ce lc
           (if ty = NoneT then BaseT BoolT else ty) stmt input)))) ==>
    !env next ce lc input.
    type_stmts env ty stmts = SOME next /\
    shape_state input /\ cenv_shape_mode_ok F input ce /\ loop_ctx_shape_ok lc /\
    (?pc. ce.ce_return_pc = SOME (PtrVar pc 0)) /\
    ce.ce_returns_count = returns_stack_count
      (\s. MAP (FST o SND) (get_struct_fields ce.ce_struct_fields s)) ty ==>
    EVERY (^return_arity_ok ty ce)
      (added_insts input (SND (compile_stmts ce lc
        (if ty = NoneT then BaseT BoolT else ty) stmts input)))
Proof
  BETA_TAC >> Induct >- simp[compile_stmt_def, comp_return_def, added_insts_def] >>
  rpt gen_tac >> strip_tac >>
  qx_genl_tac [`env`,`next`,`ce`,`lc`,`input`] >>
  simp[Once type_stmt_def, AllCaseEqs()] >> strip_tac >>
  simp[Once compile_stmt_def, comp_bind_def, comp_get_def, comp_return_def] >>
  IF_CASES_TAC >- simp[comp_return_def, added_insts_def] >>
  rename1 `type_stmt env ty stm = SOME inner` >>
  Cases_on `declare_stmt_local ce stm input` >>
  rename1 `declare_stmt_local ce stm input = (body_env,declared)` >>
  simp[comp_ignore_bind_def, comp_bind_def] >>
  drule statement_declaration_return_frame >> strip_tac >>
  mp_tac (Q.SPECL [`T`,`ce`,`stm`] (Q.INST [`static` |-> `F`]
    declare_stmt_local_shape_mode)) >>
  simp[shape_mode_step_def] >>
  disch_then (qspecl_then [`input`,`body_env`,`declared`] mp_tac) >>
  simp[] >> strip_tac >>
  qabbrev_tac `code_ty = if ty = NoneT then BaseT BoolT else ty` >>
  Cases_on `compile_stmt body_env lc code_ty stm declared` >>
  rename1 `compile_stmt body_env lc code_ty stm declared = (result,mid)` >>
  simp[] >>
  `shape_state mid /\ cenv_shape_mode_ok F mid body_env` by
    (drule_all statement_shape_preserves_env >>
     disch_then (qspecl_then [`code_ty`,`stm`] mp_tac) >> simp[]) >>
  `EVERY (^return_arity_ok ty ce) (added_insts declared mid)` by
    (BETA_TAC >>
     qpat_assum `!stmt env next ce lc input. _`
       (qspecl_then [`stm`,`env`,`inner`,`body_env`,`lc`,`declared`] mp_tac) >>
     simp[]) >>
  qmatch_goalsub_abbrev_tac `added_insts input final` >>
  `EVERY (^return_arity_ok ty ce) (added_insts mid final)` by
    (BETA_TAC >>
     qpat_assum `_ ==> !env next ce lc input. _` mp_tac >>
     impl_tac >-
       (qx_genl_tac [`stmt`,`typing`,`typing'`,`env_record`,`loop_ctx'`,`start`] >>
        strip_tac >>
        qpat_assum `!stmt env next ce lc input. MEM stmt (_::_) /\ _ ==> _`
          (qspecl_then [`stmt`,`typing`,`typing'`,`env_record`,`loop_ctx'`,`start`] mp_tac) >>
        simp[]) >>
     disch_then (qspecl_then [`inner`,`next`,`body_env`,`lc`,`mid`] mp_tac) >>
     simp[Abbr `final`]) >>
  `cs_extends declared mid /\ cs_extends mid final` by
    metis_tac[Abbr `final`, cj 1 compile_stmt_ci_mono, cj 2 compile_stmt_ci_mono,
      ci_mono_def, SND] >>
  `added_insts input final = added_insts declared mid ++ added_insts mid final` by
    metis_tac[added_insts_append, cs_extends_trans, APPEND, APPEND_ASSOC] >>
  gs[EVERY_APPEND]
QED
