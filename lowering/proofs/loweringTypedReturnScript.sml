Theory loweringTypedReturn
Ancestors
  loweringReturnArity loweringShapeProps loweringShapeRules loweringShapeDefs loweringShapeSource
  compileUnitPackageShape externalEntryShape intCallCalleeInterleavedStatic moduleLowering
  bodyFullShadowInternalCode
  stmtLowering stmtLoweringMono compileEnv compilerInstructionSuffix exprLoweringProps
  vyperTypeSystem supportedTraverseFalse supportedExprTraverse context emitHelper
  callLayoutDefs vyperAST unitShapeDefs list pair venomInst stackPlanTypes

Overload cenv_shape_mode_ok[local] = ``loweringShapeProps$cenv_shape_mode_ok (combin$K T)``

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

val return_arity_step = ``\ty ce P (action : 'a compiler) Q.
  !input result cut.
    action input = (result,cut) /\ shape_state input /\ P input ==>
    shape_state cut /\ cs_extends input cut /\ Q result cut /\
    EVERY (^return_arity_ok ty ce) (added_insts input cut)``

Triviality regular_step_preserves_return_arity:
  shape_mode_step F F compiler_label P (action : 'a compiler) Q ==>
  ^return_arity_step ty ce P action Q
Proof
  BETA_TAC >> simp[shape_mode_step_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >> first_x_assum drule_all >>
  simp[shape_mode_extends_def, EVERY_MEM] >> strip_tac >>
  simp[] >> rpt strip_tac >> res_tac >>
  fs[lowered_inst_mode_ok_def, lowered_restore_ok_def, raw_opcode_ok_def,
     is_raw_return_opcode_def]
QED

Triviality return_arity_step_bind:
  ^return_arity_step ty ce P action Q /\
  (!x. ^(inst [alpha |-> beta] return_arity_step) ty ce (Q x) (next x) R) ==>
  ^(inst [alpha |-> beta] return_arity_step) ty ce P (comp_bind action next) R
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `comp_bind _ _ _ = _` mp_tac >>
  simp[comp_bind_def] >>
  Cases_on `action input` >> simp[] >> strip_tac >>
  rename1 `action input = (value,mid)` >>
  qpat_assum `!i x st. action i = _ /\ _ ==> _`
    (qspecl_then [`input`,`value`,`mid`] mp_tac) >> asm_simp_tac bool_ss [] >>
  strip_tac >>
  qpat_assum `!x i y st. next x i = _ /\ _ ==> _`
    (qspecl_then [`value`,`mid`,`result`,`cut`] mp_tac) >> asm_simp_tac bool_ss [] >>
  strip_tac >>
  conj_tac >- (irule cs_extends_trans >> qexists_tac `mid` >> simp[]) >>
  `added_insts input cut = added_insts input mid ++ added_insts mid cut` by
    (irule added_insts_append >> simp[]) >>
  simp[EVERY_APPEND]
QED

Triviality return_arity_lower_condition:
  ^(inst [alpha |-> ``:operand``] return_arity_step) ty ce (\st. cenv_shape_mode_ok F st ce)
    (lower_value compile_expr ce (BaseT BoolT) condition)
    (\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op)
Proof
  irule regular_step_preserves_return_arity >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`,`internal` |-> `F`,
      `R` |-> `\st. cenv_shape_mode_ok F st ce`,`cfn` |-> `compile_expr`,
      `cenv` |-> `ce`,`e` |-> `condition`,`ty` |-> `BaseT BoolT`]
    (INST_TYPE [alpha |-> ``:type``] lower_value_callback_shape_mode)) >>
  simp[cenv_shape_ok_stable_mode, supported_exists_false,
       Q.INST [`VP` |-> `K T`, `static` |-> `F`] (cj 1 compile_expr_shape_mode)]
QED

Triviality return_arity_jump:
  compiler_label lbl ==>
  ^(inst [alpha |-> ``:unit``] return_arity_step) ty ce (\st. cenv_shape_mode_ok F st ce)
    (emit_jmp_if_not_terminated lbl) (\u st. cenv_shape_mode_ok F st ce)
Proof
  BETA_TAC >> strip_tac >>
  `shape_mode_step F F compiler_label (\st. cenv_shape_mode_ok F st ce)
    (emit_inst JMP [Label lbl] []) (\u st. cenv_shape_mode_ok F st ce)` by
    (mp_tac (Q.SPECL [`F`,`compiler_label`,`\st. cenv_shape_mode_ok F st ce`,
        `JMP`,`[Label lbl]`,`[]`]
        (Q.INST [`VP` |-> `K T`, `static` |-> `F`] shape_step_emit_inst_mode)) >>
     simp[cenv_shape_ok_stable_mode, label_or_plain_def, is_label_operand_def,
          lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def,
          inst_jump_labels_ok_def, is_terminator_def, is_read0_opcode_def,
          label_positions_ok_def, jump_label_ok_def, is_param_opcode_def]) >>
  drule (BETA_RULE regular_step_preserves_return_arity) >>
  simp[emit_jmp_if_not_terminated_def, comp_bind_def, comp_get_def] >>
  strip_tac >> rpt gen_tac >> IF_CASES_TAC
  >- (simp_tac bool_ss [comp_return_def, pairTheory.PAIR_EQ, cs_extends_refl,
      added_insts_def, rich_listTheory.DROP_LENGTH_NIL, EVERY_DEF] >> strip_tac >> gvs[]) >>
  qpat_assum `!ty ce' input cut. _`
    (qspecl_then [`ty`,`ce`,`input`,`cut`] ACCEPT_TAC)
QED

Triviality return_arity_cond_jump:
  compiler_label yes /\ compiler_label no /\ yes <> no ==>
  ^(inst [alpha |-> ``:unit``] return_arity_step) ty ce
    (\st. cenv_shape_mode_ok F st ce /\ plain_operand st test)
    (emit_inst JNZ [test; Label yes; Label no] []) (\u st. cenv_shape_mode_ok F st ce)
Proof
  strip_tac >> match_mp_tac regular_step_preserves_return_arity >>
  mp_tac (Q.SPECL [`F`,`compiler_label`,`\st. cenv_shape_mode_ok F st ce`,
      `JNZ`,`[test; Label yes; Label no]`,`[]`]
    (Q.INST [`VP` |-> `K T`, `static` |-> `F`] shape_step_emit_inst_mode)) >>
  reverse (Cases_on `test`)
  >- simp[shape_mode_step_def, plain_operand_def, is_label_operand_def] >>
  simp[cenv_shape_ok_stable_mode, label_or_plain_def, is_label_operand_def,
       lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def,
       inst_jump_labels_ok_def, is_terminator_def, is_read0_opcode_def,
       label_positions_ok_def, jump_label_ok_def, is_param_opcode_def] >>
  simp_tac bool_ss [DISJ_IMP_THM, FORALL_AND_THM] >> simp[]
QED

Triviality return_arity_new_block:
  compiler_label lbl ==>
  ^(inst [alpha |-> ``:string``] return_arity_step) ty ce (\st. cenv_shape_mode_ok F st ce)
    (new_block lbl) (\x st. cenv_shape_mode_ok F st ce)
Proof
  strip_tac >> match_mp_tac regular_step_preserves_return_arity >>
  ho_match_mp_tac shape_step_new_block_mode >> simp[cenv_shape_ok_stable_mode]
QED

Triviality return_arity_condition_label:
  ^(inst [alpha |-> ``:string``] return_arity_step) ty ce
    (\st. cenv_shape_mode_ok F st ce /\ plain_operand st test) (fresh_label sfx)
    (\l st. (cenv_shape_mode_ok F st ce /\ plain_operand st test) /\
      compiler_label l /\ label_sfx sfx l)
Proof
  match_mp_tac regular_step_preserves_return_arity >>
  ho_match_mp_tac shape_step_fresh_label_sfx_mode >>
  ho_match_mp_tac shape_stable_conj_mode >> simp[cenv_shape_ok_stable_mode] >>
  mp_tac (Q.SPEC `[test]` (Q.INST [`VP` |-> `K T`, `static` |-> `F`] shape_stable_plain_operands_mode)) >>
  simp[]
QED

val arity_beta = CONV_RULE (TOP_DEPTH_CONV BETA_CONV)
fun return_arity_bind_tac post first_step =
  ho_match_mp_tac (GEN_ALL (arity_beta return_arity_step_bind)) >>
  qexists_tac post >> BETA_TAC >> conj_tac >- first_step >>
  gen_tac >> BETA_TAC

Triviality compile_if_return_arity_from_branches:
  ^(inst [alpha |-> ``:unit``] return_arity_step) ty ce (\st. cenv_shape_mode_ok F st ce)
    (compile_stmts ce lc code_ty yes_body) (\u st. cenv_shape_mode_ok F st ce) /\
  ^(inst [alpha |-> ``:unit``] return_arity_step) ty ce (\st. cenv_shape_mode_ok F st ce)
    (compile_stmts ce lc code_ty no_body) (\u st. cenv_shape_mode_ok F st ce) ==>
  ^(inst [alpha |-> ``:unit``] return_arity_step) ty ce (\st. cenv_shape_mode_ok F st ce)
    (compile_stmt ce lc code_ty (If condition yes_body no_body))
    (\u st. cenv_shape_mode_ok F st ce)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  REWRITE_TAC [comp_ignore_bind_def, stmt_return_bind] >> BETA_TAC >>
  return_arity_bind_tac `\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op`
    (MATCH_ACCEPT_TAC (GEN_ALL (arity_beta return_arity_lower_condition))) >>
  rename1 `plain_operand _ test` >>
  return_arity_bind_tac `\l st. (cenv_shape_mode_ok F st ce /\ plain_operand st test) /\
      compiler_label l /\ label_sfx "then" l`
    (MATCH_ACCEPT_TAC (GEN_ALL (arity_beta return_arity_condition_label))) >>
  rename1 `compiler_label yes` >>
  reverse (Cases_on `compiler_label yes /\ label_sfx "then" yes`)
  >- asm_simp_tac bool_ss [] >>
  asm_simp_tac bool_ss [] >>
  return_arity_bind_tac `\l st. (cenv_shape_mode_ok F st ce /\ plain_operand st test) /\
      compiler_label l /\ label_sfx "else" l`
    (MATCH_ACCEPT_TAC (GEN_ALL (arity_beta return_arity_condition_label))) >>
  rename1 `compiler_label no` >>
  reverse (Cases_on `compiler_label no /\ label_sfx "else" no`)
  >- asm_simp_tac bool_ss [] >>
  asm_simp_tac bool_ss [] >>
  `yes <> no` by
    (irule label_sfx_distinct >> qexistsl_tac [`"then"`,`"else"`] >> fs[]) >>
  return_arity_bind_tac `\l st. (cenv_shape_mode_ok F st ce /\ plain_operand st test) /\
      compiler_label l /\ label_sfx "if_exit" l`
    (MATCH_ACCEPT_TAC (GEN_ALL (arity_beta return_arity_condition_label))) >>
  rename1 `compiler_label exit` >>
  reverse (Cases_on `compiler_label exit /\ label_sfx "if_exit" exit`)
  >- asm_simp_tac bool_ss [] >>
  asm_simp_tac bool_ss [] >>
  return_arity_bind_tac `\u st. cenv_shape_mode_ok F st ce`
    (match_mp_tac (GEN_ALL (arity_beta return_arity_cond_jump)) >> fs[]) >>
  return_arity_bind_tac `\l st. cenv_shape_mode_ok F st ce`
    (match_mp_tac (GEN_ALL (arity_beta return_arity_new_block)) >> fs[]) >>
  return_arity_bind_tac `\u st. cenv_shape_mode_ok F st ce` (first_assum ACCEPT_TAC) >>
  return_arity_bind_tac `\s st. cenv_shape_mode_ok F st ce`
    (simp_tac bool_ss [comp_get_def, pairTheory.PAIR_EQ, cs_extends_refl,
      added_insts_def, rich_listTheory.DROP_LENGTH_NIL, EVERY_DEF]) >>
  return_arity_bind_tac `\u st. cenv_shape_mode_ok F st ce`
    (match_mp_tac (GEN_ALL (arity_beta return_arity_jump)) >> fs[]) >>
  return_arity_bind_tac `\l st. cenv_shape_mode_ok F st ce`
    (match_mp_tac (GEN_ALL (arity_beta return_arity_new_block)) >> fs[]) >>
  return_arity_bind_tac `\u st. cenv_shape_mode_ok F st ce` (first_assum ACCEPT_TAC) >>
  return_arity_bind_tac `\s st. cenv_shape_mode_ok F st ce`
    (simp_tac bool_ss [comp_get_def, pairTheory.PAIR_EQ, cs_extends_refl,
      added_insts_def, rich_listTheory.DROP_LENGTH_NIL, EVERY_DEF]) >>
  return_arity_bind_tac `\u st. cenv_shape_mode_ok F st ce`
    (match_mp_tac (GEN_ALL (arity_beta return_arity_jump)) >> fs[]) >>
  IF_CASES_TAC
  >- (return_arity_bind_tac `\l st. cenv_shape_mode_ok F st ce`
      (match_mp_tac (GEN_ALL (arity_beta return_arity_new_block)) >> fs[]) >>
      simp_tac bool_ss [comp_return_def, pairTheory.PAIR_EQ, cs_extends_refl,
      added_insts_def, rich_listTheory.DROP_LENGTH_NIL, EVERY_DEF]) >>
  simp_tac bool_ss [comp_return_def, pairTheory.PAIR_EQ, cs_extends_refl,
      added_insts_def, rich_listTheory.DROP_LENGTH_NIL, EVERY_DEF]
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
  mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`] (cj 1 compile_stmt_shape_mode)) >>
  simp[expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape, shape_mode_step_def] >>
  disch_then (qspecl_then [`ce`,`lc`,`ty`,`stmt`,`input`,
    `SND (compile_stmt ce lc ty stmt input)`] mp_tac) >>
  Cases_on `compile_stmt ce lc ty stmt input` >> simp[] >>
  strip_tac >>
  mp_tac (SIMP_RULE (srw_ss()) [shape_mode_stable_def]
    (Q.INST [`VP` |-> `K T`, `static` |-> `F`, `cenv` |-> `ce`] cenv_shape_ok_stable_mode)) >>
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
  mp_tac (Q.SPECL [`T`,`ce`,`stm`] (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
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

Triviality compile_leaf_return_arity:
  (!value. stmt <> Return value) /\
  (!cond yes no. stmt <> If cond yes no) /\
  (!id fty iter bound body. stmt <> For id fty iter bound body) /\
  shape_state input /\ cenv_shape_mode_ok F input ce /\ loop_ctx_shape_ok lc ==>
  EVERY (^return_arity_ok ty ce)
    (added_insts input (SND (compile_stmt ce lc code_ty stmt input)))
Proof
  strip_tac >>
  `shape_mode_step F F compiler_label
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc code_ty stmt) (\u st. T)` by
    (irule compile_leaf_stmt_shape_mode >>
     simp[expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape]) >>
  drule regular_step_preserves_return_arity >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  qpat_assum `!ty ce' st result cut. compile_stmt _ _ _ _ st = _ /\ _ ==> _`
    (qspecl_then [`ty`,`ce`,`input`,`FST (compile_stmt ce lc code_ty stmt input)`,
      `SND (compile_stmt ce lc code_ty stmt input)`] mp_tac) >>
  simp[]
QED

val typed_list_return = ``\env ce lc ty stmts.
  !next input.
    type_stmts env ty stmts = SOME next /\
    shape_state input /\ cenv_shape_mode_ok F input ce /\ loop_ctx_shape_ok lc /\
    (?pc. ce.ce_return_pc = SOME (PtrVar pc 0)) /\
    ce.ce_returns_count = returns_stack_count
      (\s. MAP (FST o SND) (get_struct_fields ce.ce_struct_fields s)) ty ==>
    EVERY (^return_arity_ok ty ce)
      (added_insts input (SND (compile_stmts ce lc
        (if ty = NoneT then BaseT BoolT else ty) stmts input)))``

Triviality typed_return_list_step:
  ^typed_list_return env ce lc ty stmts /\
  IS_SOME (type_stmts env ty stmts) /\ loop_ctx_shape_ok lc /\
  (?pc. ce.ce_return_pc = SOME (PtrVar pc 0)) /\
  ce.ce_returns_count = returns_stack_count
     (\s. MAP (FST o SND) (get_struct_fields ce.ce_struct_fields s)) ty ==>
  ^(inst [alpha |-> ``:unit``] return_arity_step) ty ce
    (\st. cenv_shape_mode_ok F st ce)
    (compile_stmts ce lc (if ty = NoneT then BaseT BoolT else ty) stmts)
    (\u st. cenv_shape_mode_ok F st ce)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  simp[optionTheory.IS_SOME_EXISTS] >> strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`] (cj 2 compile_stmt_shape_mode)) >>
  simp[expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape, shape_mode_step_def] >>
  disch_then (qspecl_then [`ce`,`lc`,`if ty = NoneT then BaseT BoolT else ty`,
     `stmts`,`input`,`cut`] mp_tac) >>
  simp[] >> strip_tac >>
  conj_tac >- fs[shape_mode_extends_def] >> conj_tac
  >- (
  mp_tac (SIMP_RULE (srw_ss()) [shape_mode_stable_def]
    (Q.INST [`VP` |-> `K T`, `static` |-> `F`,`cenv` |-> `ce`] cenv_shape_ok_stable_mode)) >>
  disch_then (qspecl_then [`ce`,`T`,`compiler_label`,`input`,`cut`] mp_tac) >>
  simp[]) >>
  qpat_assum `!next input. type_stmts _ _ _ = SOME next /\ _ ==> _`
    (qspecl_then [`x`,`input`] mp_tac) >>
  asm_simp_tac bool_ss [SND] >> metis_tac[]
QED

Triviality typed_if_return_arity:
  ^typed_returns_ok env next ce lc ty (If cond yes no) input /\
  ^typed_list_return env ce lc ty yes /\
  ^typed_list_return env ce lc ty no ==>
  EVERY (^return_arity_ok ty ce)
    (added_insts input (SND (compile_stmt ce lc
      (if ty = NoneT then BaseT BoolT else ty) (If cond yes no) input)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  simp[Once type_stmt_def, AllCaseEqs()] >> rpt strip_tac >>
  mp_tac (Q.INST [`code_ty` |-> `if ty = NoneT then BaseT BoolT else ty`,
    `condition` |-> `cond`,`yes_body` |-> `yes`,`no_body` |-> `no`]
    compile_if_return_arity_from_branches) >>
  impl_tac
  >- (conj_tac >> irule typed_return_list_step >> simp[] >>
      qexists_tac `env` >> simp[]) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (qspecl_then [`input`,
    `FST (compile_stmt ce lc (if ty = NoneT then BaseT BoolT else ty) (If cond yes no) input)`,
    `SND (compile_stmt ce lc (if ty = NoneT then BaseT BoolT else ty) (If cond yes no) input)`]
    mp_tac) >> simp[]
QED

Triviality member_stmt_size:
  !stmts stmt. MEM stmt stmts ==> stmt_size stmt < list_size stmt_size stmts
Proof
  Induct >> simp[list_size_thm] >> rpt strip_tac >> gvs[] >> res_tac >>
  decide_tac
QED

val list_return_from_smaller_stmts =
  irule (arity_beta (SPEC_ALL typed_internal_statement_list_return_arity)) >>
  simp[] >> rpt strip_tac
  >~ [`?env next. type_stmts env ty stmts = SOME next`] >-
    (qpat_assum `type_stmts _ _ _ = SOME _` (fn th => metis_tac[th])) >>
  qpat_assum `!m. m < v ==> _` (qspec_then `stmt_size stmt` mp_tac) >>
  impl_tac >-
    (qpat_assum `MEM _ _` (mp_tac o MATCH_MP (SPEC_ALL member_stmt_size)) >>
     gvs[fetch "vyperAST" "stmt_size_def"] >> decide_tac) >>
  disch_then (qspec_then `stmt` mp_tac) >> simp[] >>
  disch_then irule >> simp[] >>
  metis_tac[]

Theorem typed_internal_body_return_arity_from_loops:
  (!env ty next ce lc input id fty iter bound body.
    (!body_env body_lc. ^typed_list_return
       (extend_local env id fty F) body_env body_lc ty body) /\
    ^typed_returns_ok env next ce lc ty (For id fty iter bound body) input ==>
    EVERY (^return_arity_ok ty ce)
      (added_insts input (SND (compile_stmt ce lc
        (if ty = NoneT then BaseT BoolT else ty) (For id fty iter bound body) input)))) ==>
  !env ce lc ty body. ^typed_list_return env ce lc ty body
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `!stmt env ty next ce lc input.
    ^typed_returns_ok env next ce lc ty stmt input ==>
    EVERY (^return_arity_ok ty ce)
      (added_insts input (SND (compile_stmt ce lc
        (if ty = NoneT then BaseT BoolT else ty) stmt input)))` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     completeInduct_on `stmt_size stmt` >> rpt strip_tac >>
     Cases_on `stmt` >> rpt strip_tac
     >~ [`compile_stmt _ _ _ (Return value)`] >-
       (irule (arity_beta typed_internal_return_statement_arity) >> simp[] >>
        qexistsl_tac [`env`,`next`] >> simp[])
     >~ [`compile_stmt _ _ _ (If cond yes no)`] >-
       (irule (arity_beta typed_if_return_arity) >> simp[] >> qexistsl_tac [`env`,`next`] >>
        simp[] >> conj_tac >> rpt gen_tac >> strip_tac >>
        list_return_from_smaller_stmts)
     >> TRY (irule (arity_beta compile_leaf_return_arity) >> simp[] >> NO_TAC) >>
     rename1 `type_stmt env ty (For local_id fty iterator bound loop_body) = SOME next` >>
     qpat_assum `!env ty next ce lc input id fty iter bound body. _`
       (qspecl_then [`env`,`ty`,`next`,`ce`,`lc`,`input`,`local_id`,`fty`,
         `iterator`,`bound`,`loop_body`] mp_tac) >>
     simp[] >> impl_tac
     >- (rpt strip_tac >> list_return_from_smaller_stmts) >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  irule (arity_beta (SPEC_ALL typed_internal_statement_list_return_arity)) >>
  simp[] >> rpt strip_tac
  >~ [`?env next. type_stmts env ty stmts = SOME next`] >-
    (qpat_assum `type_stmts _ _ _ = SOME _` (fn th => metis_tac[th])) >>
  qpat_assum `!stmt env ty next ce lc input. _` (irule o arity_beta) >>
  simp[] >> metis_tac[]
QED

Triviality typed_for_return_arity:
  (!body_env body_lc. ^typed_list_return
    (extend_local env id fty F) body_env body_lc ty loop_body) /\
  ^typed_returns_ok env next ce lc ty (For id fty iter bound loop_body) input ==>
  EVERY (^return_arity_ok ty ce)
    (added_insts input (SND (compile_stmt ce lc
      (if ty = NoneT then BaseT BoolT else ty) (For id fty iter bound loop_body) input)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `?typed_body. type_stmts (extend_local env id fty F) ty loop_body = SOME typed_body` by
    (qpat_x_assum `type_stmt _ _ _ = _` mp_tac >>
     simp[Once type_stmt_def, AllCaseEqs(), optionTheory.IS_SOME_EXISTS]) >>
  qabbrev_tac `code_ty = if ty = NoneT then BaseT BoolT else ty` >>
  qmatch_goalsub_abbrev_tac `SND (action input)` >>
  Cases_on `action input` >> rename1 `action input = (out_value, out_st)` >>
  mp_tac (arity_beta (Q.INST [`static` |-> `F`, `P` |-> `^return_arity_ok ty ce`,
    `cenv` |-> `ce`, `lctx` |-> `lc`, `ty` |-> `code_ty`, `st` |-> `input`,
    `result` |-> `out_value`]
    (REWRITE_RULE [shape_fresh_names_unrestricted]
      (Q.INST [`VP` |-> `K T`] compile_for_shape_mode_every)))) >>
  qpat_assum `Abbrev (action = _)` (fn abbreviation =>
    simp_tac bool_ss [SYM (REWRITE_RULE [markerTheory.Abbrev_def] abbreviation), SND]) >>
  impl_tac
  >- (asm_rewrite_tac[] >> conj_tac
      >- (Cases_on `iter` >> simp[expr_shape_root_mode_dynamic, dynamic_raw_expr_shape]) >>
      conj_tac
      >- (rw[lowered_inst_mode_ok_def, lowered_restore_ok_def, raw_opcode_ok_def,
              is_raw_return_opcode_def] >> fs[]) >>
      map_every qx_gen_tac [`body_env`, `exit_lbl`, `incr_lbl`] >> conj_tac
      >- (match_mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`] (cj 2 compile_stmt_shape_mode)) >>
          simp[expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape]) >>
      qx_gen_tac `body_st` >> strip_tac >>
      `?retpc. body_env.ce_return_pc = SOME (PtrVar retpc 0)` by
        (qexists_tac `pc` >> asm_rewrite_tac[]) >>
      qpat_assum `!body_env body_lc next input. _`
        (qspecl_then [`body_env`, `InLoop exit_lbl incr_lbl`, `typed_body`, `body_st`] mp_tac) >>
      asm_simp_tac bool_ss [Abbr `code_ty`] >>
      disch_then irule >> qexists_tac `pc` >> fs[]) >>
  simp[]
QED

Theorem typed_internal_body_return_arity:
  !env ce lc ty body. ^typed_list_return env ce lc ty body
Proof
  match_mp_tac typed_internal_body_return_arity_from_loops >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> rpt gen_tac >> strip_tac >>
  irule (arity_beta typed_for_return_arity) >> simp[] >>
  qexistsl_tac [`env`, `next`] >> asm_rewrite_tac[]
QED

Theorem compile_internal_function_return_arity_from_typed_body:
  compile_internal_function ce params has_buf nr key trans view ctor ilen
    stmts (if ty = NoneT then NONE else SOME ty) input = ((),final) /\
  shape_state input /\ internal_label_ok input.cs_current_bb /\
  cenv_static_mode_ok F ce /\
  ce.ce_returns_count = returns_stack_count
    (\s. MAP (FST o SND) (get_struct_fields ce.ce_struct_fields s)) ty /\
  (?typed. type_stmts typing ty stmts = SOME typed) /\
  (!body_env. ^typed_list_return typing body_env NoLoop ty stmts) ==>
  EVERY (^return_arity_ok ty ce) (added_insts input final)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (Q.INST [`ret` |-> `if ty = NoneT then NONE else SOME ty`]
    (BETA_RULE (Q.SPEC `ce.ce_returns_count` compile_internal_function_return_arity_at_body))) >>
  simp[returns_stack_count_def] >> impl_tac
  >- (rpt gen_tac >> strip_tac >>
      qabbrev_tac `locked = SND ((if nr then compile_nonreentrant_lock key trans view
                                    else return ()) entry)` >>
      qabbrev_tac `body_env = env with <|ce_imm_alloca := imm; ce_alloca_locals := T|>` >>
      `shape_state locked /\ cenv_shape_mode_ok F locked body_env` by
        (mp_tac (Q.SPECL [`ce`,`params`,`has_buf`,`nr`,`key`,`trans`,
          `view`,`ctor`,`ilen`,`if ty = NoneT then NONE else SOME ty`]
          (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_internal_body_entry_shape_mode)) >>
         simp[shape_mode_step_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
         disch_then (qspecl_then [`input`,`(env,pc,imm)`,`locked`] mp_tac) >>
         simp[Abbr `locked`, Abbr `body_env`, pairTheory.ELIM_UNCURRY]) >>
      `cs_extends input locked` by
        (`cs_extends input entry` by metis_tac[intcall_callee_interleaved_entry_shape] >>
         `cs_extends entry locked` by
           (Cases_on `nr` >> simp[Abbr `locked`, comp_return_def, cs_extends_refl,
            compile_nonreentrant_lock_labels]) >>
         metis_tac[cs_extends_trans]) >>
      qabbrev_tac `code_ty = if ty = NoneT then BaseT BoolT else ty` >>
      `cs_extends locked (SND (compile_stmts body_env NoLoop code_ty stmts locked))` by
        metis_tac[cj 2 compile_stmt_ci_mono, ci_mono_def] >>
      `EVERY (^return_arity_ok ty ce)
        (added_insts locked (SND (compile_stmts body_env NoLoop code_ty stmts locked)))` by
        (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
         qpat_assum `!body_env next input. type_stmts _ _ _ = SOME next /\ _ ==> _`
           (qspecl_then [`body_env`,`typed`,`locked`] mp_tac) >>
         impl_tac >-
           (simp[loop_ctx_shape_ok_def] >>
            fs[Abbr `body_env`, loop_ctx_shape_ok_def] >> metis_tac[]) >>
         simp[Abbr `code_ty`, Abbr `body_env`]) >>
      drule_all added_insts_append >>
      RULE_ASSUM_TAC arity_beta >>
      Cases_on `ty = NoneT` >> gvs[Abbr `code_ty`, EVERY_APPEND]) >>
  simp[]
QED

Theorem typed_internal_package_prefix_return_arity:
  packages = prefix ++ [(label,ce,params,has_buf,nr,key,trans,view,ctor,ilen,stmts,
                         if ty = NoneT then NONE else SOME ty)] ++ rest /\
  shape_state start /\
  EVERY (internal_fn_shape_mode_ok F) packages /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages) /\
  compile_internal_fn_bodies prefix start = ((),prior) /\
  new_block label prior = (old,entry) /\
  compile_internal_function ce params has_buf nr key trans view ctor ilen
    stmts (if ty = NoneT then NONE else SOME ty) entry = ((),after) /\
  ce.ce_returns_count = returns_stack_count
    (\s. MAP (FST o SND) (get_struct_fields ce.ce_struct_fields s)) ty /\
  (?typed. type_stmts typing ty stmts = SOME typed) /\
  (!body_env. ^typed_list_return typing body_env NoLoop ty stmts) /\
  (!i. MEM i (fn_insts callee) ==> MEM i (added_insts entry after)) ==>
  EVERY (\r. raw_return_user_arity r = SOME ce.ce_returns_count)
    (fn_return_insts callee)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `EVERY (internal_fn_shape_mode_ok F) prefix /\
   EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors prefix) /\
   cenv_static_mode_ok F ce /\ internal_label_ok label` by
    gvs[internal_fn_descriptors_map, EVERY_APPEND, MAP_APPEND, internal_fn_shape_mode_ok_def] >>
  drule_all (Q.INST [`static` |-> `F`] compile_internal_fn_bodies_shape_mode) >>
  strip_tac >>
  `shape_state entry /\ internal_label_ok entry.cs_current_bb` by
    (conj_tac >- metis_tac[shape_state_new_block] >> gvs[new_block_def]) >>
  `EVERY (^return_arity_ok ty ce) (added_insts entry after)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     irule (arity_beta compile_internal_function_return_arity_from_typed_body) >> simp[] >>
     qexistsl_tac [`ctor`,`has_buf`,`ilen`,`key`,`nr`,`params`,`stmts`,`trans`,
       `typing`,`view`] >> simp[] >> metis_tac[]) >>
  RULE_ASSUM_TAC arity_beta >>
  fs[fn_return_insts_def, fn_insts_def, MEM_fn_insts_blocks_iff, EVERY_MEM, MEM_FILTER, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED
