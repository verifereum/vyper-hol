Theory loweringInvokeArgFreshness
Ancestors
  exprLowering exprLoweringProps compileEnv context emitHelper venomInst
  loweringShapeDefs loweringShapeProps loweringShapeRules loweringStateRelDefs
  emitHelperProps compilerInstructionSuffix
  unitShapeDefs vyperAST supportedExprTraverse supportedTraverseFalse list rich_list pair

Overload cenv_shape_mode_ok[local] = ``loweringShapeProps$cenv_shape_mode_ok (combin$K T)``
Overload value_shape_ok[local] = ``loweringShapeProps$value_shape_ok (combin$K T)``

val old_args = ``\st (op : operand). !v. op = Var v ==> not_fresh_at st v``

Triviality emit_multi_op_disjoint_from_old_args:
  EVERY (^old_args input) ops ==>
  EVERY (\i. EVERY (\op. !v. op = Var v ==> ~MEM v i.inst_outputs) i.inst_operands)
    (added_insts input (SND (emit_multi_op opc ops result_count input)))
Proof
  BETA_TAC >>
  `!(xs : instruction list) n. DROP (LENGTH xs + n) xs = []` by
    simp[DROP_EQ_NIL, arithmeticTheory.LESS_EQ_ADD] >>
  simp[emit_multi_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emitHelperPropsTheory.fresh_vars_interval, emit_inst_eq, added_insts_def, state_insts_def,
       all_blocks_def, FLAT_APPEND, APPEND_ASSOC, DROP_APPEND, mk_inst_def] >>
  rw[EVERY_MEM, MEM_GENLIST] >>
  res_tac >> fs[not_fresh_at_def] >>
  first_x_assum (qspec_then `k + input.cs_next_var` mp_tac) >>
  simp[arithmeticTheory.LESS_EQ_ADD]
QED

val dynamic_env = ``\st. cenv_shape_mode_ok F st ce``

Triviality dynamic_expr_argument_shape:
  shape_mode_step F F compiler_label ^dynamic_env
    (compile_expr ce ty expr) (\value st. value_shape_ok st value)
Proof
  irule (Q.INST [`static` |-> `F`] (cj 1 compile_expr_shape_mode)) >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  simp[supported_exists_false]
QED

Theorem staged_arguments_shape_at_cut:
  shape_state input /\ cenv_shape_mode_ok F input ce /\
  compile_stage_intcall_args compile_expr ce es flags tys input = (args,cut) ==>
  shape_state cut /\ cenv_shape_mode_ok F cut ce /\
  input.cs_next_var <= cut.cs_next_var /\ EVERY (plain_operand cut) args
Proof
  strip_tac >>
  mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`, `internal` |-> `F`, `cfn` |-> `compile_expr`]
    compile_stage_intcall_args_shape_mode) >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  simp[supported_exists_false, dynamic_expr_argument_shape] >>
  disch_then (qspecl_then [`ce`,`es`,`flags`,`tys`,`\st. cenv_shape_mode_ok F st ce`] mp_tac) >>
  simp[cenv_shape_ok_stable_mode, shape_mode_step_def] >>
  disch_then (qspecl_then [`input`,`args`,`cut`] mp_tac) >>
  simp[shape_mode_extends_def]
QED

Theorem supplied_and_default_arguments_already_allocated:
  shape_state input /\ cenv_shape_mode_ok F input ce /\
  compile_stage_intcall_args compile_expr ce es flags tys input = (supplied,mid) /\
  compile_stage_intcall_args compile_expr (cenv_without_defaults ce name)
    ds (DROP (LENGTH es) flags) (DROP (LENGTH es) tys) mid = (dflts,cut) ==>
  EVERY (^old_args cut) (supplied ++ dflts)
Proof
  BETA_TAC >> strip_tac >>
  drule_all staged_arguments_shape_at_cut >> strip_tac >>
  `cenv_shape_mode_ok F mid (cenv_without_defaults ce name)` by
    simp[cenv_shape_ok_without_defaults_mode] >>
  drule_all (Q.INST [`ce` |-> `cenv_without_defaults ce name`]
    staged_arguments_shape_at_cut) >> strip_tac >>
  fs[EVERY_APPEND, EVERY_MEM] >> conj_tac >> rpt strip_tac
  >- (irule loweringShapeDefsTheory.not_fresh_at_mono >>
      qexists_tac `mid` >> simp[] >>
      qpat_x_assum `!x. MEM x supplied ==> _` drule >>
      simp[plain_operand_def]) >>
  qpat_x_assum `!x. MEM x dflts ==> _` drule >>
  simp[plain_operand_def]
QED

Theorem staged_intcall_invoke_operands_disjoint_from_outputs:
  shape_state input /\ cenv_shape_mode_ok F input ce /\
  compile_stage_intcall_args compile_expr ce es flags tys input = (supplied,mid) /\
  compile_stage_intcall_args compile_expr (cenv_without_defaults ce name)
    ds (DROP (LENGTH es) flags) (DROP (LENGTH es) tys) mid = (dflts,cut) ==>
  EVERY (\i. EVERY (\op. !v. op = Var v ==> ~MEM v i.inst_outputs) i.inst_operands)
    (added_insts cut
      (SND (emit_multi_op INVOKE (Label label :: supplied ++ dflts) result_count cut)))
Proof
  strip_tac >> irule (BETA_RULE emit_multi_op_disjoint_from_old_args) >>
  drule_all (BETA_RULE supplied_and_default_arguments_already_allocated) >>
  simp[]
QED
