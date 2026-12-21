Theory ctorRegisterShape
Ancestors
  loweringShapeProps loweringShapeDefs loweringShapeRules
  moduleLowering compileEnv context emitHelper abiEncoder unitShapeDefs venomInst

Theorem compile_register_constructor_args_shape_mode:
  !args cenv offset data_size.
    loweringShapeDefs$shape_mode_step (VP : string -> bool) static F compiler_label
      (\st. cenv_shape_mode_ok VP static st cenv)
      (compile_register_constructor_args cenv args offset data_size)
      (\cenv' st. cenv_shape_mode_ok VP static st cenv' /\
                  cenv'.ce_return_pc = cenv.ce_return_pc)
Proof
  Induct >> rpt gen_tac
  >- (pure_rewrite_tac[compile_register_constructor_args_def] >>
      irule shape_step_return_mode >> simp[]) >>
  PairCases_on `h` >> pure_rewrite_tac[compile_register_constructor_args_def] >>
  Cases_on `FLOOKUP cenv.ce_vars h0` >> asm_simp_tac bool_ss [optionTheory.option_case_def] >>
  rename1 `FLOOKUP cenv.ce_vars h0 = SOME loc` >>
  Cases_on `var_location_memory_size loc` >> asm_simp_tac bool_ss [optionTheory.option_case_def] >>
  rename1 `var_location_memory_size loc = SOME sz` >>
  irule shape_step_bind_mode >>
  qexists_tac `\ce st. cenv_shape_mode_ok VP static st ce /\
                       ce.ce_return_pc = cenv.ce_return_pc` >>
  conj_tac >- suspend "registered" >>
  irule compile_register_abi_arg_shape_mode >> simp[]
QED
Resume compile_register_constructor_args_shape_mode[registered]:
  qx_gen_tac `ce` >> BETA_TAC >>
  ho_match_mp_tac extbodies_assume_mode >> strip_tac >>
  qpat_assum `ce.ce_return_pc = cenv.ce_return_pc` (SUBST1_TAC o GSYM) >>
  first_x_assum irule
QED
Finalise compile_register_constructor_args_shape_mode

(* The static shape facts used by the existing clients. *)

Theorem compile_register_constructor_args_shape:
  !args cenv offset data_size.
    loweringShapeDefs$shape_step (VP : string -> bool) F compiler_label
      (\st. cenv_shape_ok VP st cenv)
      (compile_register_constructor_args cenv args offset data_size)
      (\cenv' st. cenv_shape_ok VP st cenv' /\
                  cenv'.ce_return_pc = cenv.ce_return_pc)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE
    [shape_mode_step_static, cenv_shape_mode_ok_static]
    (Q.INST [`static` |-> `T`] compile_register_constructor_args_shape_mode))
QED
