Theory o2LoweredNames
Ancestors
  compileUnit irSupply list loweringNameScopes integer_word

val lowering_succeeds = ``\deploy mods exps rp runtime_bc unit.
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME (unit : compilation_unit)``

Theorem lowered_unit_var_names:
  !deploy mods exps rp runtime_bc unit.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit ==>
    EVERY (\v. ?n. v = "%" ++ toString n) (unit_ir_vars unit)
Proof
  rpt gen_tac >> BETA_TAC >> disch_tac >>
  simp_tac (srw_ss()) [] >>
  mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV)
    (Q.INST [`bytecode` |-> `runtime_bc`] decimal_lowered_unit)) >>
  impl_tac
  >- (conj_tac >- ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)
        (CONJUNCT1 decimal_lowered_unit_preconditions)) >>
      conj_tac >- ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)
        (CONJUNCT2 decimal_lowered_unit_preconditions)) >>
      first_assum ACCEPT_TAC) >>
  simp_tac bool_ss [EVERY_MEM] >>
  disch_tac >> gen_tac >> disch_tac >>
  first_x_assum drule >>
  disch_then (qx_choose_then `n:num` SUBST1_TAC) >>
  qexists_tac `&n:int` >> simp[integer_wordTheory.toString_def]
QED
