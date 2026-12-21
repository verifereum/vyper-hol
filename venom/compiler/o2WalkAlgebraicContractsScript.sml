Theory o2WalkAlgebraicContracts
Ancestors
  o2WalkFirstRepeat
  o2WalkAlgebraicStep o2WalkCert o2WalkStepWrappers o2WalkCertIntro fnScheduleRowContract
  o2RowLabelAdd o2ScfgOpcodeAbsenceAlgebraic o2RowAlgebraicFmp o2RowPseudos o2ScfgDjumpSccpRow
  o2FnRowCheck o2PassContract o1PassContract o2UnitShapeDefs venomWf venomInst
  venomPassSchedule venomPassDispatcher venomFnInstsProofs algebraicOptDefs list pair

Triviality o2_walk_algebraic_shared:
  MEM k [4;15;47] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row k rp
    (CFP_Simple VP_AlgebraicOptimization)
Proof
  strip_tac >> simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  mp_tac (Q.SPECL [`k`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_AlgebraicOptimization`] o2_walk_first_repeat_facts) >>
  impl_tac >- (simp[] >> fs[o2_fn_passes_def] >> gvs[]) >> strip_tac >>
  drule_all o2_walk_cert_algebraic_row_facts >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn)` by fs[o2_fn_row_def] >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)` by
    (mp_tac (Q.SPECL [`MEMTOP`, `CFP_Simple VP_AlgebraicOptimization`,
       `rp`, `observed`, `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
     simp[o2_fn_passes_def]) >>
  `?t. ao_transform_function_supply s fn = (out.fpo_function,t)` by
    (Cases_on `ao_transform_function_supply s fn` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  `EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i /\
      (i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l]))
    (fn_insts fn)` by
    (`EVERY (\i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l])
        (fn_insts fn)` by
       (qpat_assum `o2_fn_row k fn` mp_tac >>
        fs[o2_fn_row_def] >> rpt strip_tac >> gvs[]) >>
     fs[o1_fn_shape_at_def, fn_shape_ok_at_def, fn_inst_wf_def, EVERY_MEM] >>
     metis_tac[fn_insts_mem_block]) >>
  asm_rewrite_tac[] >>
  qpat_x_assum `MEM k [4;15;47]`
    (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o SIMP_RULE (srw_ss()) []) >>
  qpat_x_assum `o2_fn_row _ fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_def, Excl "isPREFIX"]) >>
  simp[o2_fn_row_def, Excl "isPREFIX"] >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  rpt conj_tac >>
  FIRST [
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_algebraic_opt_no_late_params),
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_algebraic_opt_pre_fmp_syntax_ok),
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_algebraic_opt_pseudos_prefix),
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_algebraic_opt_canonical_params),
    drule_all_then ACCEPT_TAC (SPEC_ALL walk_cert_no_alloca_names),
    (drule_all o2_algebraic_opt_no_label_second_add >> simp[] >> NO_TAC),
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (Q.INST
      [`excluded` |-> `ALLOCA`] scfg_opcode_absence_algebraic))]

QED

Theorem o2_walk_algebraic_linear_steps:
  MEM k [4;15;47] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp k rp
    (CFP_Simple VP_AlgebraicOptimization)
Proof
  strip_tac >> irule o2_walk_step_linear >>
  simp[o2_fn_passes_def, o2_walk_algebraic_shared]
QED

Theorem o2_walk_algebraic_table_step:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 47 rp
    (CFP_Simple VP_AlgebraicOptimization)
Proof
  irule o2_walk_step_djmp_tail >>
  mp_tac (Q.INST [`k` |-> `47`, `rp` |-> `rp`] o2_walk_algebraic_shared) >>
  simp[]
QED
