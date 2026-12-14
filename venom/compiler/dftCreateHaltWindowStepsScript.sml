Theory dftCreateHaltWindowSteps
Ancestors
  dftRunRel dftCorrectness venomExecSemantics venomEffects venomInst venomState
  venomWf rich_list list arithmetic
Libs
  stepInstBaseLib

Theorem create_halt_window_empty_write_ok:
  inst_wf i /\ ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
  i.inst_opcode <> INVOKE /\ Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  write_effects i.inst_opcode = empty_effects /\
  ~MEM i.inst_opcode [CREATE; CREATE2] /\ ~is_alloca_op i.inst_opcode /\
  ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  (!op. MEM op i.inst_operands ==> ?v. eval_operand op s = SOME v) ==>
  ?u. step_inst_base i s = OK u
Proof
  strip_tac >> Cases_on `i.inst_opcode` >>
  fs[is_terminator_def, is_pseudo_def, is_alloca_op_def, write_effects_def,
     empty_effects_def, all_effects_def] >>
  fs[inst_wf_def] >>
  with_opcode_clause simp >>
  gvs[LENGTH_EQ_NUM_compute, DISJ_IMP_THM, FORALL_AND_THM] >>
  gvs[exec_pure1_def, exec_pure2_def, exec_pure3_def,
      exec_read0_def, exec_read1_def, exec_gas_def, AllCaseEqs()] >>
  Cases_on `s.vs_gas_readings` >> simp[]
QED

Theorem create_halt_window_output_nonpseudo:
  dft_fn_rel fn fn' /\ fn' = dft_fn fn /\ MEM bb fn'.fn_blocks /\
  bb.bb_instructions = front ++ obs::(ws ++ back) /\
  ~is_pseudo obs.inst_opcode ==>
  EVERY (\i. ~is_pseudo i.inst_opcode) (obs::ws)
Proof
  strip_tac >>
  `fn_pseudos_prefix fn'` by
    metis_tac[dft_fn_rel_def, dft_fn_pseudos_prefix] >>
  `pseudos_prefix bb` by metis_tac[fn_pseudos_prefix_def] >>
  simp[listTheory.EVERY_EL] >> rpt strip_tac >>
  qpat_x_assum `pseudos_prefix bb` mp_tac >> simp[pseudos_prefix_def] >>
  qexistsl_tac [`LENGTH front`, `LENGTH front + SUC n`] >>
  simp[EL_APPEND_EQN]
QED
