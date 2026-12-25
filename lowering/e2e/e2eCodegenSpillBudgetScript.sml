Theory e2eCodegenSpillBudget
Ancestors
  e2eProducers contextPlanSpillBound codegen planExec symbolResolve venomLayout
  list arithmetic

Overload spill_count[local] =
  ``\ops. LENGTH (FILTER (\op. case op of SOSpill _ => T | _ => F) ops)``

Triviality execute_plan_spill_size:
  !ops.
    2 * spill_count ops <= SUM (MAP asm_inst_size (execute_plan fmp ops))
Proof
  Induct >> simp[execute_plan_def] >> Cases_on `h` >>
  rw[exec_stack_op_def, SUM_APPEND, asm_inst_size_def] >>
  fs[execute_plan_def] >> decide_tac
QED

Theorem finalize_codegen_spill_budget:
  finalize_codegen fin rpolicy unit = SOME bc /\
  generate_context_plan unit.cu_context = SOME cplan /\
  max_live_eom unit.cu_context = SOME max_eom ==>
  initial_fmp_value cplan.cp_initial_fmp max_eom < max_eom + 2 ** 20
Proof
  strip_tac >> drule finalize_codegen_success_plan >> strip_tac >> gvs[] >>
  `SUM (MAP asm_inst_size (execute_plan cplan.cp_initial_fmp (context_plan_ops cplan))) <
    65536` by (fs[asm_symbols_ok_def, SUM_APPEND] >> decide_tac) >>
  mp_tac (Q.SPEC `context_plan_ops cplan`
    (Q.INST [`fmp` |-> `cplan.cp_initial_fmp`] execute_plan_spill_size)) >> strip_tac >>
  drule_all generate_context_plan_spill_bound >> strip_tac >>
  `MAX max_eom cplan.cp_initial_fmp <= max_eom + 32 * spill_count (context_plan_ops cplan)` by
    (simp[MAX_LE] >> decide_tac) >>
  REWRITE_TAC[initial_fmp_value_def] >>
  qabbrev_tac `peak = MAX max_eom cplan.cp_initial_fmp` >>
  `venomLayout$ceil32 peak < peak + 32` by
    (simp[venomLayoutTheory.ceil32_def] >> qabbrev_tac `residue = peak MOD 32` >>
     IF_CASES_TAC >> gvs[] >> decide_tac) >>
  `spill_count (context_plan_ops cplan) <= 32767` by decide_tac >>
  decide_tac
QED
