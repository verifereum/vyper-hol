Theory cseProofs
Ancestors cseDefs cseExecutionProps cseBlockSimulationProps cseTransformProps
  availExprDefs venomInst stateEquivProps passSimulationProps

Theorem cse_single_pass_correct:
  !cutoff fuel ctx fn s.
    wf_function fn /\ cse_reachable_wf_ssa fn /\ fn_inst_wf fn /\
    EVERY (\i. ~is_alloca_op i.inst_opcode) (fn_insts fn) /\
    (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> DALLOCA /\ inst.inst_opcode <> BUMP) /\
    s.vs_inst_idx = 0 /\ fn_entry_label fn = SOME s.vs_current_bb ==>
    (?e. run_blocks fuel ctx fn s = Error e) \/
    lift_result (state_equiv {}) (execution_equiv {}) (execution_equiv {})
      (run_blocks fuel ctx fn s)
      (run_blocks fuel ctx (cse_single_pass cutoff fn) s)
Proof
  rpt strip_tac >> Cases_on `avail_analyze fn` >> simp[cse_single_pass_def]
  >- (disj2_tac >> irule lift_result_refl >>
      simp[state_equiv_refl, execution_equiv_refl]) >>
  rename1 `avail_analyze fn = SOME result` >>
  irule cse_prefix_simulation_entry >>
  simp[state_equiv_refl] >>
  qexists_tac `cse_block_transform cutoff (dfg_build_function fn) result` >>
  simp[cse_block_lookup, cse_block_phi, stateEquivPropsTheory.state_equiv_refl] >>
  rpt conj_tac
  >- metis_tac[cse_block_instruction]
  >- (rpt strip_tac >> irule cse_prefix_block_replacement >> metis_tac[]) >>
  rpt strip_tac >>
  imp_res_tac stateEquivPropsTheory.state_equiv_empty_eq >>
  gvs[cse_block_phi] >> metis_tac[stateEquivPropsTheory.state_equiv_refl]
QED
