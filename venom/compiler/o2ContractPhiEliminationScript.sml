Theory o2ContractPhiElimination
Ancestors
  o1PassContract o1PassLift unitTransformDefs
  phiElimCorrectness phiTransform passSimulationDefs passSimulationProps
  stateEquiv venomPassSchedule venomPassDispatcher venomInst venomWf
  venomRetProps venomExecSemantics list combin

Triviality phi_elim_pass_step_function:
  fn_pass_step rpolicy (CFP_Simple VP_PhiElimination) observed s fn out ==>
  out.fpo_function = transform_function fn
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def] >>
  strip_tac >> gvs[fn_pass_output_def]
QED

Triviality phi_elim_fn_bisim_fuel:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ fn_pseudos_prefix fn /\
  first_block_no_preds fn /\ first_block_no_phi fn ==>
  fn_bisim_fuel I fn (transform_function fn)
Proof
  strip_tac >>
  `(transform_function fn).fn_name = fn.fn_name` by
    simp[transform_function_def, ir_function_accfupds] >>
  `fn_entry_label (transform_function fn) = fn_entry_label fn` by
    (simp[transform_function_def,
          GSYM passTransformTheory.function_map_transform_def] >>
     irule fmt_preserves_entry_label >> simp[transform_block_label]) >>
  simp[fn_bisim_fuel_def, fn_entry_state_def] >> rpt strip_tac >>
  rename1 `frame_result_rel (run_blocks k cx fn st) _` >>
  qspecl_then [`k`, `cx`, `fn`, `st`] mp_tac phi_elim_pass_correct >>
  impl_tac >- simp[] >>
  Cases_on `run_blocks k cx fn st` >>
  gvs[terminates_def, run_blocks_not_OK] >>
  Cases_on `run_blocks k cx (transform_function fn) st` >>
  simp[lift_result_def, execution_equiv_def, frame_result_rel_def]
QED

Theorem phi_elim_stage_sim_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_PhiElimination) view C C' /\
  (!name fn. C.ctx_entry = SOME name /\
             lookup_function name C.ctx_functions = SOME fn ==>
             entry_fn_no_return fn) /\
  EVERY (\fn. wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
              fn_pseudos_prefix fn /\ first_block_no_preds fn /\
              first_block_no_phi fn) C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted ==> ctx_sim_fuel I D C C' vs vs
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (fs[ctx_pass_stage_def, LIST_REL_EL_EQN, EVERY_EL] >>
     metis_tac[phi_elim_pass_step_function, phi_elim_fn_bisim_fuel]) >>
  `C'.ctx_entry = C.ctx_entry` by fs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    (rpt gen_tac >> irule run_context_not_int_ret >>
     fs[entry_fn_no_return_def]) >>
  rw[ctx_sim_fuel_def] >>
  mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context) >>
  simp[lift_fuel_I]
QED
