Theory o2ContractAffineFolding
Ancestors
  o1PassContract o1PassLift unitTransformDefs simplifyCfgSimTools
  affineFoldingCorrectness affineFoldingDefs affineFoldingProofs
  venomPassSchedule venomPassDispatcher venomInst venomWf
  venomRetProps venomExecSemantics list combin

Theorem af_pass_step_function:
  fn_pass_step rpolicy (CFP_Simple VP_AffineFolding) observed s fn out ==>
  out.fpo_function = af_transform_function fn
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def] >>
  strip_tac >> gvs[fn_pass_output_def]
QED

Triviality af_fn_bisim_fuel:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn ==>
  fn_bisim_fuel I fn (af_transform_function fn)
Proof
  strip_tac >>
  `(af_transform_function fn).fn_name = fn.fn_name` by
    (mp_tac (Q.SPEC `fn` af_transform_position) >> strip_tac >>
     qpat_assum `_ with fn_blocks := _ = fn` (mp_tac o Q.AP_TERM `\f. f.fn_name`) >> simp[]) >>
  `fn_entry_label (af_transform_function fn) = fn_entry_label fn` by
    (mp_tac (Q.SPEC `fn` af_transform_function_labels) >>
     Cases_on `(af_transform_function fn).fn_blocks` >> Cases_on `fn.fn_blocks` >>
     simp[fn_entry_label_def, entry_block_def]) >>
  simp[fn_bisim_fuel_def] >> rpt strip_tac >>
  drule_all af_transform_function_correct >>
  simp[run_blocks_frame_result_refl]
QED

Theorem af_stage_sim_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  (!name fn. C.ctx_entry = SOME name /\
             lookup_function name C.ctx_functions = SOME fn ==>
             entry_fn_no_return fn) /\
  EVERY (\fn. wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn)
    C.ctx_functions /\
  o1_run_state_ok vs ==> ctx_sim_fuel I D C C' vs vs
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (fs[ctx_pass_stage_def, LIST_REL_EL_EQN, EVERY_EL] >>
     metis_tac[af_pass_step_function, af_fn_bisim_fuel]) >>
  `C'.ctx_entry = C.ctx_entry` by fs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    (rpt gen_tac >> irule run_context_not_int_ret >>
     fs[entry_fn_no_return_def]) >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  rw[ctx_sim_fuel_def] >>
  mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context) >>
  simp[lift_fuel_I]
QED
