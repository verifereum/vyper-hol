(*
 * The source RET of FmpLowering's stage simulation and its target
 * counterpart: the target runs the same RET, with the same values.
 *
 * TOP-LEVEL:
 *   fmp_stage_ret_source - a returning source step is a RET
 *   fmp_stage_ret_exec   - the target's active RET returns the same values
 *)
Theory fmpStageFmpStepsRetExec
Ancestors
  fmpStageOpSteps fmpStageRetStep fmpStageRunnerFacts fmpStageOpBase fmpStageControl fmpStageRel ptrDiscipline
  fmpStageOpCode fmpStageFocus contextActiveInstProps ptrStaticDiscipline
  o1PassContract contextCodegenRel venomExecSemantics venomState venomInst
  venomExecProofs opcodeClass list fmpStepLayout fmpLowerDefs fmpLowerProps
  venomWf fmpRestoreCheck passSimulationDefs

Theorem fmp_frame_ret_source:
  pre_fmp_syntax_ok fn /\ active_inst fn inst s /\
  step_inst k C inst s = IntRet ret s_end ==>
  inst.inst_opcode = RET /\ s_end = s /\ ret.iret_adopt_fmp = NONE /\
  ?vals. eval_operands inst.inst_operands s = SOME vals /\ vals <> [] /\
         ret.iret_values = FRONT vals
Proof
  strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `inst.inst_opcode <> DRET /\ inst.inst_opcode <> RETFMP` by
    (qpat_x_assum `pre_fmp_syntax_ok fn` mp_tac >>
     simp[pre_fmp_syntax_ok_def, pre_fmp_opcode_def, EVERY_MEM] >>
     disch_then (drule_then strip_assume_tac) >> fs[]) >>
  `step_inst_base inst s = IntRet ret s_end` by
    (qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
     simp[Once step_inst_def] >> IF_CASES_TAC >> simp[AllCaseEqs()]) >>
  `inst.inst_opcode = RET` by metis_tac[step_inst_base_intret_opcodes] >>
  qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  simp[step_inst_base_def] >>
  Cases_on `eval_operands inst.inst_operands s` >> simp[] >>
  rename1 `SOME vals` >> Cases_on `vals` >> simp[] >> strip_tac >> gvs[]
QED

Theorem fmp_stage_ret_source:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  step_inst k C inst s = IntRet ret s_end ==>
  inst.inst_opcode = RET /\ s_end = s /\ ret.iret_adopt_fmp = NONE /\
  ?vals. eval_operands inst.inst_operands s = SOME vals /\ vals <> [] /\
         ret.iret_values = FRONT vals
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_frame_ret_source >> simp[]
QED

Theorem fmp_frame_ret_exec_at:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ pre_fmp_syntax_ok fn /\
  taint_ok fn tn inst s /\ active_inst fn inst s /\
  ptr_use_static_o2_ok P (fn_pv P fn) inst /\ FDOM G SUBSET fn_pv P fn /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo T
    fn fn' PG G tn.t_var s t /\
  step_inst k C inst s = IntRet ret s_end ==>
  inst.inst_opcode = RET /\ active_inst fn' inst t /\
  s_end = s /\ ret.iret_adopt_fmp = NONE /\
  ?ret'. ret'.iret_values = ret.iret_values /\ ret'.iret_adopt_fmp = NONE /\
    !k'. step_inst k' C' inst t = IntRet ret' t
Proof
  strip_tac >>
  drule_all fmp_frame_ret_source >> strip_tac >>
  `active_inst fn' inst t` by
    (irule fmp_frame_target_inst_at >>
     simp[pre_fmp_opcode_def] >> metis_tac[]) >>
  drule_all fmp_frame_ret_step_at >>
  disch_then (qspec_then `C'` strip_assume_tac) >>
  simp[] >> qexists_tac `jr` >> simp[]
QED

Theorem ret_step_intret:
  inst.inst_opcode = RET /\ step_inst k C inst s = q /\ terminates q ==>
  ?ir. q = IntRet ir s
Proof
  strip_tac >> gvs[step_inst_non_invoke, Once step_inst_base_def] >>
  gvs[AllCaseEqs(), terminates_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[terminates_def]
QED

Theorem fmp_focus_ret_result_at:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ pre_fmp_syntax_ok fn /\
  taint_ok fn tn inst s /\ active_inst fn inst s /\ inst.inst_opcode = RET /\
  ptr_use_static_o2_ok P (fn_pv P fn) inst /\ FDOM G SUBSET fn_pv P fn /\
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo T
    fn fn' PG G tn s t floor /\
  terminates (step_inst k C inst s) ==>
  active_inst fn' inst t /\
  ?ret ret'.
    step_inst k C inst s = IntRet ret s /\
    (!k'. step_inst k' C' inst t = IntRet ret' t) /\
    ret'.iret_values = ret.iret_values /\
    ret.iret_adopt_fmp = NONE /\ ret'.iret_adopt_fmp = NONE /\
    ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
      tn.t_mem s.vs_memory t.vs_memory /\
    ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
    s.vs_returndata = t.vs_returndata
Proof
  strip_tac >> fs[fmp_focus_rel_at_def] >>
  `?ret. step_inst k C inst s = IntRet ret s` by
    metis_tac[ret_step_intret] >>
  drule_all fmp_frame_ret_exec_at >>
  disch_then (qspec_then `C'` strip_assume_tac) >>
  simp[] >> qexistsl_tac [`ret`, `ret'`] >> simp[]
QED

Theorem fmp_stage_ret_exec:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' inst' t /\ step_inst k C inst s = IntRet ret s_end ==>
  inst.inst_opcode = RET /\ s_end = s /\ ret.iret_adopt_fmp = NONE /\
  ?ret'. ret'.iret_values = ret.iret_values /\ ret'.iret_adopt_fmp = NONE /\
    !k'. step_inst k' C' inst' t = IntRet ret' t
Proof
  strip_tac >> drule_all fmp_stage_ret_source >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_stage_ret_facts >> strip_tac >>
  fs[fmp_stage_rel_focus_iff, fmp_focus_rel_at_def] >>
  drule_all fmp_frame_ret_exec_at >>
  disch_then (qspec_then `C'` strip_assume_tac) >>
  `ALL_DISTINCT (fn_labels fn')` by
    (qpat_x_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[fmp_frame_rel_at_def] >> metis_tac[fmp_stage_lowered_shape, wf_function_def]) >>
  `inst' = inst` by
    metis_tac[dftGasToListReachBoundaryTheory.active_inst_lookup_distinct,
              optionTheory.SOME_11] >>
  qexists_tac `ret'` >> gvs[]
QED
