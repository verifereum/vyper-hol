(* Selection and local callee specialization share no global old/own implication. *)
Theory symFrameInvokeEntryAssembly
Ancestors
  symFrameInvokeSupport symFrameInvokePrefixOwn
  symInvokeEntryFacts symInvokeEntryOwn asmSymOwnStep
  symFnSimSpec codegenSymRel fnFrameDeepInvoke asmSymBridge asmSymSem
  frameRel contextCodegenRel codegenRel unitShapeDefs stackPlanGen
  stackPlanTypes planExec asmSem venomExecSemantics venomState venomInst
  dfgDefs list symPlannerSim prefixExec mixedPrefixSim symShuffleSim gasFrameSim
  fnFrameStepsRevertForward o2UnitShapeDefs

(* Parametric in execution, relation and frame: the canonical adapter uses
   sym_steps/asm_sym_rel/sym_frame_inv directly, without own-data bounds. *)
Theorem sym_invoke_enter_callee_paired_local_at:
  !run rel frame abort_cut fuel ctx cp callee Inv cvs prog o2pc args rest srest lo st
   inst arg_ops nm nl ps dfg ops fn ra mem0 vs base r ret ss.
  (!j cas ret_off saved ret_lbl scas saved_sym cpc.
    j < LENGTH ctx.ctx_functions /\ EL j ctx.ctx_functions = callee /\
    MEM callee.fn_name (fcg_analyze ctx).fcg_reachable /\
    fn_entry_inv Inv ctx callee cvs /\
    asm_block_at prog cas.as_pc (execute_plan cp.cp_initial_fmp (EL j cp.cp_regions).sr_plan) /\
    LENGTH (get_params (HD callee.fn_blocks).bb_instructions) < dimword (:256) /\
    fn_has_retpc callee /\
    fn_entry_state_rel cp callee cvs cas (n2w ret_off) (saved ++ rest) /\
    FLOOKUP o2pc (w2n ((n2w ret_off):bytes32)) = SOME cpc /\
    rel cas scas /\
    scas.sym_stack = [Lab ret_lbl 0] ++ MAP Val (REVERSE args) ++ (saved_sym ++ srest) /\
    MEM (AsmLabel ret_lbl) prog /\
    (!b. b IN FDOM scas.sym_mem_labels ==> context_spill_byte cp b) ==>
    (!vs'. run_blocks fuel ctx callee cvs = Halt vs' ==>
      ?n as'. asm_steps lo o2pc prog n cas = AsmHalt as' /\
        venom_asm_terminal_rel vs' as' /\ sym_terminal (run n scas)) /\
    (!a vs'. run_blocks fuel ctx callee cvs = Abort a vs' ==>
      ?n as'. ((a = Revert_abort /\ asm_steps lo o2pc prog n cas = AsmRevert as') \/
        (a = ExHalt_abort /\ asm_steps lo o2pc prog n cas = AsmFault as')) /\
        venom_asm_terminal_rel vs' as' /\ (sym_terminal (run n scas) \/
        abort_cut cas scas a vs')) /\
    (!rv vs'. run_blocks fuel ctx callee cvs = IntRet rv vs' ==>
      ?n as' ss'. asm_steps lo o2pc prog n cas = AsmOK as' /\
        as'.as_pc = cpc /\ as'.as_stack = REVERSE rv.iret_values ++ (saved ++ rest) /\
        fn_return_state_rel ctx cp callee vs' cas as' /\
        run n scas = SymOK ss' /\ rel as' ss' /\
        ss'.sym_stack = MAP Val (REVERSE rv.iret_values) ++ (saved_sym ++ srest) /\
        (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp callee.fn_name b ==>
          FLOOKUP ss'.sym_mem_labels b = FLOOKUP scas.sym_mem_labels b) /\
        (!b. b IN FDOM ss'.sym_mem_labels ==> context_spill_byte cp b))) /\
  (?j iops prepared rops arranged ret_lbl ret_off post mid saved cas pc sms scas saved_sym.
    callee.fn_name = nm /\ compute_operands inst = arg_ops /\
    LENGTH args = LENGTH arg_ops /\
    j < LENGTH ctx.ctx_functions /\ EL j ctx.ctx_functions = callee /\
    MEM callee.fn_name (fcg_analyze ctx).fcg_reachable /\
    fn_entry_inv Inv ctx callee cvs /\
    asm_block_at prog cas.as_pc (execute_plan cp.cp_initial_fmp (EL j cp.cp_regions).sr_plan) /\
    LENGTH (get_params (HD callee.fn_blocks).bb_instructions) < dimword (:256) /\
    fn_has_retpc callee /\
    fn_entry_state_rel cp callee cvs cas (n2w ret_off) (saved ++ rest) /\
    FLOOKUP o2pc (w2n ((n2w ret_off):bytes32)) =
      SOME (st.as_pc + LENGTH (execute_plan cp.cp_initial_fmp (iops ++ rops)) + 3) /\
    emit_input_plan INVOKE (compute_operands inst) nl ps = (iops,prepared) /\
    reorder_plan dfg (compute_operands inst) prepared = (rops,arranged) /\
    ops = iops ++ rops ++
      [SOPushLabel ret_lbl; SOPushLabel nm; SOEmit "JUMP"; SOLabel ret_lbl] ++ post /\
    asm_steps lo o2pc prog (LENGTH (execute_plan cp.cp_initial_fmp (iops ++ rops))) st = AsmOK mid /\
    asm_block_at prog mid.as_pc (execute_plan cp.cp_initial_fmp
      ([SOPushLabel ret_lbl; SOPushLabel nm; SOEmit "JUMP"; SOLabel ret_lbl] ++ post)) /\
    fn_frame_inv ctx cp lo fn ra rest mem0 arranged vs mid /\
    plan_state_residual_wf_marked base (compute_operands inst)
      (LENGTH (compute_operands inst)) arranged /\
    arranged.ps_stack = stack_pop (LENGTH arg_ops) arranged.ps_stack ++ arg_ops /\
    mid.as_stack = REVERSE args ++ saved ++ rest /\
    LENGTH saved = LENGTH (stack_pop (LENGTH arg_ops) arranged.ps_stack) /\
    r.sr_spill_base <= arranged.ps_alloc.sa_spill_base /\
    arranged.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    asm_steps lo o2pc prog 3 mid = AsmOK cas /\
    cas = mid with <| as_stack := n2w ret_off :: mid.as_stack; as_pc := pc |> /\
    frame arranged mid sms /\
    asm_steps lo o2pc prog (LENGTH (execute_plan cp.cp_initial_fmp (iops ++ rops)) + 3) st = AsmOK cas /\
    run (LENGTH (execute_plan cp.cp_initial_fmp (iops ++ rops)) + 3) ss = SymOK scas /\
    rel cas scas /\
    scas.sym_stack = [Lab ret_lbl 0] ++ MAP Val (REVERSE args) ++ saved_sym ++ srest /\
    LIST_REL (op_kind_ok_at sh fn ret)
      (REVERSE (stack_pop (LENGTH arg_ops) arranged.ps_stack)) saved_sym /\
    scas.sym_mem_labels = sms.sym_mem_labels /\
    (!b. b IN FDOM scas.sym_mem_labels ==> context_spill_byte cp b) /\
    MEM (AsmLabel ret_lbl) prog) ==>
  ?j iops prepared rops arranged ret_lbl ret_off post mid saved cas pc sms scas saved_sym.
    callee.fn_name = nm /\ compute_operands inst = arg_ops /\
    LENGTH args = LENGTH arg_ops /\
    j < LENGTH ctx.ctx_functions /\ EL j ctx.ctx_functions = callee /\
    MEM callee.fn_name (fcg_analyze ctx).fcg_reachable /\
    fn_entry_inv Inv ctx callee cvs /\
    asm_block_at prog cas.as_pc (execute_plan cp.cp_initial_fmp (EL j cp.cp_regions).sr_plan) /\
    LENGTH (get_params (HD callee.fn_blocks).bb_instructions) < dimword (:256) /\
    fn_has_retpc callee /\
    fn_entry_state_rel cp callee cvs cas (n2w ret_off) (saved ++ rest) /\
    FLOOKUP o2pc (w2n ((n2w ret_off):bytes32)) =
      SOME (st.as_pc + LENGTH (execute_plan cp.cp_initial_fmp (iops ++ rops)) + 3) /\
    emit_input_plan INVOKE (compute_operands inst) nl ps = (iops,prepared) /\
    reorder_plan dfg (compute_operands inst) prepared = (rops,arranged) /\
    ops = iops ++ rops ++
      [SOPushLabel ret_lbl; SOPushLabel nm; SOEmit "JUMP"; SOLabel ret_lbl] ++ post /\
    asm_steps lo o2pc prog (LENGTH (execute_plan cp.cp_initial_fmp (iops ++ rops))) st = AsmOK mid /\
    asm_block_at prog mid.as_pc (execute_plan cp.cp_initial_fmp
      ([SOPushLabel ret_lbl; SOPushLabel nm; SOEmit "JUMP"; SOLabel ret_lbl] ++ post)) /\
    fn_frame_inv ctx cp lo fn ra rest mem0 arranged vs mid /\
    plan_state_residual_wf_marked base (compute_operands inst)
      (LENGTH (compute_operands inst)) arranged /\
    arranged.ps_stack = stack_pop (LENGTH arg_ops) arranged.ps_stack ++ arg_ops /\
    mid.as_stack = REVERSE args ++ saved ++ rest /\
    LENGTH saved = LENGTH (stack_pop (LENGTH arg_ops) arranged.ps_stack) /\
    r.sr_spill_base <= arranged.ps_alloc.sa_spill_base /\
    arranged.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    asm_steps lo o2pc prog 3 mid = AsmOK cas /\
    cas = mid with <| as_stack := n2w ret_off :: mid.as_stack; as_pc := pc |> /\
    frame arranged mid sms /\
    asm_steps lo o2pc prog (LENGTH (execute_plan cp.cp_initial_fmp (iops ++ rops)) + 3) st = AsmOK cas /\
    run (LENGTH (execute_plan cp.cp_initial_fmp (iops ++ rops)) + 3) ss = SymOK scas /\
    rel cas scas /\
    scas.sym_stack = [Lab ret_lbl 0] ++ MAP Val (REVERSE args) ++ saved_sym ++ srest /\
    LIST_REL (op_kind_ok_at sh fn ret)
      (REVERSE (stack_pop (LENGTH arg_ops) arranged.ps_stack)) saved_sym /\
    scas.sym_mem_labels = sms.sym_mem_labels /\
    (!b. b IN FDOM scas.sym_mem_labels ==> context_spill_byte cp b) /\
    MEM (AsmLabel ret_lbl) prog /\
    (!vs'. run_blocks fuel ctx callee cvs = Halt vs' ==>
      ?n as'. asm_steps lo o2pc prog n cas = AsmHalt as' /\
        venom_asm_terminal_rel vs' as' /\ sym_terminal (run n scas)) /\
    (!a vs'. run_blocks fuel ctx callee cvs = Abort a vs' ==>
      ?n as'. ((a = Revert_abort /\ asm_steps lo o2pc prog n cas = AsmRevert as') \/
        (a = ExHalt_abort /\ asm_steps lo o2pc prog n cas = AsmFault as')) /\
        venom_asm_terminal_rel vs' as' /\ (sym_terminal (run n scas) \/
        abort_cut cas scas a vs')) /\
    (!rv vs'. run_blocks fuel ctx callee cvs = IntRet rv vs' ==>
      ?n as' ss'. asm_steps lo o2pc prog n cas = AsmOK as' /\
        as'.as_pc = st.as_pc + LENGTH (execute_plan cp.cp_initial_fmp (iops ++ rops)) + 3 /\
        as'.as_stack = REVERSE rv.iret_values ++ (saved ++ rest) /\
        fn_return_state_rel ctx cp callee vs' cas as' /\
        run n scas = SymOK ss' /\ rel as' ss' /\
        ss'.sym_stack = MAP Val (REVERSE rv.iret_values) ++ (saved_sym ++ srest) /\
        (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp callee.fn_name b ==>
          FLOOKUP ss'.sym_mem_labels b = FLOOKUP scas.sym_mem_labels b) /\
        (!b. b IN FDOM ss'.sym_mem_labels ==> context_spill_byte cp b))
Proof
  rpt gen_tac >> strip_tac >>
  `scas.sym_stack = [Lab ret_lbl 0] ++ MAP Val (REVERSE args) ++ (saved_sym ++ srest)` by
    simp[APPEND_ASSOC] >>
  first_x_assum drule_all >> strip_tac >>
  qexistsl [`j`, `iops`, `prepared`, `rops`, `arranged`, `ret_lbl`, `ret_off`,
    `post`, `mid`, `saved`, `cas`, `pc`, `sms`, `scas`, `saved_sym`] >>
  simp[]
QED

Theorem sym_invoke_enter_callee_paired_local =
  PURE_REWRITE_RULE [op_kind_ok_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`] (SPEC_ALL sym_invoke_enter_callee_paired_local_at))
