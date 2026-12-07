(* The selected MLOAD prefix and the placement of its unexecuted opcode. *)
Theory decodeSuffixPreReadFacts
Ancestors
  fnFrameDeepAbort fnFrameTerminalHalt symControlTerminalPrepareOwn
  asmSymModeOwn asmSymBridge codegenSymRel codegenRel frameRel preparedStackValues
  stackOpSim planExec asmIR venomExecSemantics venomWf
  unitShapeDefs stackPlanGen stackPlanTypes stackModel
  venomInst venomState list finite_map sorting

Theorem decode_mload_selected_prefix_address:
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [arg] /\
  MEM inst (fn_insts fn) /\ opaque_use_ok fn /\
  (?v. step_inst_base inst s = OK v) /\
  eval_operand arg (frame_view fn ra s) = operand_val (frame_view fn ra s) lo arg /\
  (!l. arg = Label l ==> IS_SOME (FLOOKUP lo l)) /\
  (is_var_operand arg ==>
    IS_SOME (stack_get_depth arg ps.ps_stack) \/ IS_SOME (FLOOKUP ps.ps_spilled arg)) /\
  emit_input_plan MLOAD [arg] live ps = (iops,prepared) /\
  reorder_plan dfg [arg] prepared = (rops,arranged) /\
  1 <= LENGTH prepared.ps_stack /\ generated_plan_state_wf_marked spill_base ps /\
  arg <> dead_stack_marker /\
  (!at. operand_equiv dfg arg at ==> at <> dead_stack_marker) /\
  (!at. (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ at = arg) /\
    operand_equiv dfg arg at ==>
    operand_val (frame_view fn ra s) lo arg = operand_val (frame_view fn ra s) lo at) /\
  EVERY (\op. case op of SOSpill off => off < dimword (:256)
                        | SORestore off => off < dimword (:256) | _ => T) ops /\
  ops = iops ++ rops ++ suffix /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps s ast /\
  asm_block_at prog ast.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  MEM r cplan.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= final.ps_alloc.sa_spill_base /\
  final.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  arranged.ps_alloc.sa_spill_base = final.ps_alloc.sa_spill_base /\
  arranged.ps_alloc.sa_next_offset <= final.ps_alloc.sa_next_offset /\
  dfg = dfg_build_function fn /\ ssa_form fn /\ fn_shape_ok fn /\
  asm_static_wf prog /\ code_labels_agree prog lo /\
  sym_frame_inv_own lo prog env own ctx cplan fn ret srest labs0 ps ast ss ==>
  let pre = execute_plan cplan.cp_initial_fmp (iops ++ rops) in
  arranged.ps_stack = stack_pop 1 arranged.ps_stack ++ [arg] /\
  plan_state_residual_wf_marked spill_base [arg] 1 arranged /\
  ?addr mid smid.
    eval_operand arg s = SOME addr /\
    asm_steps lo (build_offset_to_pc prog) prog (LENGTH pre) ast =
      AsmOK (mid with as_stack := mid.as_stack ++ rest) /\
    sym_steps_own prog env own (LENGTH pre) ss = SymOK smid /\
    mid.as_pc = ast.as_pc + LENGTH pre /\
    mid.as_stack = addr :: DROP 1 mid.as_stack /\
    smid.sym_base.as_pc = mid.as_pc /\
    venom_asm_rel lo arranged (frame_view fn ra s with vs_memory := ast.as_memory) mid /\
    context_memory_rel cplan s.vs_memory mid.as_memory /\
    sym_frame_inv_own lo prog env own ctx cplan fn ret srest labs0 arranged
      (mid with as_stack := mid.as_stack ++ rest) smid /\
    mid.as_requests = s.vs_requests /\ smid.sym_base.as_requests = s.vs_requests
Proof
  simp_tac bool_ss [LET_THM, sym_frame_inv_own_def] >> strip_tac >>
  `!n cs sy sy'. asm_sym_rel_own lo prog env own cs sy /\
    sym_steps_mode T prog env own n sy = SymOK sy' ==>
    ?cs'. asm_steps lo (build_offset_to_pc prog) prog n cs = AsmOK cs' /\
      asm_sym_rel_own lo prog env own cs' sy'` by
    (rpt strip_tac >> drule_all asm_sym_steps_mode_sim >> simp[]) >>
  drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)
    (SRULE [asm_sym_rel_core_own, BETA_THM]
      (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo prog env own /\ code = own`,
               `o2pc` |-> `build_offset_to_pc prog`, `allow_own` |-> `T`]
        (SPEC_ALL sym_frame_entry_selected_prefix_sim_marked_mode_conditional))) >>
  disch_then (drule_at (Pat `emit_input_plan _ _ _ _ = _`)) >>
  disch_then (drule_at (Pat `reorder_plan _ _ _ = _`)) >>
  disch_then (drule_at (Pat `ops = iops ++ rops ++ _`)) >>
  disch_then (drule_at (Pat `asm_sym_rel_own _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `sym_kinds_ok _ _ _ _ _ _`)) >>
  disch_then (qspecl_then [`spill_base`,`r`,`labs0`,`final`] mp_tac) >>
  (impl_tac >- (simp[] >> qpat_assum `!at. _ ==> operand_val _ _ _ = _` mp_tac >> simp[])) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`mid`, `smid`] strip_assume_tac)) o SRULE [LENGTH]) >>
  `?addr. eval_operand arg s = SOME addr` by
    (qpat_x_assum `step_inst_base inst s = OK _` mp_tac >>
     Cases_on `eval_operand arg s` >> simp[step_inst_base_opcode_eqs, exec_read1_def]) >>
  rename1 `eval_operand arg s = SOME addr` >>
  qmatch_asmsub_abbrev_tac `venom_asm_rel lo arranged view mid` >>
  `eval_operand arg view = eval_operand arg s` by
    (unabbrev_all_tac >> irule ordinary_inst_operand_frame_view >> simp[] >>
     qexists `inst` >> simp[]) >>
  `operand_val view lo arg = SOME addr` by
    fs[Abbr `view`, venomMemPropsTheory.eval_operand_with_memory,
       genFrameSimTheory.operand_val_memory_update] >>
  `plan_stack_rel lo view (SNOC arg (stack_pop 1 arranged.ps_stack)) mid.as_stack` by
    (pure_rewrite_tac[SNOC_APPEND] >>
     qpat_assum `arranged.ps_stack = stack_pop 1 arranged.ps_stack ++ [arg]`
       (once_rewrite_tac o single o SYM) >> fs[venom_asm_rel_def]) >>
  drule_all plan_stack_rel_snoc_values >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `smid.sym_base.as_pc = mid.as_pc /\
   mid.as_requests = s.vs_requests /\ smid.sym_base.as_requests = s.vs_requests` by
    fs[asm_sym_rel_own_def, venom_asm_terminal_rel_def] >>
  qexistsl [`addr`, `mid`, `smid`] >> fs[sym_steps_mode_def]
QED

Theorem execute_plan_mload_middle_at:
  asm_block_at prog pc (execute_plan fmp (preops ++ SOEmit name :: postops)) ==>
  asm_block_at prog pc
    (execute_plan fmp preops ++ AsmOp name :: execute_plan fmp postops) /\
  asm_block_at prog (pc + LENGTH (execute_plan fmp preops))
    (AsmOp name :: execute_plan fmp postops) /\
  pc + LENGTH (execute_plan fmp preops) < LENGTH prog /\
  EL (pc + LENGTH (execute_plan fmp preops)) prog = AsmOp name
Proof
  simp[Once execute_plan_append, execute_plan_def, exec_stack_op_def] >>
  simp[Once asm_block_at_append, Once asm_block_at_append, asm_block_at_cons]
QED
