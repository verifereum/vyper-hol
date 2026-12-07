(* Paired preparation at a specified body-plan cursor. *)
Theory decodeSuffixPreReadAlignedOwn
Ancestors
  decodeSuffixPreReadFacts fnFrameSymbolicPrefix fnFrameDeepAbort fnFrameTerminalHalt
  fnBlockBody fnBlockBodyClasses fnBlockBodySteps generatedPrefixSim
  symControlTerminalPrepareOwn asmSymModeOwn asmSymBridge codegenSymRel
  fnFramePrefix frameViewFacts preparedStackValues
  asmSymSem asmSem asmIR frameRel codegenRel stackOpSim planExec
  stackPlanGen stackPlanTypes stackModel unitShapeDefs venomWf
  venomExecSemantics venomState venomInst venomEffects list finite_map sorting

Theorem decode_mload_active_own_pre_read_aligned:
  body_plan_inv_reloc rp unit cplan prog unit.cu_context lo
    (build_offset_to_pc prog) fi fn r lv dfg cfg ch growth spill_base
    lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs block_ops ps_dfs_after
    ps_after prefix_ops rest_ops k ps pc0 s ast ra pc_ret rest mem0 /\
  sym_frame_inv_own lo prog env own unit.cu_context cplan fn ret srest
    labs0 ps ast ss /\
  active_inst fn inst s /\ inst.inst_opcode = MLOAD /\
  (?v. step_inst_base inst s = OK v) /\
  code_labels_agree prog lo /\ asm_static_wf prog ==>
  ?out arg addr final iops prepared rops arranged emitted popped tail
    popops optops chunk pre post mid smid.
    inst.inst_outputs = [out] /\ inst.inst_operands = [arg] /\
    compute_operands inst = [arg] /\ eval_operand arg s = SOME addr /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ k = s.vs_inst_idx /\
    generate_inst_plan lv dfg cfg fn inst
      (live_vars_at lv bb.bb_label (k + 1)) (bb_is_halting bb)
      (k + 1 < LENGTH bb.bb_instructions /\
       is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
      bb.bb_label ps = SOME (chunk,final) /\
    emit_input_plan MLOAD [arg] (live_vars_at lv bb.bb_label (k + 1)) ps = (iops,prepared) /\
    reorder_plan dfg [arg] prepared = (rops,arranged) /\
    emitted = (arranged with ps_stack := stack_push (Var out) (stack_pop 1 arranged.ps_stack)) /\
    (if bb_is_halting bb then (popops,popped) = ([],emitted)
     else popmany_plan
       (MAP Var (FILTER (\x. ~MEM x (live_vars_at lv bb.bb_label (k + 1))) [out]))
       emitted = (popops,popped)) /\
    (if FILTER (\x. MEM x (live_vars_at lv bb.bb_label (k + 1))) [out] = []
     then (optops,tail) = ([],popped)
     else optimistic_swap_plan dfg inst (live_vars_at lv bb.bb_label (k + 1))
       (k + 1 < LENGTH bb.bb_instructions /\
        is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
       popped = (optops,tail)) /\
    final = release_dead_spills (live_vars_at lv bb.bb_label (k + 1)) tail /\
    chunk = (iops ++ rops) ++ [SOEmit "MLOAD"] ++ (popops ++ optops) /\
    pre = execute_plan cplan.cp_initial_fmp (iops ++ rops) /\
    post = execute_plan cplan.cp_initial_fmp (popops ++ optops) /\
    asm_block_at prog ast.as_pc (pre ++ (AsmOp "MLOAD" :: post)) /\
    asm_block_at prog mid.as_pc (AsmOp "MLOAD" :: post) /\
    mid.as_pc < LENGTH prog /\ EL mid.as_pc prog = AsmOp "MLOAD" /\
    mid.as_pc = ast.as_pc + LENGTH pre /\
    asm_steps lo (build_offset_to_pc prog) prog (LENGTH pre) ast =
      AsmOK (mid with as_stack := mid.as_stack ++ rest) /\
    sym_steps_own prog env own (LENGTH pre) ss = SymOK smid /\
    mid.as_stack = addr :: DROP 1 mid.as_stack /\
    arranged.ps_stack = stack_pop 1 arranged.ps_stack ++ [arg] /\
    plan_state_residual_wf_marked spill_base [arg] 1 arranged /\
    smid.sym_base.as_pc = mid.as_pc /\
    venom_asm_rel lo arranged (frame_view fn ra s with vs_memory := ast.as_memory) mid /\
    context_memory_rel cplan s.vs_memory mid.as_memory /\
    sym_frame_inv_own lo prog env own unit.cu_context cplan fn ret srest labs0
      arranged (mid with as_stack := mid.as_stack ++ rest) smid /\
    mid.as_requests = s.vs_requests /\ smid.sym_base.as_requests = s.vs_requests
Proof
  strip_tac >>
  drule_all body_plan_active_inst_reloc >> strip_tac >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule body_plan_inv_facts_reloc >> strip_tac >>
  drule_all body_operands_le_16 >> strip_tac >>
  drule_all body_plan_inv_step_reloc >>
  disch_then (qx_choosel_then [`ops`, `final`, `remaining`] strip_assume_tac) >>
  drule_all body_plan_inv_static_reloc >> strip_tac >>
  drule body_plan_inv_equiv_reloc >> disch_then drule >> disch_then drule >> strip_tac >>
  qhdtm_assum `body_plan_inv_reloc`
    (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_def]) >>
  `?arg out. inst.inst_operands = [arg] /\ compute_operands inst = [arg] /\
             inst.inst_outputs = [out]` by
    (qpat_assum `inst.inst_opcode = MLOAD` (fn op_eq =>
       qhdtm_assum `inst_wf` (mp_tac o SIMP_RULE (srw_ss())
         [inst_wf_def, op_eq, LENGTH_EQ_NUM_compute])) >>
     strip_tac >> rename1 `inst.inst_operands = [arg]` >>
     rename1 `inst.inst_outputs = [out]` >> qexistsl [`arg`, `out`] >>
     simp[compute_operands_def, python_stack_operands_def, ir_specific_operand_order_def]) >>
  `!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)` by
    (`!e. step_inst 0 unit.cu_context inst s <> Error e` by
       gvs[step_inst_non_invoke] >>
     drule body_plan_inv_label_resolve_reloc >> disch_then drule >>
     disch_then drule >> disch_then (qspec_then `0` mp_tac) >> simp[]) >>
  `venom_to_evm_name inst.inst_opcode = SOME "MLOAD"` by simp[venom_to_evm_name_def] >>
  `generate_regular_inst_plan lv dfg cfg fn inst
      (live_vars_at lv bb.bb_label (k + 1)) (bb_is_halting bb)
      (k + 1 < LENGTH bb.bb_instructions /\
       is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
      bb.bb_label ps = (ops,final)` by
    (qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = SOME (ops,final)` mp_tac >>
     gvs[generate_inst_plan_def, is_pre_codegen_opcode_def, is_param_opcode_def,
         is_unlowered_fmp_opcode_def, is_raw_fmp_opcode_def,
         is_unlowered_internal_call_opcode_def]) >>
  drule_all regular_plan_selected_prefix >>
  disch_then (qx_choosel_then
    [`iops`, `prepared`, `selected`, `rops`, `arranged`, `emitted`,
     `popops`, `popped`, `optops`, `tail`] (map_every assume_tac o CONJUNCTS)) >>
  `selected = compute_operands inst` by
    (qpat_x_assum `selected = _ \/ _` mp_tac >> simp[is_commutative_def]) >>
  qpat_x_assum `selected = _` SUBST_ALL_TAC >>
  suspend "pre_read"
QED

Resume decode_mload_active_own_pre_read_aligned[pre_read]:
  `arranged.ps_alloc.sa_spill_base = final.ps_alloc.sa_spill_base /\
   arranged.ps_alloc.sa_next_offset <= final.ps_alloc.sa_next_offset` by
    (`emitted.ps_alloc = arranged.ps_alloc` by simp[emit_output_fold_alloc] >>
     `emitted.ps_alloc.sa_spill_base = final.ps_alloc.sa_spill_base /\
      emitted.ps_alloc.sa_next_offset <= final.ps_alloc.sa_next_offset` by
       (irule regular_postfix_alloc_frame >>
        goal_assum (drule_at (Pat `final = release_dead_spills _ _`)) >>
        goal_assum (drule_at (Pat `if _ then _ else optimistic_swap_plan _ _ _ _ _ = _`)) >>
        goal_assum (drule_at (Pat `if _ then _ else popmany_plan _ _ = _`)) >> gvs[]) >>
     qpat_x_assum `emitted.ps_alloc = arranged.ps_alloc` SUBST_ALL_TAC >>
     simp[]) >>
  `fn_shape_ok fn` by (fs[unit_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  `ops = (iops ++ rops) ++ SOEmit "MLOAD" :: (popops ++ optops)` by simp[APPEND_ASSOC] >>
  qpat_assum `inst.inst_opcode = MLOAD` (fn opc =>
    qpat_assum `compute_operands inst = [arg]` (fn eq =>
      qpat_assum `emit_input_plan _ _ _ _ = _` (assume_tac o REWRITE_RULE [opc,eq]))) >>
  qpat_assum `compute_operands inst = [arg]` (fn eq =>
    qpat_assum `reorder_plan _ _ _ = _` (assume_tac o REWRITE_RULE [eq])) >>
  drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`) decode_mload_selected_prefix_address >>
  disch_then (drule_at (Pat `sym_frame_inv_own _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `inst.inst_opcode = MLOAD`)) >>
  disch_then (drule_at (Pat `inst.inst_operands = [arg]`)) >>
  disch_then (drule_at (Pat `emit_input_plan _ _ _ _ = _`)) >>
  disch_then (drule_at (Pat `reorder_plan _ _ _ = _`)) >>
  disch_then (drule_at (Pat `asm_block_at prog ast.as_pc (execute_plan _ ops)`)) >>
  `ops = iops ++ rops ++ (SOEmit "MLOAD" :: (popops ++ optops))` by simp[APPEND_ASSOC] >>
  disch_then (drule_at (Pat `ops = iops ++ rops ++ _`)) >>
  disch_then (qspecl_then [`spill_base`, `r`, `final`] mp_tac) >>
  (impl_tac >-
    (qpat_assum `!op at. _ ==> operand_val _ _ _ = _` (qspec_then `arg` mp_tac) >>
     gvs[codegen_ready_fn_def, APPEND_ASSOC])) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`addr`, `mid`, `smid`] strip_assume_tac)) o
    SIMP_RULE bool_ss [LET_THM]) >>
  qpat_assum `ops = (iops ++ rops) ++ SOEmit "MLOAD" :: _` (fn eq =>
    qpat_assum `asm_block_at prog ast.as_pc (execute_plan _ ops)`
      (mp_tac o REWRITE_RULE [eq])) >>
  disch_then (strip_assume_tac o MATCH_MP execute_plan_mload_middle_at) >>
  qexistsl [`out`, `arg`, `addr`, `final`,
    `iops`, `prepared`, `rops`, `arranged`, `emitted`, `popped`, `tail`, `popops`, `optops`, `ops`,
    `execute_plan cplan.cp_initial_fmp (iops ++ rops)`,
    `execute_plan cplan.cp_initial_fmp (popops ++ optops)`, `mid`, `smid`] >>
  qpat_x_assum `bb.bb_label = s.vs_current_bb` kall_tac >>
  gvs[APPEND_ASSOC]
QED

Finalise decode_mload_active_own_pre_read_aligned
