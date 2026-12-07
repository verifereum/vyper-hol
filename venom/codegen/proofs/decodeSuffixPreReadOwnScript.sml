(* Paired preparation of the selected user read; the read itself is not stepped. *)
Theory decodeSuffixPreReadOwn
Ancestors
  decodeSuffixPreReadAlignedOwn fnFrameSymbolicPrefix

Theorem decode_mload_active_own_pre_read:
  active_frame_symbolic_plan_own lo env own rp unit cplan prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  active_inst fn inst s /\ inst.inst_opcode = MLOAD /\
  (?v. step_inst_base inst s = OK v) /\
  code_labels_agree prog lo /\ asm_static_wf prog ==>
  ?out arg addr bb lv dfg (cfg:cfg_analysis) k ps final iops prepared rops arranged
    emitted popped tail popops optops chunk pre post mid smid spill_base.
    inst.inst_outputs = [out] /\ compute_operands inst = [arg] /\
    eval_operand arg s = SOME addr /\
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
  pure_rewrite_tac[active_frame_symbolic_plan_own_def] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`fi`, `region`, `lv`, `dfg`, `cfg`, `ch`, `growth`,
      `spill_base`, `lbl_ctr`, `fn_ops`, `ps_end`, `bb`, `ps_l`, `h`,
      `promised`, `ps_dfs`, `block_ops`, `ps_dfs_after`, `ps_after`,
      `prefix_ops`, `rest_ops`, `k`, `ps`, `pc0`, `pc_ret`] (CONJUNCTS_THEN assume_tac))
    (map_every assume_tac o CONJUNCTS)) >>
  drule_all decode_mload_active_own_pre_read_aligned >>
  disch_then (qx_choosel_then [`out`, `arg`, `addr`, `final`, `iops`, `prepared`,
    `rops`, `arranged`, `emitted`, `popped`, `tail`, `popops`, `optops`, `chunk`,
    `pre`, `post`, `mid`, `smid`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`out`, `arg`, `addr`, `bb`, `lv`, `dfg`, `cfg`, `k`, `ps`,
    `final`, `iops`, `prepared`, `rops`, `arranged`, `emitted`, `popped`, `tail`,
    `popops`, `optops`, `chunk`, `pre`, `post`, `mid`, `smid`, `spill_base`] >>
  simp[]
QED
