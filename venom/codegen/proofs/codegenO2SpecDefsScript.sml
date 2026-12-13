Theory codegenO2SpecDefs
Ancestors
  codegenSymO2Mode codegenSymRel fnBlockBodySteps fnFramePrefixDriver
  fnFramePrefixEntry fnFramePrefix fnFramePrefixStack
  fnFrameSymbolicPrefix fnSimSpec fnStaticAbortBoundary
  fnStaticAbortSpec symBlockBody symFnSimSpec symPlannerScratch
  symPostfixSim

Definition sym_frame_inv_own_at_def:
  sym_frame_inv_own_at lvl lo p env own ctx cp fn ret srest labs0 ps cs ss <=>
    asm_sym_rel_own_at lvl lo p env own cs ss /\
    sym_kinds_ok_at lvl cp fn ret srest ps ss /\
    (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
         FLOOKUP ss.sym_mem_labels b = FLOOKUP labs0 b) /\
    (fn_has_retpc fn ==> MEM (AsmLabel ret) p)
End

Theorem sym_frame_inv_own_at_o1[simp]:
  sym_frame_inv_own_at ShapeO1 = sym_frame_inv_own
Proof
  simp[FUN_EQ_THM, sym_frame_inv_own_at_def, sym_frame_inv_own_def]
QED

Definition body_inv_reloc_at_def:
  body_inv_reloc_at lvl rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as Inv
      ra pc_ret rest mem0 <=>
    ctx = unit.cu_context /\
    code_labels_agree_at lvl prog lo /\
    o2pc = pc_map_at lvl prog lo /\
    generate_context_plan ctx = SOME cpl /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at lvl unit /\
    i < LENGTH ctx.ctx_functions /\
    EL i ctx.ctx_functions = fn /\ EL i cpl.cp_regions = r /\
    MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
    (!f inst callee_name args callee.
       MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
       MEM inst (fn_insts f) /\
       inst.inst_opcode = INVOKE /\
       inst.inst_operands = Label callee_name :: args /\
       lookup_function callee_name ctx.ctx_functions = SOME callee ==>
       fn_has_retpc callee) /\
    (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
    codegen_context_obligations Inv ctx cpl /\
    reachability_closed Inv ctx /\
    (!inst. active_inst fn inst vs ==> Inv ctx fn inst vs) /\
    liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
    cfg = cfg_analyze fn /\
    ch = cleanup_caller_height (LENGTH ctx.ctx_functions) ctx
           (fcg_analyze ctx) fn.fn_name /\
    growth = cleanup_growth_table ctx (fcg_analyze ctx) /\
    spill_base = r.sr_spill_base /\
    generate_fn_plan_with_cleanup_analyzed liveness dfg cfg ch growth fn
      spill_base lbl_ctr = SOME (fn_ops, ps_end) /\
    fn_ops = r.sr_plan /\
    ps_end.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\
    fn_reachable fn bb.bb_label /\
    lineage_state liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr)
      bb.bb_label ps_l /\
    dfs_block_state liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr)
      bb.bb_label ps_dfs /\
    generate_block_plan liveness dfg cfg fn bb ps_dfs =
      SOME (block_ops, ps_dfs_after) /\
    generate_block_plan liveness dfg cfg fn bb
      (ps_l with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>) =
      SOME (block_ops, ps_after) /\
    ps_after.ps_alloc = ps_dfs_after.ps_alloc /\
    ps_after.ps_spilled = ps_dfs_after.ps_spilled /\
    (?prefixL prefixD core.
       ps_after.ps_stack = prefixL ++ core /\
       ps_dfs_after.ps_stack = prefixD ++ core /\
       (!v. MEM v (live_vars_at liveness bb.bb_label
                     (LENGTH bb.bb_instructions)) ==>
          ~MEM (Var v) prefixL /\ ~MEM (Var v) prefixD)) /\
    block_plan_state liveness dfg cfg fn bb
      (ps_l with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>)
      k ps /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions)
      (k - LENGTH (get_params bb.bb_instructions))
      (DROP (k - LENGTH (get_params bb.bb_instructions)) (non_param_insts bb))
      ps = SOME (rest_ops, ps_after) /\
    block_ops = SOLabel bb.bb_label :: prefix_ops ++ rest_ops /\
    phi_prefix_length bb.bb_instructions <= k /\
    (!i j. revert_forward_pair bb i j ==> k <= i \/ j < k) /\
    vs.vs_inst_idx = k /\
    asm_block_at prog pc0 (execute_plan cpl.cp_initial_fmp block_ops) /\
    as.as_pc = pc0 + LENGTH (execute_plan cpl.cp_initial_fmp
                                 (SOLabel bb.bb_label :: prefix_ops)) /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps vs as /\
    (!at. MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled ==>
       operand_val (frame_view fn ra vs) lo at =
       operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
    (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret)
End

Theorem body_inv_reloc_at_o1[simp]:
  body_inv_reloc_at ShapeO1 = body_inv_reloc
Proof
  simp[FUN_EQ_THM, body_inv_reloc_at_def, body_inv_reloc_def]
QED

Definition body_plan_inv_reloc_at_def:
  body_plan_inv_reloc_at lvl rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as
      ra pc_ret rest mem0 <=>
    ctx = unit.cu_context /\
    code_labels_agree_at lvl prog lo /\
    o2pc = pc_map_at lvl prog lo /\
    generate_context_plan ctx = SOME cpl /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at lvl unit /\
    i < LENGTH ctx.ctx_functions /\
    EL i ctx.ctx_functions = fn /\ EL i cpl.cp_regions = r /\
    MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
    (!f inst callee_name args callee.
       MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
       MEM inst (fn_insts f) /\
       inst.inst_opcode = INVOKE /\
       inst.inst_operands = Label callee_name :: args /\
       lookup_function callee_name ctx.ctx_functions = SOME callee ==>
       fn_has_retpc callee) /\
    (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
    codegen_context_obligations (\_ _ _ _. F) ctx cpl /\
    liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
    cfg = cfg_analyze fn /\
    ch = cleanup_caller_height (LENGTH ctx.ctx_functions) ctx
           (fcg_analyze ctx) fn.fn_name /\
    growth = cleanup_growth_table ctx (fcg_analyze ctx) /\
    spill_base = r.sr_spill_base /\
    generate_fn_plan_with_cleanup_analyzed liveness dfg cfg ch growth fn
      spill_base lbl_ctr = SOME (fn_ops, ps_end) /\
    fn_ops = r.sr_plan /\
    ps_end.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\
    fn_reachable fn bb.bb_label /\
    lineage_state liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr)
      bb.bb_label ps_l /\
    dfs_block_state liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr)
      bb.bb_label ps_dfs /\
    generate_block_plan liveness dfg cfg fn bb ps_dfs =
      SOME (block_ops, ps_dfs_after) /\
    generate_block_plan liveness dfg cfg fn bb
      (ps_l with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>) =
      SOME (block_ops, ps_after) /\
    ps_after.ps_alloc = ps_dfs_after.ps_alloc /\
    ps_after.ps_spilled = ps_dfs_after.ps_spilled /\
    (?prefixL prefixD core.
       ps_after.ps_stack = prefixL ++ core /\
       ps_dfs_after.ps_stack = prefixD ++ core /\
       (!v. MEM v (live_vars_at liveness bb.bb_label
                     (LENGTH bb.bb_instructions)) ==>
          ~MEM (Var v) prefixL /\ ~MEM (Var v) prefixD)) /\
    block_plan_state liveness dfg cfg fn bb
      (ps_l with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>)
      k ps /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions)
      (k - LENGTH (get_params bb.bb_instructions))
      (DROP (k - LENGTH (get_params bb.bb_instructions)) (non_param_insts bb))
      ps = SOME (rest_ops, ps_after) /\
    block_ops = SOLabel bb.bb_label :: prefix_ops ++ rest_ops /\
    phi_prefix_length bb.bb_instructions <= k /\
    (!i j. revert_forward_pair bb i j ==> k <= i \/ j < k) /\
    vs.vs_inst_idx = k /\
    asm_block_at prog pc0 (execute_plan cpl.cp_initial_fmp block_ops) /\
    as.as_pc = pc0 + LENGTH (execute_plan cpl.cp_initial_fmp
                                 (SOLabel bb.bb_label :: prefix_ops)) /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps vs as /\
    (!at. MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled ==>
       operand_val (frame_view fn ra vs) lo at =
       operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
    (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret)
End

Theorem body_plan_inv_reloc_at_o1[simp]:
  body_plan_inv_reloc_at ShapeO1 = body_plan_inv_reloc
Proof
  simp[FUN_EQ_THM, body_plan_inv_reloc_at_def, body_plan_inv_reloc_def]
QED

Definition active_frame_plan_reloc_at_def:
  active_frame_plan_reloc_at lvl lo rpolicy unit cpl prog fn s a ra rest mem0 <=>
    ?i r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
     bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
     rest_ops k ps pc0 pc_ret.
      body_plan_inv_reloc_at lvl rpolicy unit cpl prog unit.cu_context
        lo (pc_map_at lvl prog lo)
        i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
        bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
        rest_ops k ps pc0 s a ra pc_ret rest mem0
End

Theorem active_frame_plan_reloc_at_o1[simp]:
  active_frame_plan_reloc_at ShapeO1 = active_frame_plan_reloc
Proof
  simp[FUN_EQ_THM, active_frame_plan_reloc_at_def, active_frame_plan_reloc_def]
QED

Definition entry_frame_plan_reloc_at_def:
  entry_frame_plan_reloc_at lvl lo rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0 <=>
    generate_context_plan unit.cu_context = SOME cpl /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at lvl unit /\
    codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl /\
    (!l. FLOOKUP entry.vs_labels l =
      OPTION_MAP n2w (FLOOKUP lo l)) /\
    LENGTH (get_params (HD fn.fn_blocks).bb_instructions) < dimword (:256) /\
    fn_entry_state_rel cpl fn entry ast ra rest /\ mem0 = ast.as_memory /\
    (fn_has_retpc fn ==> FLOOKUP (pc_map_at lvl prog lo) (w2n ra) = SOME pc_ret) /\
    (?i r. i < LENGTH unit.cu_context.ctx_functions /\
      EL i unit.cu_context.ctx_functions = fn /\ EL i cpl.cp_regions = r /\
      MEM fn.fn_name (fcg_analyze unit.cu_context).fcg_reachable /\
      asm_block_at prog ast.as_pc (execute_plan cpl.cp_initial_fmp r.sr_plan)) /\
    (?k. k <= LENGTH (get_params (HD fn.fn_blocks).bb_instructions) /\
      s = entry_bind_pairs
        (entry_param_pairs entry (TAKE k (get_params (HD fn.fn_blocks).bb_instructions)))
        entry with vs_inst_idx := k)
End

Theorem entry_frame_plan_reloc_at_o1[simp]:
  entry_frame_plan_reloc_at ShapeO1 = entry_frame_plan_reloc
Proof
  simp[FUN_EQ_THM, entry_frame_plan_reloc_at_def, entry_frame_plan_reloc_def]
QED

Inductive frame_stack_plan_reloc_at:
[~entry:]
  (!lvl lo rpolicy unit cpl prog vs0 es0 root others lbl.
    unit.cu_context.ctx_functions = root :: others /\
    fn_entry_label root = SOME lbl /\
    fn_entry_state_rel cpl root
      (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>)
      (entry_asm_state vs0 es0) 0w [] ==>
    frame_stack_plan_reloc_at lvl lo rpolicy unit cpl prog vs0 es0 [] root
      (entry_asm_state vs0 es0) 0w [] (entry_asm_state vs0 es0).as_memory)
[~call:]
  (!lvl lo rpolicy unit cpl prog vs0 es0 stk fn caller_entry
    i r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 vs ast ra pc_ret rest mem0
    f inst nm arg_ops callee args cvs ops ps' rest'
    iops prepared rops arranged ret_lbl ret_off call_post mid saved cas pc.
    frame_stack_plan_reloc_at lvl lo rpolicy unit cpl prog vs0 es0 stk fn caller_entry
      ra rest mem0 /\
    body_plan_inv_reloc_at lvl rpolicy unit cpl prog unit.cu_context
      lo (pc_map_at lvl prog lo)
      i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
      bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
      rest_ops k ps pc0 vs ast ra pc_ret rest mem0 /\
    f.cf_fn = fn /\ f.cf_inst = inst /\ f.cf_state = vs /\
    k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
    inst.inst_opcode = INVOKE /\ inst.inst_operands = Label nm :: arg_ops /\
    lookup_function nm unit.cu_context.ctx_functions = SOME callee /\
    eval_operands arg_ops vs = SOME args /\ setup_callee callee args vs = SOME cvs /\
    (vs.vs_call_ctx, vs.vs_tx_ctx, vs.vs_block_ctx, vs.vs_code, vs.vs_prev_hashes) =
      (vs0.vs_call_ctx, vs0.vs_tx_ctx, vs0.vs_block_ctx,
       vs0.vs_code, vs0.vs_prev_hashes) /\
    generate_inst_plan liveness dfg cfg fn inst
      (live_vars_at liveness bb.bb_label (k + 1)) (bb_is_halting bb)
      (k + 1 < LENGTH bb.bb_instructions /\
       is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
      bb.bb_label ps = SOME (ops, ps') /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions) (SUC k - LENGTH (get_params bb.bb_instructions))
      (DROP (SUC k - LENGTH (get_params bb.bb_instructions)) (non_param_insts bb))
      ps' = SOME (rest', ps_after) /\ rest_ops = ops ++ rest' /\
    emit_input_plan INVOKE (compute_operands inst)
      (live_vars_at liveness bb.bb_label (k + 1)) ps = (iops, prepared) /\
    reorder_plan dfg (compute_operands inst) prepared = (rops, arranged) /\
    ops = iops ++ rops ++
      [SOPushLabel ret_lbl; SOPushLabel nm; SOEmit "JUMP"; SOLabel ret_lbl] ++ call_post /\
    fn_frame_inv unit.cu_context cpl lo
      fn ra rest mem0 arranged vs mid /\
    plan_state_residual_wf_marked spill_base (compute_operands inst)
      (LENGTH (compute_operands inst)) arranged /\
    arranged.ps_stack = stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack ++
      compute_operands inst /\
    mid.as_stack = REVERSE args ++ saved ++ rest /\
    LENGTH args = LENGTH (compute_operands inst) /\
    r.sr_spill_base <= arranged.ps_alloc.sa_spill_base /\
    arranged.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    asm_steps lo (pc_map_at lvl prog lo)
      prog (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ast = AsmOK mid /\
    asm_block_at prog mid.as_pc (execute_plan cpl.cp_initial_fmp
      ([SOPushLabel ret_lbl; SOPushLabel nm; SOEmit "JUMP"; SOLabel ret_lbl] ++ call_post)) /\
    asm_steps lo (pc_map_at lvl prog lo)
      prog 3 mid = AsmOK cas /\
    cas = mid with <| as_stack := n2w ret_off :: mid.as_stack; as_pc := pc |> /\
    fn_entry_state_rel cpl callee cvs cas (n2w ret_off) (saved ++ rest) /\
    FLOOKUP (pc_map_at lvl prog lo) (w2n ((n2w ret_off):bytes32)) =
      SOME (ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops)) + 3) ==>
    frame_stack_plan_reloc_at lvl lo rpolicy unit cpl prog vs0 es0 (f::stk) callee cas
      (n2w ret_off) (saved ++ rest) cas.as_memory)
End

Theorem frame_stack_plan_reloc_at_o1[simp]:
  frame_stack_plan_reloc_at ShapeO1 = frame_stack_plan_reloc
Proof
  simp[FUN_EQ_THM] >>
  qsuff_tac
    `(!lvl a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12. frame_stack_plan_reloc_at lvl a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ==>
        lvl = ShapeO1 ==> frame_stack_plan_reloc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) /\
     (!a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12. frame_stack_plan_reloc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ==>
        frame_stack_plan_reloc_at ShapeO1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)`
  >- (strip_tac >> rpt gen_tac >> eq_tac >> strip_tac >>
      first_x_assum irule >> simp[]) >>
  conj_tac
  >- (ho_match_mp_tac frame_stack_plan_reloc_at_ind >> conj_tac >>
      rpt gen_tac >> strip_tac >> disch_then SUBST_ALL_TAC >>
      rule_assum_tac (PURE_REWRITE_RULE [body_plan_inv_reloc_at_o1, pc_map_at_o1,
          sym_frame_inv_own_at_o1, sym_steps_mode_at_o1, asm_sym_rel_own_at_o1,
          op_kind_ok_at_o1, REFL_CLAUSE, IMP_CLAUSES])
      >- (irule frame_stack_plan_reloc_entry >> simp[]) >>
      irule frame_stack_plan_reloc_call >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      goal_assum (drule_at (Pat `body_plan_inv_reloc`)) >>
      rpt (goal_assum (drule_at Any)) >> simp[]) >>
  ho_match_mp_tac frame_stack_plan_reloc_ind >> conj_tac
  >- (rpt strip_tac >> irule frame_stack_plan_reloc_at_entry >> simp[]) >>
  rpt gen_tac >> strip_tac >> irule frame_stack_plan_reloc_at_call >>
  PURE_REWRITE_TAC [body_plan_inv_reloc_at_o1, pc_map_at_o1,
    sym_frame_inv_own_at_o1, sym_steps_mode_at_o1, asm_sym_rel_own_at_o1,
    op_kind_ok_at_o1] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  goal_assum (drule_at (Pat `body_plan_inv_reloc`)) >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED

Definition normal_frame_plan_reloc_at_def:
  normal_frame_plan_reloc_at lvl lo rpolicy unit cpl prog vs0 es0
    (JointConfig stk PG G tn fn inst s oms om hs h) ast <=>
  ?saved ra rest mem0.
    frame_stack_plan_reloc_at lvl lo rpolicy unit cpl prog vs0 es0 stk fn saved ra rest mem0 /\
    (active_frame_plan_reloc_at lvl lo rpolicy unit cpl prog fn s ast ra rest mem0 \/
     ?entry pc_ret.
       entry_frame_plan_reloc_at lvl lo rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0)
End

Theorem normal_frame_plan_reloc_at_o1[simp]:
  normal_frame_plan_reloc_at ShapeO1 = normal_frame_plan_reloc
Proof
  simp[FUN_EQ_THM] >> rpt gen_tac >>
  rename1 `normal_frame_plan_reloc_at ShapeO1 _ _ _ _ _ _ _  q _` >> Cases_on `q` >>
  simp[ normal_frame_plan_reloc_at_def, normal_frame_plan_reloc_def]
QED

Definition active_frame_symbolic_plan_own_at_def:
  active_frame_symbolic_plan_own_at lvl lo env own rpolicy unit cpl prog fn s a ra rest mem0 ret srest labs0 ss <=>
    ?i r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
     bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
     rest_ops k ps pc0 pc_ret.
      body_plan_inv_reloc_at lvl rpolicy unit cpl prog unit.cu_context
        lo (pc_map_at lvl prog lo)
        i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
        bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
        rest_ops k ps pc0 s a ra pc_ret rest mem0 /\
      sym_frame_inv_own_at lvl lo prog env own unit.cu_context cpl fn ret srest labs0 ps a ss
End

Theorem active_frame_symbolic_plan_own_at_o1[simp]:
  active_frame_symbolic_plan_own_at ShapeO1 = active_frame_symbolic_plan_own
Proof
  simp[FUN_EQ_THM, active_frame_symbolic_plan_own_at_def, active_frame_symbolic_plan_own_def]
QED

Definition entry_frame_symbolic_plan_own_at_def:
  entry_frame_symbolic_plan_own_at lvl lo env own rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0
    ret srest labs0 ss <=>
  entry_frame_plan_reloc_at lvl lo rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0 /\
  asm_sym_rel_own_at lvl lo prog env own ast ss /\
  ss.sym_stack = (if fn_has_retpc fn then [Lab ret 0] else []) ++
    MAP Val (REVERSE entry.vs_params) ++ srest /\
  labs0 = ss.sym_mem_labels /\
  (!b. b IN FDOM ss.sym_mem_labels ==> context_spill_byte cpl b) /\
  (fn_has_retpc fn ==> MEM (AsmLabel ret) prog)
End

Theorem entry_frame_symbolic_plan_own_at_o1[simp]:
  entry_frame_symbolic_plan_own_at ShapeO1 = entry_frame_symbolic_plan_own
Proof
  simp[FUN_EQ_THM, entry_frame_symbolic_plan_own_at_def, entry_frame_symbolic_plan_own_def]
QED

Definition focus_s7_symbolic_context_own_at_def:
  focus_s7_symbolic_context_own_at lvl allow_own unit prog <=>
    label_flow_mode_at lvl allow_own unit.cu_context /\ sym_unit_static_ok_at lvl unit /\
    asm_static_wf_at lvl prog
End

Theorem focus_s7_symbolic_context_own_at_o1[simp]:
  focus_s7_symbolic_context_own_at ShapeO1 = focus_s7_symbolic_context_own
Proof
  simp[FUN_EQ_THM, focus_s7_symbolic_context_own_at_def, focus_s7_symbolic_context_own_def]
QED

Inductive frame_stack_symbolic_plan_own_at:
[~entry:]
  (!lvl allow_own lo env own rpolicy unit cpl prog vs0 es0 root others lbl.
    codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
    (entry_asm_state vs0 es0).as_code = own /\
    unit.cu_context.ctx_functions = root :: others /\
    unit.cu_context.ctx_entry = SOME root.fn_name /\
    fn_entry_label root = SOME lbl /\
    fn_entry_state_rel cpl root
      (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>)
      (entry_asm_state vs0 es0) 0w [] ==>
    frame_stack_symbolic_plan_own_at lvl allow_own lo env own rpolicy unit cpl prog vs0 es0 [] root
      (entry_asm_state vs0 es0) 0w [] (entry_asm_state vs0 es0).as_memory
      (sym_init (entry_asm_state vs0 es0)) "" [] FEMPTY)
[~call:]
  (!lvl allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn caller_entry
    i r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 vs ast ra pc_ret rest mem0
    f inst nm arg_ops callee args cvs ops ps' rest'
    iops prepared rops arranged ret_lbl ret_off call_post mid saved cas pc
    sentry ret srest labs0 ss sms scas saved_sym.
    frame_stack_symbolic_plan_own_at lvl allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn caller_entry
      ra rest mem0 sentry ret srest labs0 /\
    body_plan_inv_reloc_at lvl rpolicy unit cpl prog unit.cu_context
      lo (pc_map_at lvl prog lo)
      i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
      bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
      rest_ops k ps pc0 vs ast ra pc_ret rest mem0 /\
    f.cf_fn = fn /\ f.cf_inst = inst /\ f.cf_state = vs /\
    k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
    inst.inst_opcode = INVOKE /\ inst.inst_operands = Label nm :: arg_ops /\
    lookup_function nm unit.cu_context.ctx_functions = SOME callee /\
    eval_operands arg_ops vs = SOME args /\ setup_callee callee args vs = SOME cvs /\
    (vs.vs_call_ctx, vs.vs_tx_ctx, vs.vs_block_ctx, vs.vs_code, vs.vs_prev_hashes) =
      (vs0.vs_call_ctx, vs0.vs_tx_ctx, vs0.vs_block_ctx,
       vs0.vs_code, vs0.vs_prev_hashes) /\
    generate_inst_plan liveness dfg cfg fn inst
      (live_vars_at liveness bb.bb_label (k + 1)) (bb_is_halting bb)
      (k + 1 < LENGTH bb.bb_instructions /\
       is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
      bb.bb_label ps = SOME (ops, ps') /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions) (SUC k - LENGTH (get_params bb.bb_instructions))
      (DROP (SUC k - LENGTH (get_params bb.bb_instructions)) (non_param_insts bb))
      ps' = SOME (rest', ps_after) /\ rest_ops = ops ++ rest' /\
    emit_input_plan INVOKE (compute_operands inst)
      (live_vars_at liveness bb.bb_label (k + 1)) ps = (iops, prepared) /\
    reorder_plan dfg (compute_operands inst) prepared = (rops, arranged) /\
    ops = iops ++ rops ++
      [SOPushLabel ret_lbl; SOPushLabel nm; SOEmit "JUMP"; SOLabel ret_lbl] ++ call_post /\
    fn_frame_inv unit.cu_context cpl lo
      fn ra rest mem0 arranged vs mid /\
    plan_state_residual_wf_marked spill_base (compute_operands inst)
      (LENGTH (compute_operands inst)) arranged /\
    arranged.ps_stack = stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack ++
      compute_operands inst /\
    mid.as_stack = REVERSE args ++ saved ++ rest /\
    LENGTH args = LENGTH (compute_operands inst) /\
    r.sr_spill_base <= arranged.ps_alloc.sa_spill_base /\
    arranged.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    asm_steps lo (pc_map_at lvl prog lo)
      prog (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ast = AsmOK mid /\
    asm_block_at prog mid.as_pc (execute_plan cpl.cp_initial_fmp
      ([SOPushLabel ret_lbl; SOPushLabel nm; SOEmit "JUMP"; SOLabel ret_lbl] ++ call_post)) /\
    asm_steps lo (pc_map_at lvl prog lo)
      prog 3 mid = AsmOK cas /\
    cas = mid with <| as_stack := n2w ret_off :: mid.as_stack; as_pc := pc |> /\
    fn_entry_state_rel cpl callee cvs cas (n2w ret_off) (saved ++ rest) /\
    FLOOKUP (pc_map_at lvl prog lo) (w2n ((n2w ret_off):bytes32)) =
      SOME (ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops)) + 3) /\
    sym_frame_inv_own_at lvl lo prog env own unit.cu_context cpl fn ret srest labs0 ps ast ss /\
    sym_frame_inv_own_at lvl lo prog env own unit.cu_context cpl fn ret srest labs0 arranged mid sms /\
    sym_steps_mode_at lvl allow_own prog env own (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ss = SymOK sms /\
    sym_steps_mode_at lvl allow_own prog env own 3 sms = SymOK scas /\
    asm_sym_rel_own_at lvl lo prog env own cas scas /\
    scas.sym_stack = [Lab ret_lbl 0] ++ MAP Val (REVERSE args) ++ saved_sym ++ srest /\
    LIST_REL (op_kind_ok_at lvl fn ret)
      (REVERSE (stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack)) saved_sym /\
    scas.sym_mem_labels = sms.sym_mem_labels /\
    (!b. b IN FDOM scas.sym_mem_labels ==> context_spill_byte cpl b) /\
    MEM (AsmLabel ret_lbl) prog ==>
    frame_stack_symbolic_plan_own_at lvl allow_own lo env own rpolicy unit cpl prog vs0 es0 (f::stk) callee cas
      (n2w ret_off) (saved ++ rest) cas.as_memory
      scas ret_lbl (saved_sym ++ srest) scas.sym_mem_labels)
End

Theorem frame_stack_symbolic_plan_own_at_o1[simp]:
  frame_stack_symbolic_plan_own_at ShapeO1 = frame_stack_symbolic_plan_own
Proof
  simp[FUN_EQ_THM] >>
  qsuff_tac
    `(!lvl a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19. frame_stack_symbolic_plan_own_at lvl a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 ==>
        lvl = ShapeO1 ==> frame_stack_symbolic_plan_own a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19) /\
     (!a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19. frame_stack_symbolic_plan_own a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 ==>
        frame_stack_symbolic_plan_own_at ShapeO1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19)`
  >- (strip_tac >> rpt gen_tac >> eq_tac >> strip_tac >>
      first_x_assum irule >> simp[]) >>
  conj_tac
  >- (ho_match_mp_tac frame_stack_symbolic_plan_own_at_ind >> conj_tac >>
      rpt gen_tac >> strip_tac >> disch_then SUBST_ALL_TAC >>
      rule_assum_tac (PURE_REWRITE_RULE [body_plan_inv_reloc_at_o1, pc_map_at_o1,
          sym_frame_inv_own_at_o1, sym_steps_mode_at_o1, asm_sym_rel_own_at_o1,
          op_kind_ok_at_o1, REFL_CLAUSE, IMP_CLAUSES])
      >- (irule frame_stack_symbolic_plan_own_entry >> simp[]) >>
      irule frame_stack_symbolic_plan_own_call >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      goal_assum (drule_at (Pat `body_plan_inv_reloc`)) >>
      rpt (goal_assum (drule_at Any)) >> simp[]) >>
  ho_match_mp_tac frame_stack_symbolic_plan_own_ind >> conj_tac
  >- (rpt strip_tac >> irule frame_stack_symbolic_plan_own_at_entry >> simp[]) >>
  rpt gen_tac >> strip_tac >> irule frame_stack_symbolic_plan_own_at_call >>
  PURE_REWRITE_TAC [body_plan_inv_reloc_at_o1, pc_map_at_o1,
    sym_frame_inv_own_at_o1, sym_steps_mode_at_o1, asm_sym_rel_own_at_o1,
    op_kind_ok_at_o1] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  goal_assum (drule_at (Pat `body_plan_inv_reloc`)) >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED

Definition normal_frame_symbolic_plan_own_at_def:
  normal_frame_symbolic_plan_own_at lvl allow_own lo env own rpolicy unit cpl prog vs0 es0
    (JointConfig stk PG G tn fn inst s oms om hs h) ast ss <=>
  ?saved ra rest mem0 sentry ret srest labs0.
    frame_stack_symbolic_plan_own_at lvl allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
      ra rest mem0 sentry ret srest labs0 /\
    (active_frame_symbolic_plan_own_at lvl lo env own rpolicy unit cpl prog fn s ast ra rest mem0
       ret srest labs0 ss \/
     ?entry pc_ret.
       entry_frame_symbolic_plan_own_at lvl lo env own rpolicy unit cpl prog fn entry s ast
         ra pc_ret rest mem0 ret srest labs0 ss)
End

Theorem normal_frame_symbolic_plan_own_at_o1[simp]:
  normal_frame_symbolic_plan_own_at ShapeO1 = normal_frame_symbolic_plan_own
Proof
  simp[FUN_EQ_THM] >> rpt gen_tac >>
  rename1 `normal_frame_symbolic_plan_own_at ShapeO1 _ _ _ _ _ _ _ _ _ _  q _ _` >> Cases_on `q` >>
  simp[ normal_frame_symbolic_plan_own_at_def, normal_frame_symbolic_plan_own_def]
QED

Definition gen_fn_frame_sim_at_reloc_at_def:
  gen_fn_frame_sim_at_reloc_at lvl safe q fuel <=>
    !rpolicy unit cp prog ctx lo o2pc i fn r liveness dfg cfg ch growth
     spill_base lbl_ctr fn_ops ps_end bb pred ps ps_dfs block_ops ps_dfs_after
     vs as Inv ra pc_ret rest mem0.
      ctx = unit.cu_context /\
      code_labels_agree_at lvl prog lo /\
      o2pc = pc_map_at lvl prog lo /\
      generate_context_plan ctx = SOME cp /\
      codegen_assembly rpolicy unit = SOME prog /\
      unit_shape_ok_at lvl unit /\
      i < LENGTH ctx.ctx_functions /\
      EL i ctx.ctx_functions = fn /\ EL i cp.cp_regions = r /\
      MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
      (!f inst callee_name args callee.
         MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
         MEM inst (fn_insts f) /\
         inst.inst_opcode = INVOKE /\
         inst.inst_operands = Label callee_name :: args /\
         lookup_function callee_name ctx.ctx_functions = SOME callee ==>
         fn_has_retpc callee) /\
      (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
      codegen_context_obligations Inv ctx cp /\
      reachability_closed Inv ctx /\ fn_entry_inv Inv ctx fn vs /\
      liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
      cfg = cfg_analyze fn /\
      ch = cleanup_caller_height (LENGTH ctx.ctx_functions) ctx
             (fcg_analyze ctx) fn.fn_name /\
      growth = cleanup_growth_table ctx (fcg_analyze ctx) /\
      spill_base = r.sr_spill_base /\
      generate_fn_plan_with_cleanup_analyzed liveness dfg cfg ch growth fn
        spill_base lbl_ctr = SOME (fn_ops, ps_end) /\
      fn_ops = r.sr_plan /\
      ps_end.ps_alloc.sa_next_offset <= r.sr_spill_end /\
      lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\
      bb <> HD fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
      lineage_entry liveness dfg cfg fn
        (init_cleanup_plan_state ch growth spill_base lbl_ctr)
        pred bb.bb_label ps /\
      vs.vs_prev_bb = SOME pred /\
      dfs_block_state liveness dfg cfg fn
        (init_cleanup_plan_state ch growth spill_base lbl_ctr)
        vs.vs_current_bb ps_dfs /\
      generate_block_plan liveness dfg cfg fn bb ps_dfs =
        SOME (block_ops, ps_dfs_after) /\
      asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp block_ops) /\
      fn_frame_inv ctx cp lo fn ra rest mem0 ps vs as /\
      (!at. MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled ==>
         operand_val (frame_view fn ra vs) lo at =
         operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
      (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret) /\
      (safe ==> !f inst s. Inv ctx f inst s ==> inst_create_size_ok inst s)
      ==>
      (!vs'. run_blocks fuel ctx fn vs = Halt vs' ==>
         ?n as'. cost_le (OPTION_MAP (\F. F unit cp prog) q) n /\
                 (safe ==> create_safe_prefix lo o2pc prog n as) /\
                 asm_steps lo o2pc prog n as = AsmHalt as' /\
                 venom_asm_terminal_rel vs' as') /\
      (!a vs'. run_blocks fuel ctx fn vs = Abort a vs' ==>
         ?n as'. cost_le (OPTION_MAP (\F. F unit cp prog) q) n /\
                 (safe ==> create_safe_prefix lo o2pc prog n as) /\
                 ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
                  (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
                 venom_asm_terminal_rel vs' as') /\
      (!ret vs'. run_blocks fuel ctx fn vs = IntRet ret vs' ==>
         ?n as'. cost_le (OPTION_MAP (\F. F unit cp prog) q) n /\
                 (safe ==> create_safe_prefix lo o2pc prog n as) /\
                 asm_steps lo o2pc prog n as = AsmOK as' /\
                 as'.as_pc = pc_ret /\
                 as'.as_stack = REVERSE ret.iret_values ++ rest /\
                 context_memory_rel cp vs'.vs_memory as'.as_memory /\
                 (!b. context_spill_byte cp b /\
                      ~closure_spill_byte ctx cp fn.fn_name b ==>
                      read_byte b as'.as_memory = read_byte b mem0) /\
                 shared_state_rel vs' as')
End

Theorem gen_fn_frame_sim_at_reloc_at_o1[simp]:
  gen_fn_frame_sim_at_reloc_at ShapeO1 = gen_fn_frame_sim_at_reloc
Proof
  simp[FUN_EQ_THM, gen_fn_frame_sim_at_reloc_at_def, gen_fn_frame_sim_at_reloc_def]
QED

Definition gen_fn_frame_sim_at_simple_reloc_at_def:
  gen_fn_frame_sim_at_simple_reloc_at lvl fuel <=> gen_fn_frame_sim_at_reloc_at lvl F NONE fuel
End

Theorem gen_fn_frame_sim_at_simple_reloc_at_o1[simp]:
  gen_fn_frame_sim_at_simple_reloc_at ShapeO1 = gen_fn_frame_sim_at_simple_reloc
Proof
  simp[FUN_EQ_THM, gen_fn_frame_sim_at_simple_reloc_at_def, gen_fn_frame_sim_at_simple_reloc_def]
QED

Definition gen_fn_sim_at_reloc_at_def:
  gen_fn_sim_at_reloc_at lvl safe q fuel <=>
    !rpolicy unit cp prog ctx lo o2pc i r fn vs as Inv ra pc_ret rest.
      ctx = unit.cu_context /\
      code_labels_agree_at lvl prog lo /\
      o2pc = pc_map_at lvl prog lo /\
      generate_context_plan ctx = SOME cp /\
      codegen_assembly rpolicy unit = SOME prog /\
      unit_shape_ok_at lvl unit /\
      i < LENGTH ctx.ctx_functions /\
      EL i ctx.ctx_functions = fn /\ EL i cp.cp_regions = r /\
      MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
      (!f inst callee_name args callee.
         MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
         MEM inst (fn_insts f) /\
         inst.inst_opcode = INVOKE /\
         inst.inst_operands = Label callee_name :: args /\
         lookup_function callee_name ctx.ctx_functions = SOME callee ==>
         fn_has_retpc callee) /\
      (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
      codegen_context_obligations Inv ctx cp /\
      reachability_closed Inv ctx /\ fn_entry_inv Inv ctx fn vs /\
      asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp r.sr_plan) /\
      LENGTH (get_params (HD fn.fn_blocks).bb_instructions) < dimword (:256) /\
      fn_entry_state_rel cp fn vs as ra rest /\
      (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret) /\
      (safe ==> !f inst s. Inv ctx f inst s ==> inst_create_size_ok inst s)
      ==>
      (!vs'. run_blocks fuel ctx fn vs = Halt vs' ==>
         ?n as'. cost_le (OPTION_MAP (\F. F unit cp prog) q) n /\
                 (safe ==> create_safe_prefix lo o2pc prog n as) /\
                 asm_steps lo o2pc prog n as = AsmHalt as' /\
                 venom_asm_terminal_rel vs' as') /\
      (!a vs'. run_blocks fuel ctx fn vs = Abort a vs' ==>
         ?n as'. cost_le (OPTION_MAP (\F. F unit cp prog) q) n /\
                 (safe ==> create_safe_prefix lo o2pc prog n as) /\
                 ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
                  (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
                 venom_asm_terminal_rel vs' as') /\
      (!ret vs'. run_blocks fuel ctx fn vs = IntRet ret vs' ==>
         ?n as'. cost_le (OPTION_MAP (\F. F unit cp prog) q) n /\
                 (safe ==> create_safe_prefix lo o2pc prog n as) /\
                 asm_steps lo o2pc prog n as = AsmOK as' /\
                 as'.as_pc = pc_ret /\
                 as'.as_stack = REVERSE ret.iret_values ++ rest /\
                 fn_return_state_rel ctx cp fn vs' as as')
End

Theorem gen_fn_sim_at_reloc_at_o1[simp]:
  gen_fn_sim_at_reloc_at ShapeO1 = gen_fn_sim_at_reloc
Proof
  simp[FUN_EQ_THM, gen_fn_sim_at_reloc_at_def, gen_fn_sim_at_reloc_def]
QED

Definition gen_fn_sim_at_simple_reloc_at_def:
  gen_fn_sim_at_simple_reloc_at lvl fuel <=> gen_fn_sim_at_reloc_at lvl F NONE fuel
End

Theorem gen_fn_sim_at_simple_reloc_at_o1[simp]:
  gen_fn_sim_at_simple_reloc_at ShapeO1 = gen_fn_sim_at_simple_reloc
Proof
  simp[FUN_EQ_THM, gen_fn_sim_at_simple_reloc_at_def, gen_fn_sim_at_simple_reloc_def]
QED

Definition body_inv_abort_reloc_at_def:
  body_inv_abort_reloc_at lvl rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast Inv
      ra pc_ret rest mem0 <=>
    ctx = unit.cu_context /\
    code_labels_agree_at lvl prog lo /\
    o2pc = pc_map_at lvl prog lo /\
    generate_context_plan ctx = SOME cpl /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at lvl unit /\
    i < LENGTH ctx.ctx_functions /\
    EL i ctx.ctx_functions = fn /\ EL i cpl.cp_regions = r /\
    MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
    (!f inst callee_name args callee.
       MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
       MEM inst (fn_insts f) /\ inst.inst_opcode = INVOKE /\
       inst.inst_operands = Label callee_name :: args /\
       lookup_function callee_name ctx.ctx_functions = SOME callee ==>
       fn_has_retpc callee) /\
    (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
    codegen_context_obligations_abort Inv ctx cpl /\
    (!f inst l.
       MEM f ctx.ctx_functions /\ MEM inst (fn_insts f) /\
       inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
       IS_SOME (FLOOKUP lo l)) /\
    reachability_closed Inv ctx /\
    (!inst. active_inst fn inst vs ==> Inv ctx fn inst vs) /\
    liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
    cfg = cfg_analyze fn /\
    ch = cleanup_caller_height (LENGTH ctx.ctx_functions) ctx
           (fcg_analyze ctx) fn.fn_name /\
    growth = cleanup_growth_table ctx (fcg_analyze ctx) /\
    spill_base = r.sr_spill_base /\
    generate_fn_plan_with_cleanup_analyzed liveness dfg cfg ch growth fn
      spill_base lbl_ctr = SOME (fn_ops, ps_end) /\
    fn_ops = r.sr_plan /\
    ps_end.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\
    fn_reachable fn bb.bb_label /\
    lineage_state liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr)
      bb.bb_label ps_l /\
    dfs_block_state liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr)
      bb.bb_label ps_dfs /\
    generate_block_plan liveness dfg cfg fn bb ps_dfs =
      SOME (block_ops, ps_dfs_after) /\
    generate_block_plan liveness dfg cfg fn bb
      (ps_l with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>) =
      SOME (block_ops, ps_after) /\
    ps_after.ps_alloc = ps_dfs_after.ps_alloc /\
    ps_after.ps_spilled = ps_dfs_after.ps_spilled /\
    (?prefixL prefixD core.
       ps_after.ps_stack = prefixL ++ core /\
       ps_dfs_after.ps_stack = prefixD ++ core /\
       (!v. MEM v (live_vars_at liveness bb.bb_label
                     (LENGTH bb.bb_instructions)) ==>
          ~MEM (Var v) prefixL /\ ~MEM (Var v) prefixD)) /\
    block_plan_state liveness dfg cfg fn bb
      (ps_l with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>)
      k ps /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions)
      (k - LENGTH (get_params bb.bb_instructions))
      (DROP (k - LENGTH (get_params bb.bb_instructions)) (non_param_insts bb))
      ps = SOME (rest_ops, ps_after) /\
    block_ops = SOLabel bb.bb_label :: prefix_ops ++ rest_ops /\
    phi_prefix_length bb.bb_instructions <= k /\
    (!i j. revert_forward_pair bb i j ==> k <= i \/ j < k) /\
    vs.vs_inst_idx = k /\
    asm_block_at prog pc0 (execute_plan cpl.cp_initial_fmp block_ops) /\
    ast.as_pc = pc0 + LENGTH (execute_plan cpl.cp_initial_fmp
                                 (SOLabel bb.bb_label :: prefix_ops)) /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps vs ast /\
    (!at. MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled ==>
       operand_val (frame_view fn ra vs) lo at =
       operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
    (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret)
End

Theorem body_inv_abort_reloc_at_o1[simp]:
  body_inv_abort_reloc_at ShapeO1 = body_inv_abort_reloc
Proof
  simp[FUN_EQ_THM, body_inv_abort_reloc_at_def, body_inv_abort_reloc_def]
QED

Definition sym_body_result_own_at_def:
  sym_body_result_own_at lvl allow_own lo o2pc prog env own cpl ctx fn mem0 pc_ret rest srest labs0
      as ss res <=>
    (!vs'. res = Halt vs' ==>
       ?n as'. asm_steps lo o2pc prog n as = AsmHalt as' /\
               venom_asm_terminal_rel vs' as' /\
               sym_terminal (sym_steps_mode_at lvl allow_own prog env own n ss)) /\
    (!a vs'. res = Abort a vs' ==>
       ?n as'. ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
                (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
               venom_asm_terminal_rel vs' as' /\
               sym_terminal (sym_steps_mode_at lvl allow_own prog env own n ss)) /\
    (!rv vs'. res = IntRet rv vs' ==>
       ?n as' ss'. asm_steps lo o2pc prog n as = AsmOK as' /\
               as'.as_pc = pc_ret /\
               as'.as_stack = REVERSE rv.iret_values ++ rest /\
               context_memory_rel cpl vs'.vs_memory as'.as_memory /\
               (!b. context_spill_byte cpl b /\
                    ~closure_spill_byte ctx cpl fn.fn_name b ==>
                    read_byte b as'.as_memory = read_byte b mem0) /\
               shared_state_rel vs' as' /\
               sym_steps_mode_at lvl allow_own prog env own n ss = SymOK ss' /\
               asm_sym_rel_own_at lvl lo prog env own as' ss' /\
               ss'.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
               (!b. context_spill_byte cpl b /\
                    ~closure_spill_byte ctx cpl fn.fn_name b ==>
                    FLOOKUP ss'.sym_mem_labels b = FLOOKUP labs0 b) /\
               (!b. b IN FDOM ss'.sym_mem_labels ==> context_spill_byte cpl b))
End

Theorem sym_body_result_own_at_o1[simp]:
  sym_body_result_own_at ShapeO1 = sym_body_result_own
Proof
  simp[FUN_EQ_THM, sym_body_result_own_at_def, sym_body_result_own_def]
QED

Definition sym_fn_frame_sim_at_own_at_def:
  sym_fn_frame_sim_at_own_at lvl allow_own fuel <=>
    !rpolicy unit cp prog ctx lo o2pc i fn r liveness dfg cfg ch growth
     spill_base lbl_ctr fn_ops ps_end bb pred ps ps_dfs block_ops ps_dfs_after
     vs as Inv ra pc_ret rest mem0 env own ret srest labs0 ss.
      ctx = unit.cu_context /\
      code_labels_agree_at lvl prog lo /\
      o2pc = pc_map_at lvl prog lo /\
      generate_context_plan ctx = SOME cp /\
      codegen_assembly rpolicy unit = SOME prog /\
      unit_shape_ok_at lvl unit /\
      i < LENGTH ctx.ctx_functions /\
      EL i ctx.ctx_functions = fn /\ EL i cp.cp_regions = r /\
      MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
      (!f inst callee_name args callee.
         MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
         MEM inst (fn_insts f) /\
         inst.inst_opcode = INVOKE /\
         inst.inst_operands = Label callee_name :: args /\
         lookup_function callee_name ctx.ctx_functions = SOME callee ==>
         fn_has_retpc callee) /\
      (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
      codegen_context_obligations Inv ctx cp /\
      reachability_closed Inv ctx /\ fn_entry_inv Inv ctx fn vs /\
      liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
      cfg = cfg_analyze fn /\
      ch = cleanup_caller_height (LENGTH ctx.ctx_functions) ctx
             (fcg_analyze ctx) fn.fn_name /\
      growth = cleanup_growth_table ctx (fcg_analyze ctx) /\
      spill_base = r.sr_spill_base /\
      generate_fn_plan_with_cleanup_analyzed liveness dfg cfg ch growth fn
        spill_base lbl_ctr = SOME (fn_ops, ps_end) /\
      fn_ops = r.sr_plan /\
      ps_end.ps_alloc.sa_next_offset <= r.sr_spill_end /\
      lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\
      bb <> HD fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
      lineage_entry liveness dfg cfg fn
        (init_cleanup_plan_state ch growth spill_base lbl_ctr)
        pred bb.bb_label ps /\
      vs.vs_prev_bb = SOME pred /\
      dfs_block_state liveness dfg cfg fn
        (init_cleanup_plan_state ch growth spill_base lbl_ctr)
        vs.vs_current_bb ps_dfs /\
      generate_block_plan liveness dfg cfg fn bb ps_dfs =
        SOME (block_ops, ps_dfs_after) /\
      asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp block_ops) /\
      fn_frame_inv ctx cp lo fn ra rest mem0 ps vs as /\
      (!at. MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled ==>
         operand_val (frame_view fn ra vs) lo at =
         operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
      (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret) /\

      label_flow_mode_at lvl allow_own ctx /\ code_end_offset_ok_at lvl Inv ctx /\
      sym_unit_static_ok_at lvl unit /\ asm_static_wf_at lvl prog /\
      (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
      sym_frame_inv_own_at lvl lo prog env own ctx cp fn ret srest labs0 ps as ss
      ==>
      (!vs'. run_blocks fuel ctx fn vs = Halt vs' ==>
         ?n as'. asm_steps lo o2pc prog n as = AsmHalt as' /\
                 venom_asm_terminal_rel vs' as' /\
                 sym_terminal (sym_steps_mode_at lvl allow_own prog env own n ss)) /\
      (!a vs'. run_blocks fuel ctx fn vs = Abort a vs' ==>
         ?n as'. ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
                  (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
                 venom_asm_terminal_rel vs' as' /\
                 sym_terminal (sym_steps_mode_at lvl allow_own prog env own n ss)) /\
      (!rv vs'. run_blocks fuel ctx fn vs = IntRet rv vs' ==>
         ?n as' ss'. asm_steps lo o2pc prog n as = AsmOK as' /\
                 as'.as_pc = pc_ret /\
                 as'.as_stack = REVERSE rv.iret_values ++ rest /\
                 context_memory_rel cp vs'.vs_memory as'.as_memory /\
                 (!b. context_spill_byte cp b /\
                      ~closure_spill_byte ctx cp fn.fn_name b ==>
                      read_byte b as'.as_memory = read_byte b mem0) /\
                 shared_state_rel vs' as' /\
                 sym_steps_mode_at lvl allow_own prog env own n ss = SymOK ss' /\
                 asm_sym_rel_own_at lvl lo prog env own as' ss' /\
                 ss'.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
                 (!b. context_spill_byte cp b /\
                      ~closure_spill_byte ctx cp fn.fn_name b ==>
                      FLOOKUP ss'.sym_mem_labels b = FLOOKUP labs0 b) /\
                 (!b. b IN FDOM ss'.sym_mem_labels ==> context_spill_byte cp b))
End

Theorem sym_fn_frame_sim_at_own_at_o1[simp]:
  sym_fn_frame_sim_at_own_at ShapeO1 = sym_fn_frame_sim_at_own
Proof
  simp[FUN_EQ_THM, sym_fn_frame_sim_at_own_at_def, sym_fn_frame_sim_at_own_def]
QED

Definition sym_fn_sim_at_own_at_def:
  sym_fn_sim_at_own_at lvl allow_own fuel <=>
    !rpolicy unit cp prog ctx lo o2pc i r fn vs as Inv ra pc_ret rest
     env own ret srest ss.
      ctx = unit.cu_context /\
      code_labels_agree_at lvl prog lo /\
      o2pc = pc_map_at lvl prog lo /\
      generate_context_plan ctx = SOME cp /\
      codegen_assembly rpolicy unit = SOME prog /\
      unit_shape_ok_at lvl unit /\
      i < LENGTH ctx.ctx_functions /\
      EL i ctx.ctx_functions = fn /\ EL i cp.cp_regions = r /\
      MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
      (!f inst callee_name args callee.
         MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
         MEM inst (fn_insts f) /\
         inst.inst_opcode = INVOKE /\
         inst.inst_operands = Label callee_name :: args /\
         lookup_function callee_name ctx.ctx_functions = SOME callee ==>
         fn_has_retpc callee) /\
      (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
      codegen_context_obligations Inv ctx cp /\
      reachability_closed Inv ctx /\ fn_entry_inv Inv ctx fn vs /\
      asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp r.sr_plan) /\
      LENGTH (get_params (HD fn.fn_blocks).bb_instructions) < dimword (:256) /\
      fn_entry_state_rel cp fn vs as ra rest /\
      (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret) /\

      label_flow_mode_at lvl allow_own ctx /\ code_end_offset_ok_at lvl Inv ctx /\
      sym_unit_static_ok_at lvl unit /\ asm_static_wf_at lvl prog /\
      (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
      asm_sym_rel_own_at lvl lo prog env own as ss /\
      ss.sym_stack =
        (if fn_has_retpc fn then [Lab ret 0] else []) ++
        MAP Val (REVERSE vs.vs_params) ++ srest /\
      (fn_has_retpc fn ==> MEM (AsmLabel ret) prog) /\
      (!b. b IN FDOM ss.sym_mem_labels ==> context_spill_byte cp b)
      ==>
      (!vs'. run_blocks fuel ctx fn vs = Halt vs' ==>
         ?n as'. asm_steps lo o2pc prog n as = AsmHalt as' /\
                 venom_asm_terminal_rel vs' as' /\
                 sym_terminal (sym_steps_mode_at lvl allow_own prog env own n ss)) /\
      (!a vs'. run_blocks fuel ctx fn vs = Abort a vs' ==>
         ?n as'. ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
                  (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
                 venom_asm_terminal_rel vs' as' /\
                 sym_terminal (sym_steps_mode_at lvl allow_own prog env own n ss)) /\
      (!rv vs'. run_blocks fuel ctx fn vs = IntRet rv vs' ==>
         ?n as' ss'. asm_steps lo o2pc prog n as = AsmOK as' /\
                 as'.as_pc = pc_ret /\
                 as'.as_stack = REVERSE rv.iret_values ++ rest /\
                 fn_return_state_rel ctx cp fn vs' as as' /\
                 sym_steps_mode_at lvl allow_own prog env own n ss = SymOK ss' /\
                 asm_sym_rel_own_at lvl lo prog env own as' ss' /\
                 ss'.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
                 (!b. context_spill_byte cp b /\
                      ~closure_spill_byte ctx cp fn.fn_name b ==>
                      FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b) /\
                 (!b. b IN FDOM ss'.sym_mem_labels ==> context_spill_byte cp b))
End

Theorem sym_fn_sim_at_own_at_o1[simp]:
  sym_fn_sim_at_own_at ShapeO1 = sym_fn_sim_at_own
Proof
  simp[FUN_EQ_THM, sym_fn_sim_at_own_at_def, sym_fn_sim_at_own_def]
QED

Definition scratch_kinds_ok_at_def:
  scratch_kinds_ok_at lvl fn ret items offsets labs <=>
  LIST_REL (\op off. ?sv. op_kind_ok_at lvl fn ret op sv /\ mem_sval_at labs off sv)
    items offsets
End

Theorem scratch_kinds_ok_at_o1[simp]:
  scratch_kinds_ok_at ShapeO1 = scratch_kinds_ok
Proof
  simp[FUN_EQ_THM, scratch_kinds_ok_at_def, scratch_kinds_ok_def]
QED

Definition scratch_mem_ok_at_def:
  scratch_mem_ok_at lvl fn ret slots labs <=>
    !off op. FLOOKUP slots off = SOME op ==>
      ?sv. op_kind_ok_at lvl fn ret op sv /\ mem_sval_at labs off sv
End

Theorem scratch_mem_ok_at_o1[simp]:
  scratch_mem_ok_at ShapeO1 = scratch_mem_ok
Proof
  simp[FUN_EQ_THM, scratch_mem_ok_at_def, scratch_mem_ok_def]
QED

Definition scratch_state_ok_at_def:
  scratch_state_ok_at lvl cplan fn ret srest ghost slots ss <=>
    (?top. ss.sym_stack = top ++ srest /\
           LIST_REL (op_kind_ok_at lvl fn ret) ghost top) /\
    scratch_mem_ok_at lvl fn ret slots ss.sym_mem_labels /\
    (!b. b IN FDOM ss.sym_mem_labels ==> context_spill_byte cplan b)
End

Theorem scratch_state_ok_at_o1[simp]:
  scratch_state_ok_at ShapeO1 = scratch_state_ok
Proof
  simp[FUN_EQ_THM, scratch_state_ok_at_def, scratch_state_ok_def]
QED
