Theory codegenEntryDecodeOwnProtected
Ancestors
  decodeSuffixTrace decodeAbortDefs asmOwnProtectedTrace fnFrameSymbolicPrefix
  codegenSymRel contextCodegenRel frameRel planExec stackPlanGen stackModel
  cfgDefs asmSpliceOwn asmSymSem asmSem asmIR venomState venomInst venomWf
  finite_map list rich_list arithmetic

Definition decode_own_preparation_def:
  decode_own_preparation lo prog env own Extra i u a ss <=>
    ?out pre post mid smid addr stk.
      i.inst_outputs = [out] /\
      asm_block_at prog a.as_pc (pre ++ [AsmOp "MLOAD"] ++ post) /\
      asm_steps lo (build_offset_to_pc prog) prog (LENGTH pre) a = AsmOK mid /\
      sym_steps_own prog env own (LENGTH pre) ss = SymOK smid /\
      mid.as_pc = a.as_pc + LENGTH pre /\ mid.as_pc < LENGTH prog /\
      EL mid.as_pc prog = AsmOp "MLOAD" /\ mid.as_stack = addr :: stk /\
      mid.as_requests = u.vs_requests /\
      Extra i u a ss out pre post mid smid addr stk
End

Definition decode_own_read_cursor_def:
  decode_own_read_cursor lo prog env own Frame Extra fn bb s a ss <=>
    ?n u b bs labs i tail.
      asm_steps lo (build_offset_to_pc prog) prog n a = AsmOK b /\
      sym_steps_own prog env own n ss = SymOK bs /\ Frame u b labs bs /\
      lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
      s.vs_inst_idx <= u.vs_inst_idx /\ u.vs_requests = s.vs_requests /\
      DROP u.vs_inst_idx bb.bb_instructions = i :: tail /\
      active_inst fn i u /\ i.inst_opcode = MLOAD /\ ~decode_fault_at i u /\
      decode_abort_run (i :: tail) u /\ decode_own_preparation lo prog env own Extra i u b bs
End

Definition decode_own_read_plan_def:
  decode_own_read_plan lo p env own cpl ctx f ra rest ret srest labs
      i u a (ss:sym_state) out pre post mid smid addr stk <=>
    ?arg bb lv dfg (cfg:cfg_analysis) ps final iops prepared rops arranged emitted popped
      tail popops optops chunk core spill_base.
      compute_operands i = [arg] /\ eval_operand arg u = SOME addr /\
      lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
      let k = u.vs_inst_idx in
      let live = live_vars_at lv bb.bb_label (k + 1) in
      let next_term = (k + 1 < LENGTH bb.bb_instructions /\
           is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode) in
      generate_inst_plan lv dfg cfg f i live (bb_is_halting bb) next_term
        bb.bb_label ps = SOME (chunk,final) /\
      emit_input_plan MLOAD [arg] live ps = (iops,prepared) /\
      reorder_plan dfg [arg] prepared = (rops,arranged) /\
      emitted = (arranged with ps_stack := stack_push (Var out) (stack_pop 1 arranged.ps_stack)) /\
      (if bb_is_halting bb then (popops,popped) = ([],emitted)
       else popmany_plan (MAP Var (FILTER (\x. ~MEM x live) [out])) emitted = (popops,popped)) /\
      (if FILTER (\x. MEM x live) [out] = [] then (optops,tail) = ([],popped)
       else optimistic_swap_plan dfg i live next_term popped = (optops,tail)) /\
      final = release_dead_spills live tail /\
      chunk = (iops ++ rops) ++ [SOEmit "MLOAD"] ++ (popops ++ optops) /\
      pre = execute_plan cpl.cp_initial_fmp (iops ++ rops) /\
      post = execute_plan cpl.cp_initial_fmp (popops ++ optops) /\
      asm_block_at p mid.as_pc (AsmOp "MLOAD" :: post) /\
      mid = (core with as_stack := core.as_stack ++ rest) /\
      stk = DROP 1 core.as_stack ++ rest /\
      arranged.ps_stack = stack_pop 1 arranged.ps_stack ++ [arg] /\
      plan_state_residual_wf_marked spill_base [arg] 1 arranged /\
      smid.sym_base.as_pc = mid.as_pc /\
      venom_asm_rel lo arranged (frame_view f ra u with vs_memory := a.as_memory) core /\
      context_memory_rel cpl u.vs_memory core.as_memory /\
      sym_frame_inv_own lo p env own ctx cpl f ret srest labs arranged mid smid /\
      smid.sym_base.as_requests = u.vs_requests
End

Definition decode_own_seed_extra_def:
  decode_own_seed_extra lo p env own cpl ctx f ra rest ret srest
      i u a ss out pre post mid smid addr stk <=>
    ?labs. decode_own_read_plan lo p env own cpl ctx f ra rest ret srest labs
      i u a ss out pre post mid smid addr stk
End

Definition decode_entry_own_read_seed_def:
  decode_entry_own_read_seed lo p env own rp unit cpl start req <=>
    ?n f bb u a ss ra rest mem0 ret srest.
      asm_steps lo (build_offset_to_pc p) p n start = AsmOK a /\
      sym_steps_own p env own n (sym_init start) = SymOK ss /\
      u.vs_requests <<= req /\
      decode_own_read_cursor lo p env own
        (\v b labs bs. active_frame_symbolic_plan_own lo env own rp unit cpl p f
          v b ra rest mem0 ret srest labs bs)
        (decode_own_seed_extra lo p env own cpl unit.cu_context f ra rest ret srest)
        f bb u a ss
End

Theorem decode_entry_own_protected_trace:
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  decode_entry_own_read_seed lo p env own rp unit cpl start req ==>
  ?rq h. rq <<= req /\ asm_own_protected_trace p env own rq h (sym_init start)
Proof
  simp[decode_entry_own_read_seed_def, decode_own_read_cursor_def] >>
  strip_tac >>
  rename1 `active_frame_symbolic_plan_own lo env own rp unit cpl p fn reached b
    ra rest mem0 ret srest labs bs` >>
  `decode_abort_run (DROP reached.vs_inst_idx bb.bb_instructions) reached` by simp[] >>
  drule_all (SIMP_RULE bool_ss [OR_CLAUSES]
    (Q.INST [`allow_own` |-> `T`, `target_code` |-> `own`]
      decode_active_protected_suffix)) >>
  disch_then assume_tac >>
  qexistsl_tac [`reached.vs_requests`,`LENGTH (DROP reached.vs_inst_idx bb.bb_instructions)`] >>
  conj_tac >- fs[] >>
  rename1 `sym_steps_own p env own n (sym_init start) = SymOK ss` >>
  rename1 `sym_steps_own p env own m ss = SymOK bs` >>
  irule asm_own_protected_trace_prepend >>
  qexistsl_tac [`n + m`,`bs`] >>
  simp[sym_steps_own_add]
QED
