(* Symbolic annotations of the finite source-frame packets. *)
Theory fnFrameSymbolicPrefix
Ancestors asmSymModeOwn[qualified,ignore_grammar]
  fcgAnalysisProps
  codegenEntryFacts codegenEntrySymbolicOwn fnFramePairedPrefixOwn
  fnPlanPlaceRevertPostamble asmSymOwnStep
  fnFramePrefixDriver fnFramePrefix fnFramePrefixEntry fnFramePrefixStack
  codegenLabelDisciplined codegenEntrySim codegenEntryRel codegenSymRel
  symFrameBoundary symFrameBoundaryOwn symFrameInst symFrameInvoke symFrameControl
  symBlockBody symBodyAlgebra symFnStep symFnPrefixOwn symFrameBoundaryPairing fnBlockStepHelpers stepWriteFootprintBase
  fnEntryPlan fnEntryStep fnBlockBodyHelpers stackOpSim fnFrameBoundaryEntryParams fnEntryParams
  asmDataEnv asmSymBridge asmSymSem asmSem
  fnBlockBodyClasses fnBlockBodySteps fnBlockBody venomWf fnFrameDeepJnz fnStaticAbortBoundary
  fnFrameBoundaryInvoke fnFrameBoundaryGenRet fnFrameDeepInvoke frameViewFacts
  frameRel contextCodegenRel stackPlanTypes stackPlanGen planExec unitShapeDefs
  frameJointTrace frameJointTransition frameOriginHistory
  venomInstProps venomExecSemantics venomExecProofs venomState venomInst fcgDefs
  list rich_list arithmetic finite_map
  symFnStepOwn symFrameInvokeSupport asmRunBounded symFnSimSpec
  codegenSymO2Mode codegenSymO2Rel codegenSymStaticAt codeJumpMap o2UnitShapeDefs
  symBodyJumpPointwise symBodyStaticFacts asmSymTableProps o2UnitShapeProps

Definition active_frame_symbolic_plan_def:
  active_frame_symbolic_plan env rpolicy unit cpl prog fn s a ra rest mem0 ret srest labs0 ss <=>
    ?i r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
     bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
     rest_ops k ps pc0 pc_ret.
      body_plan_inv rpolicy unit cpl prog unit.cu_context
        (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
        i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
        bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
        rest_ops k ps pc0 s a ra pc_ret rest mem0 /\
      sym_frame_inv prog env unit.cu_context cpl fn ret srest labs0 ps a ss
End

(* Symbolic execution at supplied label offsets and own-code bytes. *)
Definition active_frame_symbolic_plan_own_at_def:
  active_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn s a ra rest mem0 ret srest labs0 ss <=>
    ?i r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
     bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
     rest_ops k ps pc0 pc_ret.
      body_plan_inv_reloc_at sh rpolicy unit cpl prog unit.cu_context lo o2pc
        i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
        bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
        rest_ops k ps pc0 s a ra pc_ret rest mem0 /\
      sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl fn ret srest labs0 ps a ss
End

Definition active_frame_symbolic_plan_own_o1_def:
  active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s a ra rest mem0 ret srest labs0 ss <=>
    active_frame_symbolic_plan_own_at ShapeO1 (build_offset_to_pc prog) lo env own rpolicy unit cpl prog fn s a ra rest mem0 ret srest labs0 ss
End

Theorem active_frame_symbolic_plan_own_def:
  !lo env own rpolicy unit cpl prog fn s a ra rest mem0 ret srest labs0 ss.
  active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s a ra rest mem0 ret srest labs0 ss <=>
    ?i r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
     bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
     rest_ops k ps pc0 pc_ret.
      body_plan_inv_reloc rpolicy unit cpl prog unit.cu_context
        lo (build_offset_to_pc prog)
        i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
        bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
        rest_ops k ps pc0 s a ra pc_ret rest mem0 /\
      sym_frame_inv_own lo prog env own unit.cu_context cpl fn ret srest labs0 ps a ss
Proof
  rpt gen_tac >>
  simp[active_frame_symbolic_plan_own_o1_def, active_frame_symbolic_plan_own_at_def, body_plan_inv_reloc_o1_alias_def, sym_frame_inv_own_o1_def]
QED

Theorem active_frame_symbolic_plan_own_at_o1[simp]:
  active_frame_symbolic_plan_own_at ShapeO1 (build_offset_to_pc prog) lo env own rpolicy unit cpl prog fn s a ra rest mem0 ret srest labs0 ss <=> active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s a ra rest mem0 ret srest labs0 ss
Proof
  simp[active_frame_symbolic_plan_own_o1_def]
QED

Inductive frame_stack_symbolic_plan:
[~entry:]
  (!env rpolicy unit cpl prog vs0 es0 root others lbl.
    codegen_asm_entry_rel cpl prog vs0 (entry_asm_state vs0 es0) /\
    unit.cu_context.ctx_functions = root :: others /\
    unit.cu_context.ctx_entry = SOME root.fn_name /\
    fn_entry_label root = SOME lbl /\
    fn_entry_state_rel cpl root
      (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>)
      (entry_asm_state vs0 es0) 0w [] ==>
    frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 [] root
      (entry_asm_state vs0 es0) 0w [] (entry_asm_state vs0 es0).as_memory
      (sym_init (entry_asm_state vs0 es0)) "" [] FEMPTY)
[~call:]
  (!env rpolicy unit cpl prog vs0 es0 stk fn caller_entry
    i r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 vs ast ra pc_ret rest mem0
    f inst nm arg_ops callee args cvs ops ps' rest'
    iops prepared rops arranged ret_lbl ret_off call_post mid saved cas pc
    sentry ret srest labs0 ss sms scas saved_sym.
    frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 stk fn caller_entry
      ra rest mem0 sentry ret srest labs0 /\
    body_plan_inv rpolicy unit cpl prog unit.cu_context
      (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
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
    fn_frame_inv unit.cu_context cpl (SND (compute_label_offsets prog))
      fn ra rest mem0 arranged vs mid /\
    plan_state_residual_wf_marked spill_base (compute_operands inst)
      (LENGTH (compute_operands inst)) arranged /\
    arranged.ps_stack = stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack ++
      compute_operands inst /\
    mid.as_stack = REVERSE args ++ saved ++ rest /\
    LENGTH args = LENGTH (compute_operands inst) /\
    r.sr_spill_base <= arranged.ps_alloc.sa_spill_base /\
    arranged.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
      prog (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ast = AsmOK mid /\
    asm_block_at prog mid.as_pc (execute_plan cpl.cp_initial_fmp
      ([SOPushLabel ret_lbl; SOPushLabel nm; SOEmit "JUMP"; SOLabel ret_lbl] ++ call_post)) /\
    asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
      prog 3 mid = AsmOK cas /\
    cas = mid with <| as_stack := n2w ret_off :: mid.as_stack; as_pc := pc |> /\
    fn_entry_state_rel cpl callee cvs cas (n2w ret_off) (saved ++ rest) /\
    FLOOKUP (build_offset_to_pc prog) (w2n ((n2w ret_off):bytes32)) =
      SOME (ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops)) + 3) /\
    sym_frame_inv prog env unit.cu_context cpl fn ret srest labs0 ps ast ss /\
    sym_frame_inv prog env unit.cu_context cpl fn ret srest labs0 arranged mid sms /\
    sym_steps prog env (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ss = SymOK sms /\
    sym_steps prog env 3 sms = SymOK scas /\
    asm_sym_rel prog env cas scas /\
    scas.sym_stack = [Lab ret_lbl 0] ++ MAP Val (REVERSE args) ++ saved_sym ++ srest /\
    LIST_REL (op_kind_ok fn ret)
      (REVERSE (stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack)) saved_sym /\
    scas.sym_mem_labels = sms.sym_mem_labels /\
    (!b. b IN FDOM scas.sym_mem_labels ==> context_spill_byte cpl b) /\
    MEM (AsmLabel ret_lbl) prog ==>
    frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 (f::stk) callee cas
      (n2w ret_off) (saved ++ rest) cas.as_memory
      scas ret_lbl (saved_sym ++ srest) scas.sym_mem_labels)
End

(* Symbolic execution at supplied label offsets and own-code bytes. *)
Inductive frame_stack_symbolic_plan_own:
[~entry:]
  (!sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 root others lbl.
    codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
    (entry_asm_state vs0 es0).as_code = own /\
    unit.cu_context.ctx_functions = root :: others /\
    unit.cu_context.ctx_entry = SOME root.fn_name /\
    fn_entry_label root = SOME lbl /\
    fn_entry_state_rel cpl root
      (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>)
      (entry_asm_state vs0 es0) 0w [] ==>
    frame_stack_symbolic_plan_own sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 [] root
      (entry_asm_state vs0 es0) 0w [] (entry_asm_state vs0 es0).as_memory
      (sym_init (entry_asm_state vs0 es0)) "" [] FEMPTY)
[~call:]
  (!sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn caller_entry
    i r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 vs ast ra pc_ret rest mem0
    f inst nm arg_ops callee args cvs ops ps' rest'
    iops prepared rops arranged ret_lbl ret_off call_post mid saved cas pc
    sentry ret srest labs0 ss sms scas saved_sym.
    frame_stack_symbolic_plan_own sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn caller_entry
      ra rest mem0 sentry ret srest labs0 /\
    body_plan_inv_reloc_at sh rpolicy unit cpl prog unit.cu_context lo o2pc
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
    asm_steps lo o2pc
      prog (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ast = AsmOK mid /\
    asm_block_at prog mid.as_pc (execute_plan cpl.cp_initial_fmp
      ([SOPushLabel ret_lbl; SOPushLabel nm; SOEmit "JUMP"; SOLabel ret_lbl] ++ call_post)) /\
    asm_steps lo o2pc
      prog 3 mid = AsmOK cas /\
    cas = mid with <| as_stack := n2w ret_off :: mid.as_stack; as_pc := pc |> /\
    fn_entry_state_rel cpl callee cvs cas (n2w ret_off) (saved ++ rest) /\
    FLOOKUP o2pc (w2n ((n2w ret_off):bytes32)) =
      SOME (ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops)) + 3) /\
    sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl fn ret srest labs0 ps ast ss /\
    sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl fn ret srest labs0 arranged mid sms /\
    sym_steps_mode_at sh allow_own prog env own (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ss = SymOK sms /\
    sym_steps_mode_at sh allow_own prog env own 3 sms = SymOK scas /\
    asm_sym_rel_own_at sh lo prog env own cas scas /\
    scas.sym_stack = [Lab ret_lbl 0] ++ MAP Val (REVERSE args) ++ saved_sym ++ srest /\
    LIST_REL (op_kind_ok_at sh fn ret)
      (REVERSE (stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack)) saved_sym /\
    scas.sym_mem_labels = sms.sym_mem_labels /\
    (!b. b IN FDOM scas.sym_mem_labels ==> context_spill_byte cpl b) /\
    MEM (AsmLabel ret_lbl) prog ==>
    frame_stack_symbolic_plan_own sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 (f::stk) callee cas
      (n2w ret_off) (saved ++ rest) cas.as_memory
      scas ret_lbl (saved_sym ++ srest) scas.sym_mem_labels)
End

Definition entry_frame_symbolic_plan_def:
  entry_frame_symbolic_plan env rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0
    ret srest labs0 ss <=>
  entry_frame_plan rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0 /\
  asm_sym_rel prog env ast ss /\
  ss.sym_stack = (if fn_has_retpc fn then [Lab ret 0] else []) ++
    MAP Val (REVERSE entry.vs_params) ++ srest /\
  labs0 = ss.sym_mem_labels /\
  (!b. b IN FDOM ss.sym_mem_labels ==> context_spill_byte cpl b) /\
  (fn_has_retpc fn ==> MEM (AsmLabel ret) prog)
End

(* Symbolic execution at supplied label offsets and own-code bytes. *)
Definition entry_frame_symbolic_plan_own_at_def:
  entry_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0
    ret srest labs0 ss <=>
  entry_frame_plan_reloc_at sh lo o2pc rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0 /\
  asm_sym_rel_own_at sh lo prog env own ast ss /\
  ss.sym_stack = (if fn_has_retpc fn then [Lab ret 0] else []) ++
    MAP Val (REVERSE entry.vs_params) ++ srest /\
  labs0 = ss.sym_mem_labels /\
  (!b. b IN FDOM ss.sym_mem_labels ==> context_spill_byte cpl b) /\
  (fn_has_retpc fn ==> MEM (AsmLabel ret) prog)
End

Definition entry_frame_symbolic_plan_own_o1_def:
  entry_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0
    ret srest labs0 ss <=>
    entry_frame_symbolic_plan_own_at ShapeO1 (build_offset_to_pc prog) lo env own rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0
    ret srest labs0 ss
End

Theorem entry_frame_symbolic_plan_own_def:
  !lo env own rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0 ret srest
    labs0 ss.
  entry_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0
    ret srest labs0 ss <=>
  entry_frame_plan_reloc lo rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0 /\
  asm_sym_rel_own lo prog env own ast ss /\
  ss.sym_stack = (if fn_has_retpc fn then [Lab ret 0] else []) ++
    MAP Val (REVERSE entry.vs_params) ++ srest /\
  labs0 = ss.sym_mem_labels /\
  (!b. b IN FDOM ss.sym_mem_labels ==> context_spill_byte cpl b) /\
  (fn_has_retpc fn ==> MEM (AsmLabel ret) prog)
Proof
  rpt gen_tac >>
  simp[entry_frame_symbolic_plan_own_o1_def, entry_frame_symbolic_plan_own_at_def, entry_frame_plan_reloc_o1_alias_def]
QED

Theorem entry_frame_symbolic_plan_own_at_o1[simp]:
  entry_frame_symbolic_plan_own_at ShapeO1 (build_offset_to_pc prog) lo env own rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0
    ret srest labs0 ss <=> entry_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0
    ret srest labs0 ss
Proof
  simp[entry_frame_symbolic_plan_own_o1_def]
QED

Definition normal_frame_symbolic_plan_def:
  normal_frame_symbolic_plan env rpolicy unit cpl prog vs0 es0
    (JointConfig stk PG G tn fn inst s oms om hs h) ast ss <=>
  ?saved ra rest mem0 sentry ret srest labs0.
    frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 stk fn saved
      ra rest mem0 sentry ret srest labs0 /\
    (active_frame_symbolic_plan env rpolicy unit cpl prog fn s ast ra rest mem0
       ret srest labs0 ss \/
     ?entry pc_ret.
       entry_frame_symbolic_plan env rpolicy unit cpl prog fn entry s ast
         ra pc_ret rest mem0 ret srest labs0 ss)
End

(* Symbolic execution at supplied label offsets and own-code bytes. *)
Definition normal_frame_symbolic_plan_own_at_def:
  normal_frame_symbolic_plan_own_at sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0
    (JointConfig stk PG G tn fn inst s oms om hs h) ast ss <=>
  ?saved ra rest mem0 sentry ret srest labs0.
    frame_stack_symbolic_plan_own sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
      ra rest mem0 sentry ret srest labs0 /\
    (active_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn s ast ra rest mem0
       ret srest labs0 ss \/
     ?entry pc_ret.
       entry_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn entry s ast
         ra pc_ret rest mem0 ret srest labs0 ss)
End

Definition normal_frame_symbolic_plan_own_o1_def:
  normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0 q ast ss <=>
    normal_frame_symbolic_plan_own_at ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0 q ast ss
End

Theorem normal_frame_symbolic_plan_own_def:
  !allow_own lo env own rpolicy unit cpl prog vs0 es0 stk PG G tn fn inst s oms om
    hs h ast ss.
  normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
    (JointConfig stk PG G tn fn inst s oms om hs h) ast ss <=>
  ?saved ra rest mem0 sentry ret srest labs0.
    frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
      ra rest mem0 sentry ret srest labs0 /\
    (active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s ast ra rest mem0
       ret srest labs0 ss \/
     ?entry pc_ret.
       entry_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn entry s ast
         ra pc_ret rest mem0 ret srest labs0 ss)
Proof
  rpt gen_tac >>
  pure_rewrite_tac[normal_frame_symbolic_plan_own_o1_def,
    normal_frame_symbolic_plan_own_at_def, active_frame_symbolic_plan_own_o1_def,
    entry_frame_symbolic_plan_own_o1_def] >> REFL_TAC
QED

Theorem normal_frame_symbolic_plan_own_at_o1[simp]:
  normal_frame_symbolic_plan_own_at ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0 q ast ss <=> normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0 q ast ss
Proof
  simp[normal_frame_symbolic_plan_own_o1_def]
QED

Definition focus_s7_symbolic_guard_def:
  focus_s7_symbolic_guard prog cpl fn inst s <=>
  (inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode ==>
    source_memory_reads_disjoint cpl inst s /\
    context_source_memory_writes_disjoint cpl inst s) /\
  (!dst x sz src off.
    inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; Var x; sz] /\
    code_end_var fn x /\ eval_operand (Var x) s = SOME src /\
    FLOOKUP (SND (compute_label_offsets prog)) "code_end" = SOME off ==>
      w2n (src - n2w off) < dimword (:256) DIV 2)
End

(* Symbolic execution at supplied label offsets and own-code bytes. *)
Definition focus_s7_symbolic_guard_own_def:
  focus_s7_symbolic_guard_own lo cpl fn inst s <=>
  (inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode ==>
    source_memory_reads_disjoint cpl inst s /\
    context_source_memory_writes_disjoint cpl inst s) /\
  (!dst x sz src off.
    inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; Var x; sz] /\
    code_end_var fn x /\ eval_operand (Var x) s = SOME src /\
    FLOOKUP lo "code_end" = SOME off ==>
      w2n (src - n2w off) < dimword (:256) DIV 2)
End

Definition focus_s7_symbolic_guard_own_at_def:
  focus_s7_symbolic_guard_own_at ShapeO1 = focus_s7_symbolic_guard_own /\
  (focus_s7_symbolic_guard_own_at ShapeO2 lo cpl fn inst s <=>
    (inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode ==>
      source_memory_reads_disjoint cpl inst s /\
      context_source_memory_writes_disjoint cpl inst s) /\
    (!dst x sz src off l z.
      inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; Var x; sz] /\
      data_ptr_var fn l z x /\ eval_operand (Var x) s = SOME src /\
      FLOOKUP lo l = SOME off ==>
      w2n (src - n2w off) < dimword (:256) DIV 2))
End

Theorem focus_s7_symbolic_guard_own_at_o1[simp]:
  focus_s7_symbolic_guard_own_at ShapeO1 = focus_s7_symbolic_guard_own
Proof
  simp[focus_s7_symbolic_guard_own_at_def]
QED

Definition focus_s7_symbolic_context_own_def:
  focus_s7_symbolic_context_own allow_own unit prog <=>
    (if allow_own then label_flow_own_ok unit.cu_context
     else label_flow_ok unit.cu_context) /\ sym_unit_static_ok unit /\
    asm_static_wf prog
End

Theorem focus_s7_symbolic_context_own_at_o1[simp]:
  focus_s7_symbolic_context_own_at ShapeO1 = focus_s7_symbolic_context_own
Proof
  simp[FUN_EQ_THM, focus_s7_symbolic_context_own_at_def,
       focus_s7_symbolic_context_own_def]
QED

Definition focus_s7_symbolic_context_def:
  focus_s7_symbolic_context unit prog <=>
    label_flow_ok unit.cu_context /\ sym_unit_static_ok unit /\
    asm_static_wf prog
End

(* Symbolic execution at supplied label offsets and own-code bytes. *)
Theorem joint_trace_paired_prefix:
  !j.
  joint_trace vs0 ctx q0 evs qs qlast /\ j <= LENGTH evs /\
  R q0 a0 ss0 /\
  (!i a ss. i < j /\ R (EL i (q0::qs)) a ss ==>
    ?n a1 ss1.
      asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
        prog n a = AsmOK a1 /\
      sym_steps prog env n ss = SymOK ss1 /\
      R (EL (SUC i) (q0::qs)) a1 ss1) ==>
  ?n a ss.
    asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
      prog n a0 = AsmOK a /\
    sym_steps prog env n ss0 = SymOK ss /\
    R (EL j (q0::qs)) a ss
Proof
  MATCH_ACCEPT_TAC
    (Q.INST [`lo` |-> `SND (compute_label_offsets prog)`,
             `allow_own` |-> `F`] joint_trace_paired_prefix_own
     |> REWRITE_RULE [sym_steps_mode_def])
QED

Theorem normal_frame_symbolic_initial_own_at:
  generate_context_plan unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at sh unit /\
  codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl /\
  code_jump_map_ok prog lo o2pc /\
  codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
  joint_initial vs0 unit.cu_context q /\
  vs0.vs_code = own /\ asm_data_env_lo_ok lo prog env own /\
  (sh = ShapeO2 ==> sym_table_lo_ok lo prog env) ==>
  normal_frame_symbolic_plan_own_at sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 q
    (entry_asm_state vs0 es0) (sym_init (entry_asm_state vs0 es0))
Proof
  strip_tac >>
  qpat_assum `codegen_asm_entry_rel_reloc _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [codegen_asm_entry_rel_reloc_def]) >>
  `!fe rest lbl.
    unit.cu_context.ctx_functions = fe :: rest /\
    get_params (HD fe.fn_blocks).bb_instructions = [] /\
    fn_entry_label fe = SOME lbl ==>
    fn_entry_state_rel cpl fe
      (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>)
      (entry_asm_state vs0 es0) 0w []` by
    metis_tac[codegen_entry_fn_state_rel_fields] >>
  drule_all entry_frame_plan_initial_reloc >> strip_tac >>
  `asm_sym_rel_own_at sh lo prog env own (entry_asm_state vs0 es0)
      (sym_init (entry_asm_state vs0 es0)) /\
    (sym_init (entry_asm_state vs0 es0)).sym_stack = [] /\
    (sym_init (entry_asm_state vs0 es0)).sym_mem_labels = FEMPTY` by
    (irule codegen_entry_sym_init_own_fields_at >>
     asm_rewrite_tac[] >> qexists_tac `vs0` >> asm_rewrite_tac[]) >>
  `get_params (HD fn.fn_blocks).bb_instructions = []` by
    (Cases_on `sh` >> gvs[unit_shape_ok_at_def, unit_shape_ok_def, entry_fn_first_def]) >>
  qpat_x_assum `joint_initial _ _ _` mp_tac >>
  simp[Once joint_initial_cases] >> rpt strip_tac >>
  gvs[lookup_function_def, FIND_thm] >>
  qabbrev_tac `start = vs0 with
    <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>` >>
  `codegen_ready_fn fn` by
    fs[codegen_context_obligations_def, codegen_ready_def] >>
  `enters_block fn start (start with vs_inst_idx := 0)` by
    metis_tac[fnEntryParamsTheory.entry_prefix_enters] >>
  `s1 = start` by gvs[enters_block_def, Abbr `start`] >>
  simp[normal_frame_symbolic_plan_own_at_def] >>
  qexistsl_tac [`entry_asm_state vs0 es0`, `0w`, `[]`,
    `(entry_asm_state vs0 es0).as_memory`,
    `sym_init (entry_asm_state vs0 es0)`, `""`, `[]`, `FEMPTY`] >>
  conj_tac
  >- (irule frame_stack_symbolic_plan_own_entry >>
      fs[shared_state_rel_def, Abbr `start`]) >>
  disj2_tac >> qexistsl_tac [`start`, `0`] >>
  simp[entry_frame_symbolic_plan_own_at_def, fn_has_retpc_def, Abbr `start`]
QED

Theorem normal_frame_symbolic_initial_own:
  generate_context_plan unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
  codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl /\
  code_labels_agree prog lo /\
  codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
  joint_initial vs0 unit.cu_context q /\
  vs0.vs_code = own /\ asm_data_env_lo_ok lo prog env own ==>
  normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0 q
    (entry_asm_state vs0 es0) (sym_init (entry_asm_state vs0 es0))
Proof
  strip_tac >>
  `code_jump_map_ok prog lo (build_offset_to_pc prog)` by
    metis_tac[code_labels_agree_jump_map_ok,
      fnPlanPlaceDfsBlockTheory.codegen_assembly_symbols_ok] >>
  rewrite_tac[normal_frame_symbolic_plan_own_o1_def] >>
  irule normal_frame_symbolic_initial_own_at >> simp[]
QED

Theorem frame_stack_symbolic_plan_from_own[local]:
  !sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved ra rest mem0
    sentry ret srest labs0.
    frame_stack_symbolic_plan_own sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0
      stk fn saved ra rest mem0 sentry ret srest labs0 ==>
    sh = ShapeO1 /\ o2pc = build_offset_to_pc prog /\ lo = SND (compute_label_offsets prog) /\ allow_own = F /\ asm_static_wf prog ==>
    frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 stk fn saved
      ra rest mem0 sentry ret srest labs0
Proof
  ho_match_mp_tac frame_stack_symbolic_plan_own_ind >> conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      irule frame_stack_symbolic_plan_entry >>
      gvs[codegen_asm_entry_rel_reloc_def, codegen_asm_entry_rel_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  irule frame_stack_symbolic_plan_call >>
  gvs[body_plan_inv_reloc_at_specialize,
      GSYM sym_frame_inv_own_o1_def, sym_steps_mode_at_o1, sym_steps_mode_def,
      sym_frame_inv_own_def, sym_frame_inv_def, asm_sym_rel_own_canonical] >>
  goal_assum (drule_at (Pat `frame_stack_symbolic_plan`)) >>
  goal_assum (drule_at (Pat `body_plan_inv_reloc_at`)) >>
  goal_assum (drule_at (Pat `generate_inst_plan`)) >>
  goal_assum (drule_at (Pat `reorder_plan`)) >>
  goal_assum (drule_at (Pat `asm_steps _ _ _ _ _ = AsmOK _`)) >>
  goal_assum (drule_at (Pat `sym_steps _ _ _ _ = SymOK _`)) >> simp[] >>
  qexistsl [`pc`, `ss`] >> simp[]
QED

Theorem frame_stack_symbolic_plan_to_own[local]:
  !env rpolicy unit cpl prog vs0 es0 stk fn saved ra rest mem0 sentry ret srest labs0.
    frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 stk fn saved
      ra rest mem0 sentry ret srest labs0 ==>
    asm_static_wf prog ==>
    frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) F (SND (compute_label_offsets prog)) env vs0.vs_code
      rpolicy unit cpl prog vs0 es0 stk fn saved ra rest mem0 sentry ret srest labs0
Proof
  ho_match_mp_tac frame_stack_symbolic_plan_ind >> conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      irule frame_stack_symbolic_plan_own_entry >>
      gvs[codegen_asm_entry_rel_reloc_def, codegen_asm_entry_rel_def,
          shared_state_rel_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  `mid.as_code = vs0.vs_code` by
    fs[fn_frame_inv_def, context_venom_asm_rel_def, shared_state_rel_def, frame_view_def] >>
  qpat_assum `asm_steps _ _ _ _ ast = AsmOK mid`
    (assume_tac o MATCH_MP asmOwnCodeInvariantTheory.asm_steps_code_preserved) >>
  qpat_assum `asm_steps _ _ _ 3 mid = AsmOK _`
    (assume_tac o MATCH_MP asmOwnCodeInvariantTheory.asm_steps_code_preserved) >>
  irule frame_stack_symbolic_plan_own_call >>
  gvs[body_plan_inv_reloc_at_specialize,
      GSYM sym_frame_inv_own_o1_def, sym_steps_mode_at_o1, sym_steps_mode_def,
      sym_frame_inv_own_def, sym_frame_inv_def, asm_sym_rel_own_canonical] >>
  goal_assum (drule_at (Pat `frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog)`)) >>
  goal_assum (drule_at (Pat `body_plan_inv_reloc_at`)) >>
  goal_assum (drule_at (Pat `generate_inst_plan`)) >>
  goal_assum (drule_at (Pat `reorder_plan`)) >>
  goal_assum (drule_at (Pat `asm_steps _ _ _ _ _ = AsmOK _`)) >>
  goal_assum (drule_at (Pat `sym_steps _ _ _ _ = SymOK _`)) >> simp[] >>
  qexistsl [`pc`, `ss`] >> simp[]
QED

Theorem normal_frame_symbolic_plan_from_own[local]:
  asm_static_wf prog /\
  normal_frame_symbolic_plan_own F (SND (compute_label_offsets prog)) env own
    rpolicy unit cpl prog vs0 es0 q ast ss ==>
  normal_frame_symbolic_plan env rpolicy unit cpl prog vs0 es0 q ast ss
Proof
  Cases_on `q` >>
  simp[normal_frame_symbolic_plan_own_def, normal_frame_symbolic_plan_def] >>
  rpt strip_tac >>
  drule frame_stack_symbolic_plan_from_own >> simp[] >> strip_tac >>
  qexistsl [`saved`, `ra`, `rest`, `mem0`, `sentry`, `ret`, `srest`, `labs0`] >> simp[]
  >- (disj1_tac >>
      gvs[active_frame_symbolic_plan_def, active_frame_symbolic_plan_own_def,
          sym_frame_inv_def, sym_frame_inv_own_def, body_plan_inv_reloc_specialize,
          asm_sym_rel_own_canonical] >> metis_tac[]) >>
  disj2_tac >> qexistsl [`entry`, `pc_ret`] >>
  gvs[entry_frame_symbolic_plan_def, entry_frame_symbolic_plan_own_def,
      entry_frame_plan_reloc_specialize, asm_sym_rel_own_canonical]
QED

Theorem frame_stack_symbolic_plan_pop_own_bounded_at[local]:
  frame_stack_symbolic_plan_own sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0
    (f::stk) callee entry cra crest cmem csentry cret csrest clabs /\
  focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  fn_return_state_rel unit.cu_context cpl callee send entry asr /\
  FLOOKUP o2pc (w2n cra) = SOME asr.as_pc /\
  asr.as_stack = REVERSE rv.iret_values ++ crest /\
  asm_sym_rel_own_at sh lo prog env own asr ssr /\
  ssr.sym_stack = MAP Val (REVERSE rv.iret_values) ++ csrest /\
  (!b. context_spill_byte cpl b /\ ~closure_spill_byte unit.cu_context cpl callee.fn_name b ==> FLOOKUP ssr.sym_mem_labels b = FLOOKUP clabs b) /\
  (!b. b IN FDOM ssr.sym_mem_labels ==> context_spill_byte cpl b) /\
  bind_outputs f.cf_inst.inst_outputs rv.iret_values (adopt_return_fmp rv (merge_callee_state f.cf_state send)) = SOME resumed ==>
  ?n fin sfin caller_entry ra rest mem0 sentry ret srest labs0.
    0 < n /\
    asm_steps lo o2pc prog n asr = AsmOK fin /\
    sym_steps_mode_at sh allow_own prog env own n ssr = SymOK sfin /\
    frame_stack_symbolic_plan_own sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0
      stk f.cf_fn caller_entry ra rest mem0 sentry ret srest labs0 /\
    active_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog f.cf_fn
      (resumed with vs_inst_idx := SUC f.cf_state.vs_inst_idx) fin ra rest mem0 ret srest labs0 sfin /\
    n <= LENGTH prog
Proof
  strip_tac >>
  qhdtm_x_assum `frame_stack_symbolic_plan_own`
    (strip_assume_tac o ONCE_REWRITE_RULE [frame_stack_symbolic_plan_own_cases]) >>
  gvs[] >>
  drule body_plan_inv_facts_at >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  drule_all body_plan_inv_static_at >> strip_tac >>
  drule_all body_plan_inv_step_at >>
  disch_then (qx_choosel_then [`next_ops`, `next_ps`, `next_rest`] strip_assume_tac) >>
  drule_all body_operands_le_16 >> strip_tac >>
  drule_all invoke_plan_decompose >>
  disch_then (qx_choosel_then [`decomp_iops`, `decomp_prepared`, `decomp_rops`,
    `decomp_arranged`, `consumed`, `pushed`, `decomp_ret_lbl`, `called`,
    `pops`, `popped`, `opts`, `swapped`] strip_assume_tac) >>
  gvs[] >>
  qhdtm_assum `body_plan_inv_reloc_at`
    (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_at_def]) >>
  `ordered_spill_regions cpl.cp_regions /\ ctx_wf unit.cu_context` by
    fs[codegen_context_obligations_def, context_plan_layout_wf_def] >>
  `callee.fn_name = nm` by
    (drule fmpAnalysisPropsTheory.lookup_function_name >> simp[]) >>
  `fn_directly_calls unit.cu_context f.cf_fn.fn_name callee.fn_name` by
    (qpat_x_assum `callee.fn_name = nm` SUBST1_TAC >>
     drule_all invoke_direct_call >> simp[]) >>
  `~TC (fn_directly_calls unit.cu_context) f.cf_fn.fn_name f.cf_fn.fn_name` by
    (drule_all invoke_context_no_cycle >> simp[]) >>
  drule_at (Pat `emit_input_plan _ _ _ _ = _`) invoke_entry_structural_marked >>
  disch_then drule_all >> strip_tac >>
  `LENGTH rv.iret_values = LENGTH f.cf_inst.inst_outputs` by
    (qpat_x_assum `bind_outputs _ _ _ = SOME _` mp_tac >> simp[bind_outputs_def] >> IF_CASES_TAC >> simp[]) >>
  `ssa_form f.cf_fn` by fs[codegen_ready_fn_def] >>
  `sms.sym_mem_labels = sms.sym_mem_labels` by simp[] >>
  `ssr.sym_stack = MAP Val (REVERSE rv.iret_values) ++ (saved_sym ++ srest)` by simp[APPEND_ASSOC] >>
  drule_at (Pat `sym_frame_inv_own_at`)
    (Q.INST [`scas` |-> `sms`] (SPEC_ALL symFrameInvokeSupportTheory.sym_invoke_return_frame_from_callee_own_at)) >>
  disch_then drule_all >> strip_tac >>
  `ALL_DISTINCT f.cf_inst.inst_outputs` by
    metis_tac[genBlockSimTheory.codegen_ready_inst_outputs_distinct] >>
  `EVERY (\x. ~retpc_var f.cf_fn x) f.cf_inst.inst_outputs` by
    (simp[EVERY_MEM] >> gen_tac >> disch_tac >>
     irule noncopy_output_not_retpc >>
     conj_tac >- fs[codegen_ready_fn_def] >>
     qexists `f.cf_inst` >> simp[]) >>
  `EVERY (\s. case s of SOSpill off => off < dimword (:256)
     | SORestore off => off < dimword (:256) | _ => T) (pops ++ opts)` by
    fs[EVERY_APPEND] >>
  `fn_return_state_rel unit.cu_context cpl callee send mid asr` by
    fs[fn_return_state_rel_def] >>
  `asr.as_pc = ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp (decomp_iops ++ decomp_rops)) + 3` by decide_tac >>
  `asm_block_at prog asr.as_pc
     (execute_plan cpl.cp_initial_fmp (SOLabel cret :: pops ++ opts))` by
    (pop_assum SUBST1_TAC >> pure_rewrite_tac[APPEND] >>
     irule invoke_return_block >> qexists `nm` >>
     qpat_assum `asm_block_at prog ast.as_pc _` mp_tac >> simp[APPEND_ASSOC]) >>

  `1 + LENGTH (execute_plan cpl.cp_initial_fmp (pops ++ opts)) <= LENGTH prog` by
    (qpat_assum `asm_block_at prog asr.as_pc _`
       (mp_tac o MATCH_MP asm_block_at_length) >>
     simp[execute_plan_def, exec_stack_op_def]) >>
  qabbrev_tac `final_ps = release_dead_spills
    (live_vars_at liveness f.cf_state.vs_current_bb (k + 1)) swapped` >>
  `?fin.
     asm_steps lo o2pc prog
       (1 + LENGTH (execute_plan cpl.cp_initial_fmp (pops ++ opts))) asr = AsmOK fin /\
     fn_frame_inv unit.cu_context cpl lo f.cf_fn ra rest mem0 final_ps resumed fin /\
     fin.as_pc = asr.as_pc +
       LENGTH (execute_plan cpl.cp_initial_fmp (SOLabel cret :: (pops ++ opts)))` by
    (irule invoke_return_frame_numeric_exact >>
     simp[] >>
     qpat_assum `fn_frame_inv _ _ _ _ _ _ _ arranged _ mid` (irule_at Any) >>
     qpat_assum `bind_outputs _ _ _ = SOME resumed` (irule_at Any) >>
     qpat_assum `fresh_label _ _ = (cret,called)` (irule_at Any) >>
     qpat_assum `(if _ then _ else _) = (pops,popped)` (irule_at Any) >>
     qpat_assum `(if _ then _ else _) = (opts,swapped)` (irule_at Any) >>
     qpat_assum `r.sr_fn_name = _` (irule_at Any) >>
     qexistsl [`saved`, `callee`, `args`] >> gvs[Abbr `final_ps`, APPEND]) >>
  `!n cs sx sy. asm_sym_rel_own_at sh lo prog env own cs sx /\
    sym_steps_mode_at sh allow_own prog env own n sx = SymOK sy ==>
    ?cy. asm_steps lo o2pc prog n cs = AsmOK cy /\
         asm_sym_rel_own_at sh lo prog env own cy sy` by
    (rpt strip_tac >> irule asmSymModeOwnTheory.asm_sym_steps_mode_sim_at >>
     asm_rewrite_tac[] >> conj_tac
     >- (Cases_on `sh` >> fs[focus_s7_symbolic_context_own_at_def,
                             asmSymTablePropsTheory.asm_static_wf_tbl_of_wf]) >>
     qexistsl_tac [`allow_own`, `sx`] >> asm_rewrite_tac[]) >>
  `spill_alloc_layout_wf called.ps_alloc called.ps_spilled` by
    (drule fnFrameBoundaryInvokeTheory.invoke_called_plan_fields >> simp[]) >>
  `?sfin.
    sym_steps_mode_at sh allow_own prog env own (1 + LENGTH (execute_plan cpl.cp_initial_fmp (pops ++ opts))) ssr = SymOK sfin /\
    sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl f.cf_fn ret srest labs0 final_ps fin sfin` by
    (qpat_x_assum `liveness = liveness_analyze _` SUBST_ALL_TAC >>
     fs[Abbr `final_ps`] >>
     drule_at (Pat `sym_frame_inv_own_at sh _ _ _ _ _ _ _ _ _ _ called asr ssr`)
       (symFrameInvokeSupportTheory.sym_invoke_return_frame_numeric_own_at
        |> Q.INST [`final` |-> `release_dead_spills nl swapped`]
        |> SIMP_RULE (srw_ss()) [EVERY_APPEND, AC ADD_ASSOC ADD_COMM]) >>
     disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `asm_block_at _ _ _`)) >>
     disch_then (drule_at (Pat `(if _ then _ else _) = (_,_)`)) >>
     disch_then (drule_at (Pat `(if _ then _ else _) = (_,_)`)) >>
     disch_then (drule_at (Pat `MEM _ _.cp_regions`)) >>
     disch_then (qspecl_then [`o2pc`, `allow_own`] mp_tac) >>
     metis_tac[ADD_COMM]) >>
  `resumed.vs_labels = f.cf_state.vs_labels /\
   resumed.vs_call_ctx = f.cf_state.vs_call_ctx /\
   resumed.vs_current_bb = f.cf_state.vs_current_bb` by
    (drule invoke_bind_frame_fields >>
     Cases_on `rv.iret_adopt_fmp` >>
     simp[adopt_return_fmp_def, merge_callee_state_def] >>
     disch_then (fn th => once_rewrite_tac [th]) >> simp[]) >>
  `!at. MEM at final_ps.ps_stack \/ at IN FDOM final_ps.ps_spilled ==>
    operand_val (frame_view f.cf_fn ra resumed) lo at =
    operand_val (frame_view f.cf_fn ra resumed) lo (normalize_operand dfg [] at)` by
    (drule_at (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = SOME (_,_)`)
       alias_invoke_return_preserve >>
     disch_then (drule_at (Pat `bind_outputs _ _ _ = SOME _`)) >>
     disch_then (qspecl_then [`lo`, `ra`] mp_tac) >>
     disch_tac >> gen_tac >> disch_tac >>
     first_x_assum irule >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `~is_terminator f.cf_inst.inst_opcode /\
   (!j. ~revert_forward_pair bb k j)` by
    (conj_tac >- simp[is_terminator_def] >>
     gen_tac >> disch_tac >>
     qpat_assum `revert_forward_pair bb k j`
       (assume_tac o CONJUNCT1 o REWRITE_RULE [revert_forward_pair_def]) >>
     drule_at (Pat `get_instruction _ _ = SOME _`)
       fnFrameStepsRevertForwardTheory.rf_forward_instruction_opcode >>
     disch_then (drule_at (Pat `revert_forward_pair _ _ _`)) >> simp[]) >>
  `fin.as_pc = ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp
     (decomp_iops ++ decomp_rops ++
      [SOPushLabel cret; SOPushLabel nm; SOEmit "JUMP"; SOLabel cret] ++ pops ++ opts))` by
    (fs[execute_plan_append, execute_plan_def, exec_stack_op_def] >> decide_tac) >>
  drule body_plan_advance_core_at >>
  disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
  disch_then (qspecl_then [`next_rest`,
    `decomp_iops ++ decomp_rops ++ [SOPushLabel cret; SOPushLabel nm; SOEmit "JUMP"; SOLabel cret] ++ pops ++ opts`,
    `f.cf_inst`] mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >> strip_tac >>
  qexistsl_tac [`1 + LENGTH (execute_plan cpl.cp_initial_fmp (pops ++ opts))`,
    `fin`, `sfin`] >> simp[] >>
  qhdtm_assum `frame_stack_symbolic_plan_own` (irule_at Any) >>
  pure_rewrite_tac[active_frame_symbolic_plan_own_at_def] >>
  qpat_assum `f.cf_state.vs_inst_idx = k` (fn th => rewrite_tac [th]) >>
  first_assum (irule_at Any) >> first_assum ACCEPT_TAC
QED

Theorem frame_stack_symbolic_plan_pop_own_bounded[local]:
  frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0
    (f::stk) callee entry cra crest cmem csentry cret csrest clabs /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  fn_return_state_rel unit.cu_context cpl callee send entry asr /\
  FLOOKUP (build_offset_to_pc prog) (w2n cra) = SOME asr.as_pc /\
  asr.as_stack = REVERSE rv.iret_values ++ crest /\
  asm_sym_rel_own lo prog env own asr ssr /\
  ssr.sym_stack = MAP Val (REVERSE rv.iret_values) ++ csrest /\
  (!b. context_spill_byte cpl b /\ ~closure_spill_byte unit.cu_context cpl callee.fn_name b ==> FLOOKUP ssr.sym_mem_labels b = FLOOKUP clabs b) /\
  (!b. b IN FDOM ssr.sym_mem_labels ==> context_spill_byte cpl b) /\
  bind_outputs f.cf_inst.inst_outputs rv.iret_values (adopt_return_fmp rv (merge_callee_state f.cf_state send)) = SOME resumed ==>
  ?n fin sfin caller_entry ra rest mem0 sentry ret srest labs0.
    0 < n /\
    asm_steps lo (build_offset_to_pc prog) prog n asr = AsmOK fin /\
    sym_steps_mode allow_own prog env own n ssr = SymOK sfin /\
    frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0
      stk f.cf_fn caller_entry ra rest mem0 sentry ret srest labs0 /\
    active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog f.cf_fn
      (resumed with vs_inst_idx := SUC f.cf_state.vs_inst_idx) fin ra rest mem0 ret srest labs0 sfin /\
    n <= LENGTH prog
Proof
  mp_tac (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc prog`]
    frame_stack_symbolic_plan_pop_own_bounded_at) >> simp[]
QED

Theorem frame_stack_symbolic_plan_pop_own[local]:
  frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0
    (f::stk) callee entry cra crest cmem csentry cret csrest clabs /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  fn_return_state_rel unit.cu_context cpl callee send entry asr /\
  FLOOKUP (build_offset_to_pc prog) (w2n cra) = SOME asr.as_pc /\
  asr.as_stack = REVERSE rv.iret_values ++ crest /\
  asm_sym_rel_own lo prog env own asr ssr /\
  ssr.sym_stack = MAP Val (REVERSE rv.iret_values) ++ csrest /\
  (!b. context_spill_byte cpl b /\ ~closure_spill_byte unit.cu_context cpl callee.fn_name b ==> FLOOKUP ssr.sym_mem_labels b = FLOOKUP clabs b) /\
  (!b. b IN FDOM ssr.sym_mem_labels ==> context_spill_byte cpl b) /\
  bind_outputs f.cf_inst.inst_outputs rv.iret_values (adopt_return_fmp rv (merge_callee_state f.cf_state send)) = SOME resumed ==>
  ?n fin sfin caller_entry ra rest mem0 sentry ret srest labs0.
    0 < n /\
    asm_steps lo (build_offset_to_pc prog) prog n asr = AsmOK fin /\
    sym_steps_mode allow_own prog env own n ssr = SymOK sfin /\
    frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0
      stk f.cf_fn caller_entry ra rest mem0 sentry ret srest labs0 /\
    active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog f.cf_fn
      (resumed with vs_inst_idx := SUC f.cf_state.vs_inst_idx) fin ra rest mem0 ret srest labs0 sfin
Proof
  strip_tac >> drule_all frame_stack_symbolic_plan_pop_own_bounded >>
  disch_then (qx_choosel_then [`n`, `fin`, `sfin`, `caller_entry`, `ra`, `rest`,
     `mem0`, `sentry`, `ret`, `srest`, `labs0`] strip_assume_tac) >>
  qexistsl [`n`, `fin`, `sfin`, `caller_entry`, `ra`, `rest`,
     `mem0`, `sentry`, `ret`, `srest`, `labs0`] >> simp[]
QED

Theorem frame_stack_symbolic_plan_pop:
  frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 (f::stk) callee entry cra crest cmem csentry cret csrest clabs /\
  focus_s7_symbolic_context unit prog /\
  fn_return_state_rel unit.cu_context cpl callee send entry asr /\
  FLOOKUP (build_offset_to_pc prog) (w2n cra) = SOME asr.as_pc /\
  asr.as_stack = REVERSE rv.iret_values ++ crest /\
  asm_sym_rel prog env asr ssr /\
  ssr.sym_stack = MAP Val (REVERSE rv.iret_values) ++ csrest /\
  (!b. context_spill_byte cpl b /\ ~closure_spill_byte unit.cu_context cpl callee.fn_name b ==> FLOOKUP ssr.sym_mem_labels b = FLOOKUP clabs b) /\
  (!b. b IN FDOM ssr.sym_mem_labels ==> context_spill_byte cpl b) /\
  bind_outputs f.cf_inst.inst_outputs rv.iret_values (adopt_return_fmp rv (merge_callee_state f.cf_state send)) = SOME resumed ==>
  ?n fin sfin caller_entry ra rest mem0 sentry ret srest labs0.
    0 < n /\
    asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog) prog n asr = AsmOK fin /\
    sym_steps prog env n ssr = SymOK sfin /\
    frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 stk f.cf_fn caller_entry ra rest mem0 sentry ret srest labs0 /\
    active_frame_symbolic_plan env rpolicy unit cpl prog f.cf_fn (resumed with vs_inst_idx := SUC f.cf_state.vs_inst_idx) fin ra rest mem0 ret srest labs0 sfin
Proof
  strip_tac >>
  `asm_static_wf prog /\ focus_s7_symbolic_context_own F unit prog` by
    gvs[focus_s7_symbolic_context_def, focus_s7_symbolic_context_own_def] >>
  drule frame_stack_symbolic_plan_to_own >> simp[] >> strip_tac >>
  `asr.as_code = vs0.vs_code` by
    (qhdtm_assum `fn_return_state_rel` mp_tac >>
     qhdtm_assum `frame_stack_symbolic_plan` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[Once frame_stack_symbolic_plan_cases, fn_return_state_rel_def] >>
     rpt strip_tac >>
     fs[fn_frame_inv_def, context_venom_asm_rel_def, shared_state_rel_def,
        frame_view_def]) >>
  `asm_sym_rel_own (SND (compute_label_offsets prog)) prog env vs0.vs_code asr ssr` by
    simp[asm_sym_rel_own_canonical] >>
  drule_all frame_stack_symbolic_plan_pop_own >>
  disch_then (qx_choosel_then [`n`, `fin`, `sfin`, `caller_entry`, `ra`, `rest`,
    `mem0`, `sentry`, `ret`, `srest`, `labs0`] strip_assume_tac) >>
  qexistsl [`n`, `fin`, `sfin`, `caller_entry`, `ra`, `rest`, `mem0`,
    `sentry`, `ret`, `srest`, `labs0`] >>
  fs[sym_steps_mode_def] >> conj_tac
  >- (drule frame_stack_symbolic_plan_from_own >> simp[]) >>
  qhdtm_x_assum `active_frame_symbolic_plan_own` mp_tac >>
  simp[active_frame_symbolic_plan_own_def, active_frame_symbolic_plan_def,
       body_plan_inv_reloc_specialize, sym_frame_inv_own_def, sym_frame_inv_def,
       asm_sym_rel_own_canonical] >> rpt strip_tac >>
  qhdtm_assum `body_plan_inv_reloc` (irule_at Any) >> simp[]
QED

Triviality symbolic_focus_jump_facts:
  focus_s7_symbolic_context_own_at sh allow_own unit prog ==>
  (if allow_own then label_flow_own_ok_at sh unit.cu_context
   else sh = ShapeO1 /\ label_flow_ok unit.cu_context) /\
  asm_static_wf_tbl prog
Proof
  Cases_on `sh` >> Cases_on `allow_own` >>
  simp[focus_s7_symbolic_context_own_at_def, asm_static_wf_tbl_of_wf]
QED

Theorem body_plan_symbolic_jnz_step_own_bounded_at[local]:
  body_plan_inv_reloc_at sh rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as
      ra pc_ret rest mem0 /\
    k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
    inst.inst_opcode = JNZ /\ step_inst fuel ctx inst vs = OK vs1 /\
    focus_s7_symbolic_context_own_at sh allow_own unit prog /\
    sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps as ss ==>
    ?target n as1 off ss1.
      0 < n /\
      vs1 = jump_to target vs /\ MEM target (get_successors inst) /\
      asm_steps lo o2pc prog n as = AsmOK as1 /\
      fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 as1 /\
      (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
         operand_val (frame_view fn ra vs1) lo at =
         operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
      FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME as1.as_pc /\
      sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
      sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps_after as1 ss1 /\ n <= LENGTH prog
Proof
  strip_tac >>
  drule body_plan_inv_facts_at >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  `inst_shape_ok_at sh inst` by fs[EVERY_MEM] >>
  drule_all jnz_wf_operands_at >> disch_then assume_tac >>
  `is_terminator inst.inst_opcode` by simp[is_terminator_def] >>
  `!c l1 l2. inst.inst_operands = [c; Label l1; Label l2] ==>
       eval_operand c vs = eval_operand c (frame_view fn ra vs)` by
    (rpt strip_tac >> irule jnz_condition_frame_view >> metis_tac[]) >>
  `!t. MEM t (get_successors inst) ==> MEM (AsmLabel t) prog` by
    (rpt strip_tac >> drule_all body_plan_succ_placed_reloc >> strip_tac >>
     metis_tac[placed_nonentry_sym_code_label]) >>
  drule symbolic_focus_jump_facts >> strip_tac >>
  `ctx = unit.cu_context` by fs[body_plan_inv_reloc_at_def] >>
  qpat_x_assum `ctx = unit.cu_context` SUBST_ALL_TAC >>
  drule_all sym_body_jnz_prefix_pointwise_at >>
  disch_then (qx_choosel_then [`n`, `out`, `sout`, `target`, `off`] strip_assume_tac) >>
  qexistsl_tac [`target`, `n`, `out`, `off`, `sout`] >> asm_rewrite_tac[]
QED

Theorem body_plan_symbolic_jnz_step_own_bounded:
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as
      ra pc_ret rest mem0 /\
    k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
    inst.inst_opcode = JNZ /\ step_inst fuel ctx inst vs = OK vs1 /\
    focus_s7_symbolic_context_own allow_own unit prog /\
    sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps as ss ==>
    ?target n as1 off ss1.
      0 < n /\
      vs1 = jump_to target vs /\ MEM target (get_successors inst) /\
      asm_steps lo o2pc prog n as = AsmOK as1 /\
      fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 as1 /\
      (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
         operand_val (frame_view fn ra vs1) lo at =
         operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
      FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME as1.as_pc /\
      sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
      sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps_after as1 ss1 /\ n <= LENGTH prog
Proof
  pure_rewrite_tac[body_plan_inv_reloc_o1_alias_def] >> strip_tac >>
  drule_all (PURE_REWRITE_RULE [focus_s7_symbolic_context_own_at_o1,
      sym_steps_mode_at_o1, GSYM sym_frame_inv_own_o1_def]
    (Q.INST [`sh` |-> `ShapeO1`] body_plan_symbolic_jnz_step_own_bounded_at)) >>
  simp[]
QED

Theorem body_plan_symbolic_jnz_step_own:
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as
      ra pc_ret rest mem0 /\
    k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
    inst.inst_opcode = JNZ /\ step_inst fuel ctx inst vs = OK vs1 /\
    focus_s7_symbolic_context_own allow_own unit prog /\
    sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps as ss ==>
    ?target n as1 off ss1.
      0 < n /\
      vs1 = jump_to target vs /\ MEM target (get_successors inst) /\
      asm_steps lo o2pc prog n as = AsmOK as1 /\
      fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 as1 /\
      (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
         operand_val (frame_view fn ra vs1) lo at =
         operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
      FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME as1.as_pc /\
      sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
      sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps_after as1 ss1
Proof
  disch_then (mp_tac o MATCH_MP (SPEC_ALL body_plan_symbolic_jnz_step_own_bounded)) >>
  disch_then (qx_choosel_then [`target`, `n`, `as1`, `off`, `ss1`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`target`, `n`, `as1`, `off`, `ss1`] >> asm_rewrite_tac[]
QED

Theorem body_plan_symbolic_jnz_step:
  body_plan_inv rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as
      ra pc_ret rest mem0 /\
    k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
    inst.inst_opcode = JNZ /\ step_inst fuel ctx inst vs = OK vs1 /\
    focus_s7_symbolic_context unit prog /\
    sym_frame_inv prog env ctx cpl fn ret srest labs0 ps as ss ==>
    ?target n as1 off ss1.
      0 < n /\
      vs1 = jump_to target vs /\ MEM target (get_successors inst) /\
      asm_steps lo o2pc prog n as = AsmOK as1 /\
      fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 as1 /\
      (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
         operand_val (frame_view fn ra vs1) lo at =
         operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
      FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME as1.as_pc /\
      sym_steps prog env n ss = SymOK ss1 /\
      sym_frame_inv prog env ctx cpl fn ret srest labs0 ps_after as1 ss1
Proof
  strip_tac >>
  `asm_static_wf prog /\ focus_s7_symbolic_context_own F unit prog` by
    gvs[focus_s7_symbolic_context_def, focus_s7_symbolic_context_own_def] >>
  fs[body_plan_inv_reloc_specialize] >>
  qpat_x_assum `lo = SND (compute_label_offsets prog)` SUBST_ALL_TAC >>
  `sym_frame_inv_own (SND (compute_label_offsets prog)) prog env as.as_code
    ctx cpl fn ret srest labs0 ps as ss` by simp[sym_frame_inv_canonical_own] >>
  drule_all body_plan_symbolic_jnz_step_own >>
  disch_then (qx_choosel_then [`target`, `n`, `as1`, `off`, `ss1`] strip_assume_tac) >>
  qexistsl [`target`, `n`, `as1`, `off`, `ss1`] >>
  gvs[sym_frame_inv_canonical_own, sym_steps_mode_def] >> first_assum ACCEPT_TAC
QED

Theorem entry_frame_symbolic_plan_next_own_at[local]:
  entry_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn entry s ast
    ra pc_ret rest mem0 ret srest labs0 ss /\
  s.vs_inst_idx < LENGTH (get_params (HD fn.fn_blocks).bb_instructions) ==>
  ?post.
    step_inst fuel unit.cu_context
      (EL s.vs_inst_idx (get_params (HD fn.fn_blocks).bb_instructions)) s = OK post /\
    entry_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn entry
      (post with vs_inst_idx := SUC s.vs_inst_idx) ast
      ra pc_ret rest mem0 ret srest labs0 ss
Proof
  rw[entry_frame_symbolic_plan_own_at_def] >>
  drule_all entry_frame_plan_next_at >>
  disch_then (qspec_then `fuel` strip_assume_tac) >>
  qexists `post` >> simp[]
QED

Theorem entry_frame_symbolic_plan_next_own:
  entry_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn entry s ast
    ra pc_ret rest mem0 ret srest labs0 ss /\
  s.vs_inst_idx < LENGTH (get_params (HD fn.fn_blocks).bb_instructions) ==>
  ?post.
    step_inst fuel unit.cu_context
      (EL s.vs_inst_idx (get_params (HD fn.fn_blocks).bb_instructions)) s = OK post /\
    entry_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn entry
      (post with vs_inst_idx := SUC s.vs_inst_idx) ast
      ra pc_ret rest mem0 ret srest labs0 ss
Proof
  pure_rewrite_tac[entry_frame_symbolic_plan_own_o1_def] >>
  MATCH_ACCEPT_TAC entry_frame_symbolic_plan_next_own_at
QED

Theorem entry_frame_symbolic_plan_next:
  entry_frame_symbolic_plan env rpolicy unit cpl prog fn entry s ast
    ra pc_ret rest mem0 ret srest labs0 ss /\
  s.vs_inst_idx < LENGTH (get_params (HD fn.fn_blocks).bb_instructions) ==>
  ?post.
    step_inst fuel unit.cu_context
      (EL s.vs_inst_idx (get_params (HD fn.fn_blocks).bb_instructions)) s = OK post /\
    entry_frame_symbolic_plan env rpolicy unit cpl prog fn entry
      (post with vs_inst_idx := SUC s.vs_inst_idx) ast
      ra pc_ret rest mem0 ret srest labs0 ss
Proof
  rw[entry_frame_symbolic_plan_def] >>
  drule_all (Q.INST [`lo` |-> `SND (compute_label_offsets prog)`]
    entry_frame_plan_next_reloc |> REWRITE_RULE [entry_frame_plan_reloc_specialize]) >>
  disch_then (qspec_then `fuel` strip_assume_tac) >>
  qexists `post` >> simp[]
QED

Theorem entry_frame_symbolic_plan_ready_own_bounded_at[local]:
  entry_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn entry s ast
    ra pc_ret rest mem0 ret srest labs0 ss /\
  code_jump_map_ok prog lo o2pc /\
  focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  s.vs_inst_idx = LENGTH (get_params (HD fn.fn_blocks).bb_instructions) ==>
  ?n ast1 ss1.
    0 < n /\
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    active_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn s ast1
      ra rest mem0 ret srest labs0 ss1 /\ n <= LENGTH prog
Proof
  pure_rewrite_tac[entry_frame_symbolic_plan_own_at_def] >> strip_tac >>
  drule symbolic_focus_jump_facts >> strip_tac >>
  qhdtm_x_assum `entry_frame_plan_reloc_at`
    (strip_assume_tac o REWRITE_RULE [entry_frame_plan_reloc_at_def]) >>
  `s.vs_inst_idx = k` by fs[] >>
  `s = entry_bind_pairs
    (entry_param_pairs entry (get_params (HD fn.fn_blocks).bb_instructions)) entry
      with vs_inst_idx := LENGTH (get_params (HD fn.fn_blocks).bb_instructions)` by fs[] >>
  `codegen_ready_fn fn /\ retpc_shape_ok fn /\ opaque_use_ok fn` by
    metis_tac[body_fn_shape_at] >>
  drule_all region_fn_plan >> strip_tac >>
  drule_all entry_block_plan >> strip_tac >>
  `!off. MEM (SOSpill off) param_ops ==> off < dimword (:256)` by
    metis_tac[entry_step_spill_bound] >>
  `asm_block_at prog ast.as_pc
     (execute_plan cpl.cp_initial_fmp
       (SOLabel (HD fn.fn_blocks).bb_label :: param_ops ++ body_ops)) /\
   asm_block_at prog ast.as_pc
     (execute_plan cpl.cp_initial_fmp
       (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))` by
    (qpat_x_assum `asm_block_at _ _ (execute_plan _ r.sr_plan)` mp_tac >>
     qpat_assum `r.sr_plan = _` (fn th => rewrite_tac[th]) >>
     rewrite_tac[execute_plan_append, stackOpSimTheory.asm_block_at_append] >>
     rpt strip_tac >> fs[]) >>
  `ps1.ps_alloc.sa_next_offset <= r.sr_spill_end` by decide_tac >>
  `?ast1 ss1.
    asm_steps lo o2pc prog
      (LENGTH (execute_plan cpl.cp_initial_fmp
        (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))) ast = AsmOK ast1 /\
    ast1.as_pc = ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp
        (SOLabel (HD fn.fn_blocks).bb_label :: param_ops)) /\
    fn_frame_inv unit.cu_context cpl lo fn ra rest ast.as_memory ps1 s ast1 /\
    sym_steps_mode_at sh allow_own prog env own (LENGTH (execute_plan cpl.cp_initial_fmp
        (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))) ss = SymOK ss1 /\
    sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl fn ret srest
      ss.sym_mem_labels ps1 ast1 ss1` by
    (irule sym_entry_prefix_asm_own_at >> simp[] >>
     conj_tac >-
       (goal_assum (drule_at Any) >> simp[] >>
        qexistsl [`cleanup_caller_height (LENGTH unit.cu_context.ctx_functions)
          unit.cu_context (fcg_analyze unit.cu_context) fn.fn_name`,
          `cleanup_growth_table unit.cu_context (fcg_analyze unit.cu_context)`,
          `lbl_ctr`, `r.sr_spill_base`] >> simp[]) >>
     qexists `entry` >> simp[]) >>
  `!at. MEM at ps1.ps_stack \/ at IN FDOM ps1.ps_spilled ==>
    normalize_operand (dfg_build_function fn) [] at = at` by
    (rpt strip_tac >> irule entry_plan_normalize >> simp[] >> metis_tac[]) >>
  drule_at (Pat `codegen_context_obligations _ _ _`)
    (Q.INST [`sh` |-> `sh`] codegen_invoke_targets_retpc_at) >>
  disch_then (drule_at (Pat `unit_shape_ok_at _ _`)) >>
  simp[] >> strip_tac >>
  `!l. FLOOKUP s.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)` by
    gvs[entry_bind_pairs_normal] >>
  `LENGTH (execute_plan cpl.cp_initial_fmp
       (SOLabel (HD fn.fn_blocks).bb_label :: param_ops)) <= LENGTH prog` by
    (qpat_assum `asm_block_at prog ast.as_pc (execute_plan _
       (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))`
       (ACCEPT_TAC o MATCH_MP asm_block_at_length)) >>
  qexistsl [`LENGTH (execute_plan cpl.cp_initial_fmp
    (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))`, `ast1`, `ss1`] >>
  conj_tac >- simp[execute_plan_def, exec_stack_op_def] >>
  simp[active_frame_symbolic_plan_own_at_def] >>
  irule_at Any entry_body_plan_at >> simp[] >>
  qexistsl [`ps_end`, `ps_after`, `ps1`, `pc_ret`, `ast.as_pc`,
    `param_ops`, `lbl_ctr`, `i`, `body_ops`] >>
  gvs[entry_bind_pairs_normal, APPEND] >>
  fs[fn_entry_state_rel_def] >> metis_tac[]
QED

Theorem entry_frame_symbolic_plan_ready_own_bounded:
  entry_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn entry s ast
    ra pc_ret rest mem0 ret srest labs0 ss /\
  code_labels_agree prog lo /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  s.vs_inst_idx = LENGTH (get_params (HD fn.fn_blocks).bb_instructions) ==>
  ?n ast1 ss1.
    0 < n /\
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s ast1
      ra rest mem0 ret srest labs0 ss1 /\ n <= LENGTH prog
Proof
  strip_tac >>
  `code_jump_map_ok prog lo (build_offset_to_pc prog)` by
    (irule code_jump_map_ok_at_static_wf >>
     fs[focus_s7_symbolic_context_own_def, code_labels_agree_def]) >>
  drule_all (PURE_REWRITE_RULE [entry_frame_symbolic_plan_own_at_o1, active_frame_symbolic_plan_own_at_o1, focus_s7_symbolic_context_own_at_o1, sym_steps_mode_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc prog`]
      entry_frame_symbolic_plan_ready_own_bounded_at)) >>
  simp[]
QED

Theorem entry_frame_symbolic_plan_ready_own:
  entry_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn entry s ast
    ra pc_ret rest mem0 ret srest labs0 ss /\
  code_labels_agree prog lo /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  s.vs_inst_idx = LENGTH (get_params (HD fn.fn_blocks).bb_instructions) ==>
  ?n ast1 ss1.
    0 < n /\
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s ast1
      ra rest mem0 ret srest labs0 ss1
Proof
  disch_then (mp_tac o MATCH_MP (SPEC_ALL entry_frame_symbolic_plan_ready_own_bounded)) >>
  disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`n`, `ast1`, `ss1`] >> asm_rewrite_tac[]
QED

Theorem entry_frame_symbolic_plan_ready:
  entry_frame_symbolic_plan env rpolicy unit cpl prog fn entry s ast
    ra pc_ret rest mem0 ret srest labs0 ss /\
  focus_s7_symbolic_context unit prog /\
  s.vs_inst_idx = LENGTH (get_params (HD fn.fn_blocks).bb_instructions) ==>
  ?n ast1 ss1.
    0 < n /\
    asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
      prog n ast = AsmOK ast1 /\
    sym_steps prog env n ss = SymOK ss1 /\
    active_frame_symbolic_plan env rpolicy unit cpl prog fn s ast1
      ra rest mem0 ret srest labs0 ss1
Proof
  strip_tac >>
  `asm_static_wf prog /\ focus_s7_symbolic_context_own F unit prog` by
    gvs[focus_s7_symbolic_context_def, focus_s7_symbolic_context_own_def] >>
  qabbrev_tac `lo0 = SND (compute_label_offsets prog)` >>
  `code_labels_agree prog lo0` by simp[Abbr `lo0`, code_labels_agree_refl] >>
  `entry_frame_symbolic_plan_own lo0 env ast.as_code rpolicy unit cpl prog fn entry s ast
    ra pc_ret rest mem0 ret srest labs0 ss` by
    gvs[Abbr `lo0`, entry_frame_symbolic_plan_own_def, entry_frame_symbolic_plan_def,
        entry_frame_plan_reloc_specialize, asm_sym_rel_own_canonical] >>
  drule_all entry_frame_symbolic_plan_ready_own >>
  disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] strip_assume_tac) >>
  qexistsl [`n`, `ast1`, `ss1`] >>
  gvs[Abbr `lo0`, sym_steps_mode_def, active_frame_symbolic_plan_own_def,
      active_frame_symbolic_plan_def, body_plan_inv_reloc_specialize,
      sym_frame_inv_own_def, sym_frame_inv_def, asm_sym_rel_own_canonical] >>
  metis_tac[]
QED

Theorem body_plan_symbolic_jmp_step_own_bounded_at[local]:
  body_plan_inv_reloc_at sh rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast
      ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = JMP /\ step_inst fuel ctx inst vs = OK vs1 /\
  focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps ast ss ==>
  ?target n ast1 off ss1.
    0 < n /\ vs1 = jump_to target vs /\ MEM target (get_successors inst) /\
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 ast1 /\
    (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
      operand_val (frame_view fn ra vs1) lo at =
      operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
    FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME ast1.as_pc /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps_after ast1 ss1 /\ n <= LENGTH prog
Proof
  strip_tac >>
  drule body_plan_inv_facts_at >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  drule_all jmp_wf_operands >> disch_then assume_tac >>
  `is_terminator inst.inst_opcode` by simp[is_terminator_def] >>
  `!t. MEM t (get_successors inst) ==> MEM (AsmLabel t) prog` by
    (rpt strip_tac >> drule_all body_plan_succ_placed_reloc >> strip_tac >>
     metis_tac[placed_nonentry_sym_code_label]) >>
  drule symbolic_focus_jump_facts >> strip_tac >>
  `ctx = unit.cu_context` by fs[body_plan_inv_reloc_at_def] >>
  qpat_x_assum `ctx = unit.cu_context` SUBST_ALL_TAC >>
  drule_all sym_body_jmp_prefix_pointwise_at >>
  disch_then (qx_choosel_then [`n`, `out`, `sout`, `target`, `off`] strip_assume_tac) >>
  qexistsl_tac [`target`, `n`, `out`, `off`, `sout`] >> asm_rewrite_tac[]
QED

Theorem body_plan_symbolic_jmp_step_own_bounded:
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast
      ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = JMP /\ step_inst fuel ctx inst vs = OK vs1 /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps ast ss ==>
  ?target n ast1 off ss1.
    0 < n /\ vs1 = jump_to target vs /\ MEM target (get_successors inst) /\
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 ast1 /\
    (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
      operand_val (frame_view fn ra vs1) lo at =
      operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
    FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME ast1.as_pc /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps_after ast1 ss1 /\ n <= LENGTH prog
Proof
  pure_rewrite_tac[body_plan_inv_reloc_o1_alias_def] >> strip_tac >>
  drule_all (PURE_REWRITE_RULE [focus_s7_symbolic_context_own_at_o1,
      sym_steps_mode_at_o1, GSYM sym_frame_inv_own_o1_def]
    (Q.INST [`sh` |-> `ShapeO1`] body_plan_symbolic_jmp_step_own_bounded_at)) >>
  simp[]
QED

Theorem body_plan_symbolic_jmp_step_own:
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast
      ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = JMP /\ step_inst fuel ctx inst vs = OK vs1 /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps ast ss ==>
  ?target n ast1 off ss1.
    0 < n /\ vs1 = jump_to target vs /\ MEM target (get_successors inst) /\
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 ast1 /\
    (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
      operand_val (frame_view fn ra vs1) lo at =
      operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
    FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME ast1.as_pc /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps_after ast1 ss1
Proof
  disch_then (mp_tac o MATCH_MP (SPEC_ALL body_plan_symbolic_jmp_step_own_bounded)) >>
  disch_then (qx_choosel_then [`target`, `n`, `ast1`, `off`, `ss1`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`target`, `n`, `ast1`, `off`, `ss1`] >> asm_rewrite_tac[]
QED

Theorem body_plan_symbolic_jmp_step:
  body_plan_inv rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast
      ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = JMP /\ step_inst fuel ctx inst vs = OK vs1 /\
  focus_s7_symbolic_context unit prog /\
  sym_frame_inv prog env ctx cpl fn ret srest labs0 ps ast ss ==>
  ?target n ast1 off ss1.
    0 < n /\ vs1 = jump_to target vs /\ MEM target (get_successors inst) /\
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 ast1 /\
    (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
      operand_val (frame_view fn ra vs1) lo at =
      operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
    FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME ast1.as_pc /\
    sym_steps prog env n ss = SymOK ss1 /\
    sym_frame_inv prog env ctx cpl fn ret srest labs0 ps_after ast1 ss1
Proof
  strip_tac >>
  `asm_static_wf prog /\ focus_s7_symbolic_context_own F unit prog` by
    gvs[focus_s7_symbolic_context_def, focus_s7_symbolic_context_own_def] >>
  fs[body_plan_inv_reloc_specialize] >>
  qpat_x_assum `lo = SND (compute_label_offsets prog)` SUBST_ALL_TAC >>
  `sym_frame_inv_own (SND (compute_label_offsets prog)) prog env ast.as_code
    ctx cpl fn ret srest labs0 ps ast ss` by simp[sym_frame_inv_canonical_own] >>
  drule_all body_plan_symbolic_jmp_step_own >>
  disch_then (qx_choosel_then [`target`, `n`, `ast1`, `off`, `ss1`] strip_assume_tac) >>
  qexistsl [`target`, `n`, `ast1`, `off`, `ss1`] >>
  gvs[sym_frame_inv_canonical_own, sym_steps_mode_def] >> first_assum ACCEPT_TAC
QED

Theorem block_step_symbolic_prefix_own_at[local]:
  ctx = unit.cu_context /\ code_jump_map_ok prog lo o2pc /\
  generate_context_plan ctx = SOME cpl /\ unit_shape_ok_at sh unit /\
  i < LENGTH ctx.ctx_functions /\ EL i ctx.ctx_functions = fn /\
  EL i cpl.cp_regions = r /\ codegen_context_obligations Inv ctx cpl /\
  liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
  cfg = cfg_analyze fn /\ spill_base = r.sr_spill_base /\
  generate_fn_plan_with_cleanup_analyzed liveness dfg cfg ch growth fn
    spill_base lbl_ctr = SOME (fn_ops, ps_end) /\
  fn_ops = r.sr_plan /\ ps_end.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\ bb <> HD fn.fn_blocks /\
  lineage_entry liveness dfg cfg fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) pred bb.bb_label ps /\
  vs.vs_prev_bb = SOME pred /\
  dfs_block_state liveness dfg cfg fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) vs.vs_current_bb ps_dfs /\
  generate_block_plan liveness dfg cfg fn bb ps_dfs = SOME (block_ops, ps_dfs_after) /\
  asm_block_at prog as.as_pc (execute_plan cpl.cp_initial_fmp block_ops) /\
  fn_frame_inv ctx cpl lo fn ra rest mem0 ps vs as /\
  (!at. MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled ==>
    operand_val (frame_view fn ra vs) lo at =
    operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
  eval_phis vs bb.bb_instructions = OK s_phi /\
  focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps as ss ==>
  ?h promised ps_after prefix_ops rest_ops ps1 n as1 ss1.
    n = LENGTH (execute_plan cpl.cp_initial_fmp (SOLabel bb.bb_label :: prefix_ops)) /\
    generate_block_plan liveness dfg cfg fn bb
      (ps with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>) =
      SOME (block_ops, ps_after) /\
    ps_after.ps_alloc = ps_dfs_after.ps_alloc /\
    ps_after.ps_spilled = ps_dfs_after.ps_spilled /\
    (?prefixL prefixD core.
      ps_after.ps_stack = prefixL ++ core /\ ps_dfs_after.ps_stack = prefixD ++ core /\
      (!v. MEM v (live_vars_at liveness bb.bb_label (LENGTH bb.bb_instructions)) ==>
        ~MEM (Var v) prefixL /\ ~MEM (Var v) prefixD)) /\
    block_plan_state liveness dfg cfg fn bb
      (ps with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>)
      (phi_prefix_length bb.bb_instructions) ps1 /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions)
      (phi_prefix_length bb.bb_instructions - LENGTH (get_params bb.bb_instructions))
      (DROP (phi_prefix_length bb.bb_instructions -
             LENGTH (get_params bb.bb_instructions)) (non_param_insts bb))
      ps1 = SOME (rest_ops, ps_after) /\
    block_ops = SOLabel bb.bb_label :: prefix_ops ++ rest_ops /\
    asm_steps lo o2pc prog n as = AsmOK as1 /\
    as1.as_pc = as.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp
                                     (SOLabel bb.bb_label :: prefix_ops)) /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps1
      (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) as1 /\
    (!at. MEM at ps1.ps_stack \/ at IN FDOM ps1.ps_spilled ==>
      operand_val (frame_view fn ra
        (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions)) lo at =
      operand_val (frame_view fn ra
        (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions)) lo
        (normalize_operand dfg [] at)) /\
    create_safe_prefix lo o2pc prog n as /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 ps1 as1 ss1
Proof
  strip_tac >>
  drule_all symFnStepOwnTheory.sym_block_prefix_prepare_at >>
  disch_then (strip_assume_tac o SPEC_ALL) >>
  `MEM fn ctx.ctx_functions /\ fn_shape_ok_at sh fn` by
    (Cases_on `sh` >>
     fs[unit_shape_ok_at_def, unit_shape_ok_def, listTheory.EVERY_EL] >>
     metis_tac[listTheory.MEM_EL]) >>
  `label_flow_own_ok_at sh ctx /\ asm_static_wf_tbl prog` by
    (Cases_on `sh` >> Cases_on `allow_own` >>
     gvs[focus_s7_symbolic_context_own_at_def, asm_static_wf_tbl_of_wf,
         codegenSymOwnRelTheory.label_flow_ok_imp_label_flow_own_ok]) >>
  qpat_assum `block_ops = _` (fn eq =>
    qpat_assum `asm_block_at _ _ _` (mp_tac o REWRITE_RULE [eq])) >>
  rewrite_tac[listTheory.APPEND] >>
  disch_then (mp_then (Pat `asm_block_at _ _ _`) mp_tac sym_label_block_steps_own_at) >>
  disch_then (drule_at (Pat `sym_frame_inv_own_at`)) >>
  disch_then (qspecl_then [`allow_own`, `o2pc`] strip_assume_tac) >>
  drule_at (Pat `generate_block_insts_plan _ _ _ _ _ _ _ _ _ _ _ = _`)
    sym_block_prefix_step_exact_own_at >>
  disch_then (fn th =>
    qpat_assum `sym_frame_inv_own_at sh _ _ _ _ _ _ _ _ _ _ _
      (as with as_pc := as.as_pc + 1) _`
      (mp_then (Pat `sym_frame_inv_own_at`) mp_tac th)) >>
  disch_then (mp_tac o REWRITE_RULE [fn_frame_inv_pc]) >>
  disch_then (drule_at (Pat `fn_frame_inv`)) >>
  disch_then (drule_all o SIMP_RULE pure_ss [asmSemTheory.asm_state_accfupds, combinTheory.K_THM]) >>
  disch_then (qspec_then `allow_own` strip_assume_tac) >>
  `create_safe_prefix lo o2pc prog n (as with as_pc := as.as_pc + 1)` by
    (`fn_frame_inv ctx cpl lo fn ra rest mem0 ps vs
       (as with as_pc := as.as_pc + 1)` by simp[fn_frame_inv_pc] >>
     drule_at (Pat `generate_block_insts_plan _ _ _ _ _ _ _ _ _ _ _ = _`)
       block_prefix_step_reloc >>
     disch_then (fn th =>
       qpat_assum `fn_frame_inv _ _ _ _ _ _ _ _ _ (as with as_pc := as.as_pc + 1)`
         (mp_then (Pat `fn_frame_inv`) mp_tac th)) >>
     disch_then (drule_all o SIMP_RULE pure_ss
       [asmSemTheory.asm_state_accfupds, combinTheory.K_THM]) >>
     disch_then (qspec_then `o2pc` strip_assume_tac) >> gvs[]) >>
  `EL as.as_pc prog = AsmLabel bb.bb_label` by
    (qpat_assum `block_ops = _` (fn eq =>
       qpat_assum `asm_block_at _ as.as_pc (execute_plan _ block_ops)`
         (mp_tac o REWRITE_RULE [eq])) >>
     simp[execute_plan_def, exec_stack_op_def, asm_block_at_cons]) >>
  `create_safe_prefix lo o2pc prog 1 as` by
    (rewrite_tac[arithmeticTheory.ONE, asmRunBoundedTheory.create_safe_prefix_suc] >>
     qpat_assum `EL as.as_pc prog = AsmLabel bb.bb_label`
       (fn th => rewrite_tac[th]) >>
     simp_tac (srw_ss()) [asmRunBoundedTheory.create_safe_def,
                          asmRunBoundedTheory.create_safe_prefix_zero]) >>
  `create_safe_prefix lo o2pc prog (1 + n) as` by
    (irule asmRunBoundedTheory.create_safe_prefix_compose >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexists `as with as_pc := as.as_pc + 1` >> simp[]) >>
  `asm_steps lo o2pc prog (1 + n) as = AsmOK as'` by
    (qpat_assum `asm_steps _ _ _ 1 as = _`
       (fn th => rewrite_tac[MATCH_MP asm_steps_add_ok th]) >> simp[]) >>
  qexistsl [`h`, `promised`, `ps_after`, `clean_ops ++ phi_ops`,
            `body_ops`, `ps1`, `1 + n`, `as'`, `ss'`] >>
  simp[execute_plan_label_length, Once sym_steps_mode_at_add,
       operand_val_frame_view_inst_idx, listTheory.APPEND_ASSOC] >>
  conj_tac
  >- (qexistsl [`prefixL`, `prefixD`, `core`] >> gvs[]) >>
  conj_tac
  >- (rewrite_tac[fnBlockPlanStaticTheory.block_plan_state_def] >>
      qexistsl [`[]`,
        `ps with <|ps_cleanup_height := h; ps_cleanup_promised := promised|>`,
        `clean_ops`, `ps2`, `phi_ops`] >> gvs[]) >>
  gvs[] >> metis_tac[]
QED

Theorem block_step_symbolic_prefix_own[local]:
  ctx = unit.cu_context /\ code_labels_agree prog lo /\
  o2pc = build_offset_to_pc prog /\
  generate_context_plan ctx = SOME cpl /\ unit_shape_ok unit /\
  i < LENGTH ctx.ctx_functions /\ EL i ctx.ctx_functions = fn /\
  EL i cpl.cp_regions = r /\ codegen_context_obligations Inv ctx cpl /\
  liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
  cfg = cfg_analyze fn /\ spill_base = r.sr_spill_base /\
  generate_fn_plan_with_cleanup_analyzed liveness dfg cfg ch growth fn
    spill_base lbl_ctr = SOME (fn_ops, ps_end) /\
  fn_ops = r.sr_plan /\ ps_end.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\ bb <> HD fn.fn_blocks /\
  lineage_entry liveness dfg cfg fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) pred bb.bb_label ps /\
  vs.vs_prev_bb = SOME pred /\
  dfs_block_state liveness dfg cfg fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) vs.vs_current_bb ps_dfs /\
  generate_block_plan liveness dfg cfg fn bb ps_dfs = SOME (block_ops, ps_dfs_after) /\
  asm_block_at prog as.as_pc (execute_plan cpl.cp_initial_fmp block_ops) /\
  fn_frame_inv ctx cpl lo fn ra rest mem0 ps vs as /\
  (!at. MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled ==>
    operand_val (frame_view fn ra vs) lo at =
    operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
  eval_phis vs bb.bb_instructions = OK s_phi /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps as ss ==>
  ?h promised ps_after prefix_ops rest_ops ps1 n as1 ss1.
    n = LENGTH (execute_plan cpl.cp_initial_fmp (SOLabel bb.bb_label :: prefix_ops)) /\
    generate_block_plan liveness dfg cfg fn bb
      (ps with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>) =
      SOME (block_ops, ps_after) /\
    ps_after.ps_alloc = ps_dfs_after.ps_alloc /\
    ps_after.ps_spilled = ps_dfs_after.ps_spilled /\
    (?prefixL prefixD core.
      ps_after.ps_stack = prefixL ++ core /\ ps_dfs_after.ps_stack = prefixD ++ core /\
      (!v. MEM v (live_vars_at liveness bb.bb_label (LENGTH bb.bb_instructions)) ==>
        ~MEM (Var v) prefixL /\ ~MEM (Var v) prefixD)) /\
    block_plan_state liveness dfg cfg fn bb
      (ps with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>)
      (phi_prefix_length bb.bb_instructions) ps1 /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions)
      (phi_prefix_length bb.bb_instructions - LENGTH (get_params bb.bb_instructions))
      (DROP (phi_prefix_length bb.bb_instructions -
             LENGTH (get_params bb.bb_instructions)) (non_param_insts bb))
      ps1 = SOME (rest_ops, ps_after) /\
    block_ops = SOLabel bb.bb_label :: prefix_ops ++ rest_ops /\
    asm_steps lo o2pc prog n as = AsmOK as1 /\
    as1.as_pc = as.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp
                                     (SOLabel bb.bb_label :: prefix_ops)) /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps1
      (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) as1 /\
    (!at. MEM at ps1.ps_stack \/ at IN FDOM ps1.ps_spilled ==>
      operand_val (frame_view fn ra
        (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions)) lo at =
      operand_val (frame_view fn ra
        (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions)) lo
        (normalize_operand dfg [] at)) /\
    create_safe_prefix lo o2pc prog n as /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps1 as1 ss1
Proof
  strip_tac >>
  `code_jump_map_ok prog lo o2pc` by
    (gvs[] >> irule code_jump_map_ok_at_static_wf >>
     fs[focus_s7_symbolic_context_own_def, code_labels_agree_def]) >>
  drule_all (PURE_REWRITE_RULE [unit_shape_ok_at_o1,
      focus_s7_symbolic_context_own_at_o1, GSYM sym_frame_inv_own_o1_def,
      sym_steps_mode_at_o1] (Q.INST [`sh` |-> `ShapeO1`]
        block_step_symbolic_prefix_own_at)) >>
  simp[]
QED

Theorem block_step_symbolic_prefix:
  !unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch growth spill_base
   lbl_ctr fn_ops ps_end bb pred ps ps_dfs block_ops ps_dfs_after vs as Inv
   ra rest mem0 s_phi env ret srest labs0 ss.
    ctx = unit.cu_context /\
    lo = SND (compute_label_offsets prog) /\
    o2pc = build_offset_to_pc prog /\
    generate_context_plan ctx = SOME cpl /\
    unit_shape_ok unit /\
    i < LENGTH ctx.ctx_functions /\
    EL i ctx.ctx_functions = fn /\ EL i cpl.cp_regions = r /\
    codegen_context_obligations Inv ctx cpl /\
    liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
    cfg = cfg_analyze fn /\
    spill_base = r.sr_spill_base /\
    generate_fn_plan_with_cleanup_analyzed liveness dfg cfg ch growth fn
      spill_base lbl_ctr = SOME (fn_ops, ps_end) /\
    fn_ops = r.sr_plan /\
    ps_end.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\
    bb <> HD fn.fn_blocks /\
    lineage_entry liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr)
      pred bb.bb_label ps /\
    vs.vs_prev_bb = SOME pred /\
    dfs_block_state liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr)
      vs.vs_current_bb ps_dfs /\
    generate_block_plan liveness dfg cfg fn bb ps_dfs =
      SOME (block_ops, ps_dfs_after) /\
    asm_block_at prog as.as_pc (execute_plan cpl.cp_initial_fmp block_ops) /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 ps vs as /\
    (!at. MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled ==>
       operand_val (frame_view fn ra vs) lo at =
       operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
    eval_phis vs bb.bb_instructions = OK s_phi /\
    focus_s7_symbolic_context unit prog /\
    sym_frame_inv prog env ctx cpl fn ret srest labs0 ps as ss ==>
    ?h promised ps_after prefix_ops rest_ops ps1 n as1 ss1.
      n = LENGTH (execute_plan cpl.cp_initial_fmp (SOLabel bb.bb_label :: prefix_ops)) /\
      generate_block_plan liveness dfg cfg fn bb
        (ps with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>) =
        SOME (block_ops, ps_after) /\
      ps_after.ps_alloc = ps_dfs_after.ps_alloc /\
      ps_after.ps_spilled = ps_dfs_after.ps_spilled /\
      (?prefixL prefixD core.
         ps_after.ps_stack = prefixL ++ core /\
         ps_dfs_after.ps_stack = prefixD ++ core /\
         (!v. MEM v (live_vars_at liveness bb.bb_label (LENGTH bb.bb_instructions)) ==>
            ~MEM (Var v) prefixL /\ ~MEM (Var v) prefixD)) /\
      block_plan_state liveness dfg cfg fn bb
        (ps with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>)
        (phi_prefix_length bb.bb_instructions) ps1 /\
      generate_block_insts_plan liveness dfg cfg fn bb.bb_label
        (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
        (LENGTH bb.bb_instructions)
        (phi_prefix_length bb.bb_instructions -
         LENGTH (get_params bb.bb_instructions))
        (DROP (phi_prefix_length bb.bb_instructions -
               LENGTH (get_params bb.bb_instructions)) (non_param_insts bb))
        ps1 = SOME (rest_ops, ps_after) /\
      block_ops = SOLabel bb.bb_label :: prefix_ops ++ rest_ops /\
      asm_steps lo o2pc prog n as = AsmOK as1 /\
      as1.as_pc = as.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp
                                       (SOLabel bb.bb_label :: prefix_ops)) /\
      fn_frame_inv ctx cpl lo fn ra rest mem0 ps1
        (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) as1 /\
      (!at. MEM at ps1.ps_stack \/ at IN FDOM ps1.ps_spilled ==>
         operand_val (frame_view fn ra
           (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions)) lo at =
         operand_val (frame_view fn ra
           (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions)) lo
           (normalize_operand dfg [] at)) /\
      create_safe_prefix lo o2pc prog n as /\
      sym_steps prog env n ss = SymOK ss1 /\
      sym_frame_inv prog env ctx cpl fn ret srest labs0 ps1 as1 ss1
Proof
  rpt gen_tac >> strip_tac >>
  `asm_static_wf prog /\ focus_s7_symbolic_context_own F unit prog` by
    gvs[focus_s7_symbolic_context_def, focus_s7_symbolic_context_own_def] >>
  map_every (fn q => qpat_x_assum q SUBST_ALL_TAC)
    [`ctx = unit.cu_context`, `lo = SND (compute_label_offsets prog)`,
     `o2pc = build_offset_to_pc prog`] >>
  `sym_frame_inv_own (SND (compute_label_offsets prog)) prog env as.as_code
     unit.cu_context cpl fn ret srest labs0 ps as ss` by
    simp[sym_frame_inv_canonical_own] >>
  drule_at (Pat `sym_frame_inv_own`) block_step_symbolic_prefix_own >>
  disch_then (drule_at (Pat `focus_s7_symbolic_context_own`)) >>
  disch_then (drule_at (Pat `fn_frame_inv`)) >>
  disch_then (drule_at (Pat `generate_block_plan`)) >>
  disch_then (drule_at (Pat `generate_fn_plan_with_cleanup_analyzed`)) >>
  disch_then (drule_at (Pat `EL _ cpl.cp_regions = _`)) >>
  disch_then (drule_at (Pat `codegen_context_obligations`)) >>
  disch_then (drule_at (Pat `eval_phis`)) >>
  disch_then (drule_at (Pat `lineage_entry`)) >>
  gvs[code_labels_agree_refl, sym_steps_mode_def, sym_frame_inv_canonical_own] >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then
    [`h`, `promised`, `ps_after`, `prefix_ops`, `rest_ops`, `ps1`, `as1`, `ss1`]
    strip_assume_tac) >>
  qexistsl [`h`, `promised`, `ps_after`, `prefix_ops`, `rest_ops`, `ps1`, `as1`, `ss1`] >>
  simp[] >> metis_tac[]
QED

Theorem body_plan_symbolic_jump_next_own_bounded_at[local]:
  body_plan_inv_reloc_at sh rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast
    ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst vs = OK vs1 /\ vs1 = jump_to target vs /\
  MEM target (get_successors inst) /\
  asm_steps lo o2pc prog n ast = AsmOK amid /\
  fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 amid /\
  (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
    operand_val (frame_view fn ra vs1) lo at =
    operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
  FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME amid.as_pc /\
  enters_block fn vs1 s1 /\ focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl fn ret srest labs0 ps_after amid sms ==>
  ?m ast1 ss1.
    asm_steps lo o2pc prog m amid = AsmOK ast1 /\
    sym_steps_mode_at sh allow_own prog env own m sms = SymOK ss1 /\
    active_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn s1 ast1 ra rest mem0
      ret srest labs0 ss1 /\ 0 < m /\ m <= LENGTH prog
Proof
  strip_tac >> drule_all body_plan_jump_entry_at >> strip_tac >>
  drule body_plan_inv_facts_at >> strip_tac >>
  `vs1.vs_current_bb = target /\ vs1.vs_prev_bb = SOME bb.bb_label /\
   vs1.vs_labels = vs.vs_labels /\ vs1.vs_call_ctx = vs.vs_call_ctx` by
    simp[jump_to_def] >>
  `?s_phi. eval_phis vs1 tbb.bb_instructions = OK s_phi /\
           s1 = s_phi with vs_inst_idx := phi_prefix_length tbb.bb_instructions` by
    fs[enters_block_def] >>
  `s_phi.vs_labels = vs1.vs_labels /\
   s_phi.vs_current_bb = vs1.vs_current_bb /\
   s_phi.vs_call_ctx = vs1.vs_call_ctx` by
    (drule eval_phis_only_updates_vs_vars >>
     disch_then (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  qhdtm_assum `body_plan_inv_reloc_at`
    (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_at_def]) >>
  qabbrev_tac `entry_plan = ps_tdfs with
    <| ps_stack := ps_after.ps_stack; ps_spilled := ps_after.ps_spilled |>` >>
  `sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 entry_plan amid sms` by
    (fs[Abbr `entry_plan`, sym_frame_inv_own_at_def, sym_kinds_ok_at_def]) >>
  qpat_assum `sym_frame_inv_own_at sh lo prog env own ctx cpl fn ret srest labs0 entry_plan amid sms`
    (mp_then (Pat `sym_frame_inv_own_at`) mp_tac block_step_symbolic_prefix_own_at) >>
  disch_then (drule_at (Pat `focus_s7_symbolic_context_own_at`)) >>
  disch_then (fn th => qpat_assum `generate_block_plan _ _ _ _ tbb ps_tdfs = _`
    (mp_then (Pat `generate_block_plan`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `fn_frame_inv _ _ _ _ _ _ _ entry_plan vs1 amid`
    (mp_then (Pat `fn_frame_inv`) mp_tac th)) >>
  disch_then (drule_at (Pat `generate_fn_plan_with_cleanup_analyzed`)) >>
  disch_then (drule_at (Pat `EL _ cpl.cp_regions = _`)) >>
  disch_then (drule_at (Pat `codegen_context_obligations`)) >>
  disch_then (drule_at (Pat `eval_phis`)) >>
  disch_then (qspecl_then [`bb.bb_label`, `o2pc`] mp_tac) >>
  (impl_tac >- (gvs[Abbr `entry_plan`] >> metis_tac[])) >>
  disch_then (qx_choosel_then [`h_next`, `promised_next`, `pa_next`,
    `prefix_next`, `rest_next`, `ps_next`, `m`, `ast1`, `ss1`] strip_assume_tac) >>
  suspend "pack_successor"
QED

Resume body_plan_symbolic_jump_next_own_bounded_at[pack_successor]:
  `lineage_state liveness dfg cfg fn
     (init_cleanup_plan_state ch growth spill_base lbl_ctr)
     tbb.bb_label entry_plan` by
    (irule fnPlanLineageTheory.lineage_entry_lineage_state >> simp[] >> metis_tac[]) >>
  `!a b. revert_forward_pair tbb a b ==>
         phi_prefix_length tbb.bb_instructions <= a \/
         b < phi_prefix_length tbb.bb_instructions` by
    metis_tac[revert_forward_pair_past_phis] >>
  map_every (fn q => qpat_x_assum q SUBST_ALL_TAC)
    [`ctx = unit.cu_context`] >>
  `m <= LENGTH prog` by
    (qpat_assum `asm_block_at prog amid.as_pc (execute_plan _ tops)`
       (mp_tac o MATCH_MP asm_block_at_length) >>
     qpat_assum `tops = _` (fn th => rewrite_tac[th]) >>
     simp[GSYM APPEND, execute_plan_append] >> decide_tac) >>
  qexistsl_tac [`m`, `ast1`, `ss1`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- simp[execute_plan_label_length] >>
  simp[active_frame_symbolic_plan_own_at_def] >>
  qexistsl_tac [`i`, `r`, `liveness`, `dfg`, `cfg`, `ch`, `growth`,
    `spill_base`, `lbl_ctr`, `fn_ops`, `ps_end`, `tbb`, `entry_plan`,
    `h_next`, `promised_next`, `ps_tdfs`, `tops`, `tafter`, `pa_next`,
    `prefix_next`, `rest_next`, `phi_prefix_length tbb.bb_instructions`,
    `ps_next`, `amid.as_pc`, `pc_ret`] >>
  simp[body_plan_inv_reloc_at_def] >>
  conj_tac >- gvs[] >>
  conj_tac >- gvs[] >>
  conj_tac >- (qexistsl_tac [`prefixL'`, `prefixD'`, `core'`] >> gvs[] >> metis_tac[]) >>
  gvs[]
QED

Finalise body_plan_symbolic_jump_next_own_bounded_at[local]

Theorem body_plan_symbolic_jump_next_own_bounded[local]:
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast
    ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst vs = OK vs1 /\ vs1 = jump_to target vs /\
  MEM target (get_successors inst) /\
  asm_steps lo o2pc prog n ast = AsmOK amid /\
  fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 amid /\
  (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
    operand_val (frame_view fn ra vs1) lo at =
    operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
  FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME amid.as_pc /\
  enters_block fn vs1 s1 /\ focus_s7_symbolic_context_own allow_own unit prog /\
  sym_frame_inv_own lo prog env own unit.cu_context cpl fn ret srest labs0 ps_after amid sms ==>
  ?m ast1 ss1.
    asm_steps lo o2pc prog m amid = AsmOK ast1 /\
    sym_steps_mode allow_own prog env own m sms = SymOK ss1 /\
    active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s1 ast1 ra rest mem0
      ret srest labs0 ss1 /\ 0 < m /\ m <= LENGTH prog
Proof
  pure_rewrite_tac[body_plan_inv_reloc_o1_alias_def] >> strip_tac >>
  drule_all (PURE_REWRITE_RULE [focus_s7_symbolic_context_own_at_o1,
      GSYM sym_frame_inv_own_o1_def, active_frame_symbolic_plan_own_at_o1,
      sym_steps_mode_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`] body_plan_symbolic_jump_next_own_bounded_at)) >>
  simp[]
QED

Theorem body_plan_symbolic_jump_next_own[local]:
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast
    ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst vs = OK vs1 /\ vs1 = jump_to target vs /\
  MEM target (get_successors inst) /\
  asm_steps lo o2pc prog n ast = AsmOK amid /\
  fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 amid /\
  (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
    operand_val (frame_view fn ra vs1) lo at =
    operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
  FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME amid.as_pc /\
  enters_block fn vs1 s1 /\ focus_s7_symbolic_context_own allow_own unit prog /\
  sym_frame_inv_own lo prog env own unit.cu_context cpl fn ret srest labs0 ps_after amid sms ==>
  ?m ast1 ss1.
    asm_steps lo o2pc prog m amid = AsmOK ast1 /\
    sym_steps_mode allow_own prog env own m sms = SymOK ss1 /\
    active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s1 ast1 ra rest mem0
      ret srest labs0 ss1 /\ 0 < m
Proof
  disch_then (mp_tac o MATCH_MP (SPEC_ALL body_plan_symbolic_jump_next_own_bounded)) >>
  disch_then (qx_choosel_then [`m`, `ast1`, `ss1`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`m`, `ast1`, `ss1`] >> asm_rewrite_tac[]
QED

Theorem body_plan_symbolic_jump_next:
  body_plan_inv rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast
      ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst vs = OK vs1 /\ vs1 = jump_to target vs /\
  MEM target (get_successors inst) /\
  asm_steps lo o2pc prog n ast = AsmOK amid /\
  fn_frame_inv ctx cpl lo fn ra rest mem0 ps_after vs1 amid /\
  (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
     operand_val (frame_view fn ra vs1) lo at =
     operand_val (frame_view fn ra vs1) lo (normalize_operand dfg [] at)) /\
  FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME amid.as_pc /\
  enters_block fn vs1 s1 /\ focus_s7_symbolic_context unit prog /\
  sym_frame_inv prog env unit.cu_context cpl fn ret srest labs0 ps_after amid sms ==>
  ?m ast1 ss1.
    asm_steps lo o2pc prog m amid = AsmOK ast1 /\
    sym_steps prog env m sms = SymOK ss1 /\
    active_frame_symbolic_plan env rpolicy unit cpl prog fn s1 ast1 ra rest mem0
      ret srest labs0 ss1
Proof
  strip_tac >>
  `asm_static_wf prog /\ focus_s7_symbolic_context_own F unit prog` by
    gvs[focus_s7_symbolic_context_def, focus_s7_symbolic_context_own_def] >>
  fs[body_plan_inv_reloc_specialize] >>
  qpat_x_assum `lo = SND (compute_label_offsets prog)` SUBST_ALL_TAC >>
  `sym_frame_inv_own (SND (compute_label_offsets prog)) prog env amid.as_code
    unit.cu_context cpl fn ret srest labs0 ps_after amid sms` by
    simp[sym_frame_inv_canonical_own] >>
  drule_at (Pat `sym_frame_inv_own`) body_plan_symbolic_jump_next_own >>
  disch_then (drule_at (Pat `focus_s7_symbolic_context_own`)) >>
  disch_then (drule_at (Pat `body_plan_inv_reloc`)) >>
  disch_then (drule_at (Pat `step_inst`)) >>
  disch_then (drule_at (Pat `asm_steps`)) >>
  disch_then (drule_at (Pat `FLOOKUP lo _ = _`)) >>
  disch_then (qspecl_then [`target`, `s1`] mp_tac) >>
  (impl_tac >- (qpat_x_assum `vs1 = jump_to target vs` SUBST_ALL_TAC >>
                rpt conj_tac >> simp[] >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`m`, `ast1`, `ss1`] strip_assume_tac) >>
  qexistsl [`m`, `ast1`, `ss1`] >>
  gvs[sym_steps_mode_def, active_frame_symbolic_plan_def, active_frame_symbolic_plan_own_def,
      body_plan_inv_reloc_specialize, sym_frame_inv_canonical_own] >> metis_tac[]
QED

Theorem active_frame_symbolic_plan_to_own[local]:
  active_frame_symbolic_plan env rpolicy unit cpl prog fn s ast ra rest mem0 ret srest labs0 ss /\
  asm_static_wf prog ==>
  active_frame_symbolic_plan_own (SND (compute_label_offsets prog)) env s.vs_code
    rpolicy unit cpl prog fn s ast ra rest mem0 ret srest labs0 ss
Proof
  strip_tac >> fs[active_frame_symbolic_plan_def] >>
  `ast.as_code = s.vs_code` by
    fs[body_plan_inv_def, fn_frame_inv_def, context_venom_asm_rel_def,
       shared_state_rel_def, frame_view_def] >>
  rfs[body_plan_inv_reloc_specialize] >>
  simp[active_frame_symbolic_plan_own_def] >>
  goal_assum (drule_at (Pat `body_plan_inv_reloc`)) >>
  gvs[sym_frame_inv_def, sym_frame_inv_own_def, asm_sym_rel_own_canonical]
QED

Theorem active_frame_symbolic_block_progress_own_bounded_at[local]:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan_own sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  ~in_revert_forward fn s /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  focus_s7_symbolic_guard_own_at sh lo cpl fn inst s /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) (SOME (OriginBlock fuel post))
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own_at sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    0 < n /\ n <= 2 * LENGTH prog
Proof
  strip_tac >>
  qpat_x_assum `joint_transition _ _ _ _` mp_tac >>
  simp[Once joint_transition_cases] >> rpt strip_tac >> gvs[] >>
  qhdtm_assum `active_frame_symbolic_plan_own_at`
    (strip_assume_tac o REWRITE_RULE [active_frame_symbolic_plan_own_at_def]) >>
  drule_all body_plan_active_inst_at >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  `?target n amid off sms.
    0 < n /\ post = jump_to target s /\ MEM target (get_successors inst) /\
    asm_steps lo o2pc prog n ast = AsmOK amid /\
    fn_frame_inv unit.cu_context cpl lo fn ra rest mem0 ps_after post amid /\
    (!at. MEM at ps_after.ps_stack \/ at IN FDOM ps_after.ps_spilled ==>
       operand_val (frame_view fn ra post) lo at =
       operand_val (frame_view fn ra post) lo (normalize_operand dfg [] at)) /\
    FLOOKUP lo target = SOME off /\ FLOOKUP o2pc off = SOME amid.as_pc /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK sms /\
    sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl fn ret srest labs0 ps_after amid sms /\
    n <= LENGTH prog` by
    (Cases_on `inst.inst_opcode = JMP`
     >- (drule_all body_plan_symbolic_jmp_step_own_bounded_at >> metis_tac[]) >>
     Cases_on `inst.inst_opcode = JNZ`
     >- (drule_all body_plan_symbolic_jnz_step_own_bounded_at >> metis_tac[]) >>
     `inst.inst_opcode = DJMP` by metis_tac[step_ok_terminator_jump] >>
     `sh = ShapeO2` by
       metis_tac[djmpStepFactsTheory.inst_shape_ok_at_djmp] >>
     qpat_x_assum `sh = ShapeO2` SUBST_ALL_TAC >>
     fs[REFL_CLAUSE, IMP_CLAUSES] >>
     drule_all body_plan_symbolic_djmp_step_own >> metis_tac[]) >>
  suspend "paired_boundary"
QED

Resume active_frame_symbolic_block_progress_own_bounded_at[paired_boundary]:
  rpt strip_tac >>
  drule_all body_plan_symbolic_jump_next_own_bounded_at >>
  disch_then (qx_choosel_then [`next_n`, `next_as`, `next_ss`] strip_assume_tac) >>
  qexistsl_tac [`n + next_n`, `next_as`, `next_ss`] >>
  conj_tac
  >- (irule blockSimHelpersTheory.asm_steps_compose_ok >> qexists_tac `amid` >> simp[]) >>
  conj_tac
  >- (irule sym_steps_mode_at_compose >> qexists_tac `sms` >> simp[]) >>
  reverse conj_tac >- (conj_tac >> decide_tac) >>
  simp[normal_frame_symbolic_plan_own_at_def] >>
  qexistsl_tac [`saved`, `ra`, `rest`, `mem0`, `sentry`, `ret`, `srest`, `labs0`] >>
  simp[]
QED

Finalise active_frame_symbolic_block_progress_own_bounded_at[local]

Theorem active_frame_symbolic_ret_boundary_own_bounded_at[local]:
  frame_stack_symbolic_plan_own sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn entry ra rest mem0 sentry ret srest labs0 /\
  frame_history vs0 unit.cu_context stk PG G tn fn inst s hs history /\
  active_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn s ast ra rest mem0 ret srest labs0 ss /\
  active_inst fn inst s /\ inst.inst_opcode = RET /\
  focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  step_inst fuel unit.cu_context inst s = IntRet rv send ==>
  ?n asr ssr.
    asm_steps lo o2pc prog n ast = AsmOK asr /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ssr /\
    FLOOKUP o2pc (w2n ra) = SOME asr.as_pc /\
    asr.as_stack = REVERSE rv.iret_values ++ rest /\
    fn_return_state_rel unit.cu_context cpl fn send entry asr /\
    asm_sym_rel_own_at sh lo prog env own asr ssr /\
    ssr.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
    (!b. context_spill_byte cpl b /\ ~closure_spill_byte unit.cu_context cpl fn.fn_name b ==> FLOOKUP ssr.sym_mem_labels b = FLOOKUP labs0 b) /\
    (!b. b IN FDOM ssr.sym_mem_labels ==> context_spill_byte cpl b) /\
    n <= LENGTH prog
Proof
  rpt strip_tac >>
  `mem0 = entry.as_memory /\
   (entry.as_call_ctx, entry.as_tx_ctx, entry.as_block_ctx,
    entry.as_code, entry.as_prev_hashes) =
   (vs0.vs_call_ctx, vs0.vs_tx_ctx, vs0.vs_block_ctx,
    vs0.vs_code, vs0.vs_prev_hashes)` by
    (qhdtm_assum `frame_stack_symbolic_plan_own` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[Once frame_stack_symbolic_plan_own_cases] >> rpt strip_tac >>
     fs[fn_entry_state_rel_def, shared_state_rel_def, fn_frame_inv_def,
        contextCodegenRelTheory.context_venom_asm_rel_def, frame_view_def] >>
     qpat_x_assum `setup_callee _ _ _ = SOME _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [setup_callee_def, AllCaseEqs()]) >>
     qpat_x_assum `_ = cvs` (assume_tac o SYM) >> simp[]) >>
  drule symbolic_focus_jump_facts >> strip_tac >>
  fs[active_frame_symbolic_plan_own_at_def] >>
  `code_jump_map_ok prog lo o2pc` by fs[body_plan_inv_reloc_at_def] >>
  drule_all body_plan_active_inst_at >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  drule body_plan_inv_facts_at >> strip_tac >>
  drule_all body_plan_inv_static_at >> strip_tac >>
  drule_all body_plan_inv_step_at >> strip_tac >>
  drule_all fnBlockBodyTheory.body_operands_le_16 >> strip_tac >>
  `MEM inst (fn_insts (reachable_fn fn))` by
    (irule reachable_fn_mem_inst >> metis_tac[body_plan_inv_reloc_at_def]) >>
  `ps'.ps_stack = []` by metis_tac[] >>
  drule body_plan_inv_equiv_at >> disch_then drule >> disch_then drule >> strip_tac >>
  qhdtm_assum `body_plan_inv_reloc_at` (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_at_def]) >>
  `fn_shape_ok_at sh fn` by
    (Cases_on `sh` >> fs[unit_shape_ok_at_def, unit_shape_ok_def, EVERY_MEM]) >>
  drule_at (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`)
    symControlRetDischargeOwnTheory.sym_ret_frame_sim_deep_bounded_own_at >>
  disch_then (drule_at (Pat `sym_frame_inv_own_at`)) >>
  disch_then (drule_at (Pat `fn_frame_inv`)) >>
  disch_then (drule_at (Pat `generated_plan_state_wf_marked`)) >>
  disch_then (drule_at (Pat `code_jump_map_ok`)) >>
  simp[] >>
  disch_then (qspecl_then [`allow_own`, `fuel`, `pc_ret`]
    (drule_at (Pat `step_inst _ _ _ _ = _`))) >>
  disch_then (qspec_then `allow_own` mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> (gvs[]))) >> strip_tac >>
  drule_all ret_source_frame_boundary >>
  disch_then (qspec_then `ra` strip_assume_tac) >>
  drule frame_history_readonly >> strip_tac >>
  qexistsl [`n`, `out`, `sout`] >>
  simp[] >>
  fs[fn_return_state_rel_def, shared_state_rel_def] >> metis_tac[]
QED

Theorem active_frame_symbolic_ret_boundary_own_bounded[local]:
  frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn entry ra rest mem0 sentry ret srest labs0 /\
  frame_history vs0 unit.cu_context stk PG G tn fn inst s hs history /\
  active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s ast ra rest mem0 ret srest labs0 ss /\
  active_inst fn inst s /\ inst.inst_opcode = RET /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  step_inst fuel unit.cu_context inst s = IntRet rv send ==>
  ?n asr ssr.
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK asr /\
    sym_steps_mode allow_own prog env own n ss = SymOK ssr /\
    FLOOKUP (build_offset_to_pc prog) (w2n ra) = SOME asr.as_pc /\
    asr.as_stack = REVERSE rv.iret_values ++ rest /\
    fn_return_state_rel unit.cu_context cpl fn send entry asr /\
    asm_sym_rel_own lo prog env own asr ssr /\
    ssr.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
    (!b. context_spill_byte cpl b /\ ~closure_spill_byte unit.cu_context cpl fn.fn_name b ==> FLOOKUP ssr.sym_mem_labels b = FLOOKUP labs0 b) /\
    (!b. b IN FDOM ssr.sym_mem_labels ==> context_spill_byte cpl b) /\
    n <= LENGTH prog
Proof
  strip_tac >>
  drule_all (PURE_REWRITE_RULE
    [focus_s7_symbolic_context_own_at_o1, active_frame_symbolic_plan_own_at_o1, sym_steps_mode_at_o1, asm_sym_rel_own_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc prog`]
      active_frame_symbolic_ret_boundary_own_bounded_at)) >>
  simp[]
QED

Theorem active_frame_symbolic_ret_boundary_own[local]:
  frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn entry ra rest mem0 sentry ret srest labs0 /\
  frame_history vs0 unit.cu_context stk PG G tn fn inst s hs history /\
  active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s ast ra rest mem0 ret srest labs0 ss /\
  active_inst fn inst s /\ inst.inst_opcode = RET /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  step_inst fuel unit.cu_context inst s = IntRet rv send ==>
  ?n asr ssr.
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK asr /\
    sym_steps_mode allow_own prog env own n ss = SymOK ssr /\
    FLOOKUP (build_offset_to_pc prog) (w2n ra) = SOME asr.as_pc /\
    asr.as_stack = REVERSE rv.iret_values ++ rest /\
    fn_return_state_rel unit.cu_context cpl fn send entry asr /\
    asm_sym_rel_own lo prog env own asr ssr /\
    ssr.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
    (!b. context_spill_byte cpl b /\ ~closure_spill_byte unit.cu_context cpl fn.fn_name b ==> FLOOKUP ssr.sym_mem_labels b = FLOOKUP labs0 b) /\
    (!b. b IN FDOM ssr.sym_mem_labels ==> context_spill_byte cpl b)
Proof
  strip_tac >> drule_all active_frame_symbolic_ret_boundary_own_bounded >>
  disch_then (qx_choosel_then [`n`, `asr`, `ssr`] strip_assume_tac) >>
  qexistsl [`n`, `asr`, `ssr`] >> simp[]
QED

Theorem active_frame_symbolic_ret_boundary:
  frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 stk fn entry ra rest mem0 sentry ret srest labs0 /\
  frame_history vs0 unit.cu_context stk PG G tn fn inst s hs history /\
  active_frame_symbolic_plan env rpolicy unit cpl prog fn s ast ra rest mem0 ret srest labs0 ss /\
  active_inst fn inst s /\ inst.inst_opcode = RET /\
  focus_s7_symbolic_context unit prog /\
  step_inst fuel unit.cu_context inst s = IntRet rv send ==>
  ?n asr ssr.
    asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog) prog n ast = AsmOK asr /\
    sym_steps prog env n ss = SymOK ssr /\
    FLOOKUP (build_offset_to_pc prog) (w2n ra) = SOME asr.as_pc /\
    asr.as_stack = REVERSE rv.iret_values ++ rest /\
    fn_return_state_rel unit.cu_context cpl fn send entry asr /\
    asm_sym_rel prog env asr ssr /\
    ssr.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
    (!b. context_spill_byte cpl b /\ ~closure_spill_byte unit.cu_context cpl fn.fn_name b ==> FLOOKUP ssr.sym_mem_labels b = FLOOKUP labs0 b) /\
    (!b. b IN FDOM ssr.sym_mem_labels ==> context_spill_byte cpl b)
Proof
  strip_tac >>
  `asm_static_wf prog /\ focus_s7_symbolic_context_own F unit prog` by
    gvs[focus_s7_symbolic_context_def, focus_s7_symbolic_context_own_def] >>
  drule frame_stack_symbolic_plan_to_own >> simp[] >> strip_tac >>
  drule_all active_frame_symbolic_plan_to_own >> strip_tac >>
  drule frame_history_readonly >> strip_tac >>
  gvs[] >>
  drule_all active_frame_symbolic_ret_boundary_own >>
  disch_then (qx_choosel_then [`n`, `asr`, `ssr`] strip_assume_tac) >>
  qexistsl [`n`, `asr`, `ssr`] >>
  gvs[sym_steps_mode_def, asm_sym_rel_own_canonical]
QED

Theorem active_frame_symbolic_return_progress_own_bounded_at[local]:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan_own sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h)
    (SOME (OriginResume fuel fn inst s retv send post))
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own_at sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    0 < n /\ n <= 2 * LENGTH prog
Proof
  strip_tac >>
  `frame_history vs0 unit.cu_context stk PG G tn fn inst s
    (MAP origin_observations hs) (origin_observations h)` by
    (fs[joint_config_reachable_def] >>
     drule joint_origin_history_projection >> simp[]) >>
  qpat_x_assum `joint_transition _ _ _ _` mp_tac >>
  simp[joint_transition_return] >> rpt strip_tac >> gvs[] >>
  `inst.inst_opcode = RET` by
    (qhdtm_assum `active_frame_symbolic_plan_own_at`
       (strip_assume_tac o REWRITE_RULE [active_frame_symbolic_plan_own_at_def]) >>
     drule_all body_plan_active_inst_at >> strip_tac >>
     drule_all body_plan_inv_inst_at >> strip_tac >>
     metis_tac[codegen_ready_intret_opcode]) >>
  drule_all active_frame_symbolic_ret_boundary_own_bounded_at >>
  disch_then (qx_choosel_then [`nr`, `asr`, `ssr`] strip_assume_tac) >>
  drule_all frame_stack_symbolic_plan_pop_own_bounded_at >>
  disch_then (qx_choosel_then [`nc`, `fin`, `sfin`, `caller_entry`, `caller_ra`,
    `caller_rest`, `caller_mem0`, `caller_sentry`, `caller_ret`, `caller_srest`,
    `caller_labs0`] strip_assume_tac) >>
  qexistsl_tac [`nr + nc`, `fin`, `sfin`] >>
  rpt conj_tac
  >- (irule blockSimHelpersTheory.asm_steps_compose_ok >> qexists `asr` >> simp[])
  >- (irule sym_steps_mode_at_compose >> qexists `ssr` >> simp[])
  >- (simp[normal_frame_symbolic_plan_own_at_def] >> metis_tac[])
  >- decide_tac
  >> decide_tac
QED

Theorem active_frame_symbolic_return_progress_own_bounded[local]:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h)
    (SOME (OriginResume fuel fn inst s retv send post))
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    0 < n /\ n <= 2 * LENGTH prog
Proof
  strip_tac >>
  drule_all (PURE_REWRITE_RULE
    [focus_s7_symbolic_context_own_at_o1, active_frame_symbolic_plan_own_at_o1, normal_frame_symbolic_plan_own_at_o1, sym_steps_mode_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc prog`]
      active_frame_symbolic_return_progress_own_bounded_at)) >>
  simp[]
QED

Theorem active_frame_symbolic_return_progress_own[local]:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h)
    (SOME (OriginResume fuel fn inst s retv send post))
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    0 < n
Proof
  strip_tac >> drule_all active_frame_symbolic_return_progress_own_bounded >>
  disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] strip_assume_tac) >>
  qexistsl [`n`, `ast1`, `ss1`] >> simp[]
QED

Theorem active_frame_symbolic_return_progress:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan env rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  ~in_revert_forward fn s /\
  env = asm_data_env prog vs0.vs_code /\
  focus_s7_symbolic_context unit prog /\
  focus_s7_symbolic_guard prog cpl fn inst s /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h)
    (SOME (OriginResume fuel fn inst s retv send post))
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
      prog n ast = AsmOK ast1 /\
    sym_steps prog env n ss = SymOK ss1 /\
    normal_frame_symbolic_plan env rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    (0 < n \/
     (n = 0 /\ inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
      stk' = stk /\ fn' = fn /\ t.vs_current_bb = s.vs_current_bb /\
      t.vs_inst_idx = SUC s.vs_inst_idx /\
      ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        LENGTH bb.bb_instructions - t.vs_inst_idx <
          LENGTH bb.bb_instructions - s.vs_inst_idx))
Proof
  strip_tac >>
  `asm_static_wf prog /\ focus_s7_symbolic_context_own F unit prog` by
    gvs[focus_s7_symbolic_context_def, focus_s7_symbolic_context_own_def] >>
  drule frame_stack_symbolic_plan_to_own >> simp[] >> strip_tac >>
  `s.vs_code = vs0.vs_code` by
    (fs[joint_config_reachable_def] >>
     drule joint_origin_history_projection >> strip_tac >>
     drule frame_history_readonly >> simp[]) >>
  drule_all active_frame_symbolic_plan_to_own >> strip_tac >>
  gvs[] >>
  drule_all active_frame_symbolic_return_progress_own >>
  disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] strip_assume_tac) >>
  qexistsl [`n`, `ast1`, `ss1`] >>
  gvs[sym_steps_mode_def] >> metis_tac[normal_frame_symbolic_plan_from_own]
QED

Theorem body_plan_symbolic_call_prepare_own_at[local]:
  body_plan_inv_reloc_at sh rpolicy unit cpl prog unit.cu_context lo o2pc
    i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 s ast ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = INVOKE /\ inst.inst_operands = Label nm :: arg_ops /\
  generate_inst_plan liveness dfg cfg fn inst
    (live_vars_at liveness bb.bb_label (k + 1)) (bb_is_halting bb)
    (k + 1 < LENGTH bb.bb_instructions /\
     is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
    bb.bb_label ps = SOME (ops, ps') /\
  emit_input_plan INVOKE (compute_operands inst)
    (live_vars_at liveness bb.bb_label (k + 1)) ps = (iops, prepared) /\
  reorder_plan dfg (compute_operands inst) prepared = (rops, arranged) /\
  ops = iops ++ rops ++ post /\
  r.sr_spill_base <= arranged.ps_alloc.sa_spill_base /\
  arranged.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  asm_static_wf_tbl prog /\
  sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl fn ret srest labs0 ps ast ss /\
  asm_steps lo o2pc prog (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ast = AsmOK mid ==>
  ?sms. sym_steps_mode_at sh allow_own prog env own (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ss = SymOK sms /\
    sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl fn ret srest labs0 arranged mid sms
Proof
  rpt strip_tac >>
  drule body_plan_inv_facts_at >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  drule_all fnBlockBodyTheory.body_operands_le_16 >> strip_tac >>
  drule_all body_plan_inv_static_at >> strip_tac >>
  drule_all body_plan_inv_step_at >> strip_tac >> fs[] >>
  `unit_shape_ok_at sh unit /\ dfg = dfg_build_function fn /\ code_jump_map_ok prog lo o2pc` by
    gvs[body_plan_inv_reloc_at_def] >>
  drule_all inst_shape_ok_at_invoke_args >> strip_tac >>
  drule_all fnFrameBoundaryInvokeTheory.invoke_compute_operands_from_args >> strip_tac >>
  gvs[] >>
  fs[EVERY_APPEND, codegen_ready_fn_def,
     fnPlanLineageInventoryTheory.stack_get_depth_is_some, FLOOKUP_DEF] >>
  `r.sr_spill_base <= ps.ps_alloc.sa_spill_base` by
    metis_tac[allocMonoTheory.emit_input_plan_spill_base,
              allocMonoTheory.reorder_plan_spill_base] >>
  `fn_shape_ok_at sh fn` by
    (Cases_on `sh` >> fs[unit_shape_ok_at_def, unit_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  `asm_block_at prog ast.as_pc (execute_plan cpl.cp_initial_fmp (iops ++ rops))` by
    (qpat_x_assum `asm_block_at prog ast.as_pc _` mp_tac >>
     simp[execute_plan_def, stackOpSimTheory.asm_block_at_append]) >>
  irule symInvokeEntryOwnTheory.sym_invoke_selected_frame_prefix_own_at >> simp[EVERY_APPEND] >>
  qexistsl [`spill_base`, `ast`, `live_vars_at liveness s.vs_current_bb (k + 1)`, `o2pc`,
    `compute_operands (EL k bb.bb_instructions)`, `prepared`, `ps`, `r`] >> simp[]
  >> metis_tac[asmSymModeOwnTheory.asm_sym_steps_mode_sim_at]
QED

Theorem body_plan_symbolic_call_prepare_own[local]:
  body_plan_inv_reloc rpolicy unit cpl prog unit.cu_context lo (build_offset_to_pc prog)
    i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 s ast ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = INVOKE /\ inst.inst_operands = Label nm :: arg_ops /\
  generate_inst_plan liveness dfg cfg fn inst
    (live_vars_at liveness bb.bb_label (k + 1)) (bb_is_halting bb)
    (k + 1 < LENGTH bb.bb_instructions /\
     is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
    bb.bb_label ps = SOME (ops, ps') /\
  emit_input_plan INVOKE (compute_operands inst)
    (live_vars_at liveness bb.bb_label (k + 1)) ps = (iops, prepared) /\
  reorder_plan dfg (compute_operands inst) prepared = (rops, arranged) /\
  ops = iops ++ rops ++ post /\
  r.sr_spill_base <= arranged.ps_alloc.sa_spill_base /\
  arranged.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  asm_static_wf prog /\
  sym_frame_inv_own lo prog env own unit.cu_context cpl fn ret srest labs0 ps ast ss /\
  asm_steps lo (build_offset_to_pc prog)
    prog (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ast = AsmOK mid ==>
  ?sms. sym_steps_mode allow_own prog env own (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ss = SymOK sms /\
    sym_frame_inv_own lo prog env own unit.cu_context cpl fn ret srest labs0 arranged mid sms
Proof
  PURE_REWRITE_TAC[body_plan_inv_reloc_o1_alias_def, sym_frame_inv_own_o1_def,
    REFL_CLAUSE, AND_CLAUSES] >> strip_tac >>
  `asm_static_wf_tbl prog` by metis_tac[asm_static_wf_tbl_of_wf] >>
  drule_all (PURE_REWRITE_RULE
    [sym_steps_mode_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc prog`]
      body_plan_symbolic_call_prepare_own_at)) >>
  simp[]
QED

Theorem body_plan_symbolic_call_prepare:
  body_plan_inv rpolicy unit cpl prog unit.cu_context
    (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
    i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 s ast ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode = INVOKE /\ inst.inst_operands = Label nm :: arg_ops /\
  generate_inst_plan liveness dfg cfg fn inst
    (live_vars_at liveness bb.bb_label (k + 1)) (bb_is_halting bb)
    (k + 1 < LENGTH bb.bb_instructions /\
     is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
    bb.bb_label ps = SOME (ops, ps') /\
  emit_input_plan INVOKE (compute_operands inst)
    (live_vars_at liveness bb.bb_label (k + 1)) ps = (iops, prepared) /\
  reorder_plan dfg (compute_operands inst) prepared = (rops, arranged) /\
  ops = iops ++ rops ++ post /\
  r.sr_spill_base <= arranged.ps_alloc.sa_spill_base /\
  arranged.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  asm_static_wf prog /\
  sym_frame_inv prog env unit.cu_context cpl fn ret srest labs0 ps ast ss /\
  asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
    prog (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ast = AsmOK mid ==>
  ?sms. sym_steps prog env (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ss = SymOK sms /\
    sym_frame_inv prog env unit.cu_context cpl fn ret srest labs0 arranged mid sms
Proof
  strip_tac >>
  `body_plan_inv_reloc rpolicy unit cpl prog unit.cu_context
    (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
    i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 s ast ra pc_ret rest mem0` by
    fs[body_plan_inv_reloc_specialize] >>
  `sym_frame_inv_own (SND (compute_label_offsets prog)) prog env ast.as_code
    unit.cu_context cpl fn ret srest labs0 ps ast ss` by
    fs[sym_frame_inv_def, sym_frame_inv_own_def, asm_sym_rel_own_canonical] >>
  drule_all body_plan_symbolic_call_prepare_own >>
  disch_then (qspec_then `F` mp_tac) >>
  simp[sym_steps_mode_def, sym_frame_inv_def, sym_frame_inv_own_def,
       asm_sym_rel_own_canonical] >> metis_tac[]
QED

Theorem active_frame_symbolic_call_progress_own_bounded_at[local]:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan_own sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) NONE
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own_at sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    0 < n /\ n <= LENGTH prog
Proof
  rpt strip_tac >>
  gvs[joint_transition_call_iff, decode_invoke_def, AllCaseEqs(),
      active_frame_symbolic_plan_own_at_def] >>
  drule symbolic_focus_jump_facts >> strip_tac >>
  drule_all body_plan_active_inst_at >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  drule body_plan_inv_facts_at >> strip_tac >>
  drule_all fnBlockBodyTheory.body_operands_le_16 >> strip_tac >>
  drule_all body_plan_call_entry_at >>
  disch_then (qx_choosel_then [`ops'`, `ps'`, `rest'`, `j`, `iops`, `prepared`,
    `rops`, `arranged`, `ret_lbl`, `ret_off`, `post'`, `mid`, `saved'`, `cas`, `pc`]
    strip_assume_tac) >>
  `asm_block_at prog ast.as_pc (execute_plan cpl.cp_initial_fmp ops')` by
    (drule_all body_plan_inv_step_at >> strip_tac >> gvs[]) >>
  `LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops)) + 3 <= LENGTH prog` by
    (drule asm_block_at_length >>
     qpat_assum `ops' = _` SUBST1_TAC >>
     simp[execute_plan_append, execute_plan_def, exec_stack_op_def] >> decide_tac) >>
  `?sms. sym_steps_mode_at sh allow_own prog env own
    (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))) ss = SymOK sms /\
    sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl fn ret srest labs0 arranged mid sms` by
    (irule body_plan_symbolic_call_prepare_own_at >>
     simp[] >> qhdtm_assum `body_plan_inv_reloc_at` (irule_at Any) >>
     simp[] >> goal_assum (drule_at Any) >> simp[] >>
     qexistsl [`ps'`,
       `[SOPushLabel ret_lbl; SOPushLabel nm; SOEmit "JUMP"; SOLabel ret_lbl] ++ post'`] >>
     gvs[]) >>
  `unit_shape_ok_at sh unit /\ generate_context_plan unit.cu_context = SOME cpl /\
   codegen_assembly rpolicy unit = SOME prog /\ code_jump_map_ok prog lo o2pc /\
   codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl /\
   (!l. FLOOKUP s.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l))` by
    gvs[body_plan_inv_reloc_at_def] >>
  drule_all inst_shape_ok_at_invoke_args >> strip_tac >>
  drule_all fnFrameBoundaryInvokeTheory.invoke_compute_operands_from_args >> strip_tac >>
  `fn_shape_ok_at sh fn'` by
    (Cases_on `sh` >> fs[unit_shape_ok_at_def, unit_shape_ok_def, EVERY_MEM] >> metis_tac[EL_MEM]) >>
  `fn_shape_ok_at sh fn` by
    (Cases_on `sh` >> fs[unit_shape_ok_at_def, unit_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  `MEM (AsmLabel nm) prog` by metis_tac[symFrameInvokeSupportTheory.sym_invoke_callee_code_label_at] >>
  `EVERY (\op. op <> dead_stack_marker) ops` by
    metis_tac[fnLineageInvSupportTheory.analyzed_compute_operands_no_marker] >>
  `?scas saved_sym.
    sym_steps_mode_at sh allow_own prog env own
      (LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops)) + 3) ss = SymOK scas /\
    sym_steps_mode_at sh allow_own prog env own 3 sms = SymOK scas /\
    asm_sym_rel_own_at sh lo prog env own cas scas /\
    scas.sym_stack = [Lab ret_lbl 0] ++ MAP Val (REVERSE args) ++ saved_sym ++ srest /\
    LIST_REL (op_kind_ok_at sh fn ret)
      (REVERSE (stack_pop (LENGTH ops) arranged.ps_stack)) saved_sym /\
    scas.sym_mem_labels = sms.sym_mem_labels /\
    (!b. b IN FDOM scas.sym_mem_labels ==> context_spill_byte cpl b) /\
    MEM (AsmLabel ret_lbl) prog` by
    (irule symInvokeEntryOwnTheory.sym_invoke_entry_symbolic_boundary_own_at >> simp[] >>
     qexistsl [`ops`, `arranged`, `unit.cu_context`, `cpl.cp_initial_fmp`, `inst`,
       `labs0`, `mid`, `nm`, `o2pc`, `post'`, `rest`, `saved'`] >>
     fs[] >> metis_tac[asmSymModeOwnTheory.asm_sym_steps_mode_sim_at]) >>
  `(s.vs_call_ctx, s.vs_tx_ctx, s.vs_block_ctx, s.vs_code, s.vs_prev_hashes) =
    (vs0.vs_call_ctx, vs0.vs_tx_ctx, vs0.vs_block_ctx, vs0.vs_code, vs0.vs_prev_hashes)` by
    metis_tac[joint_config_reachable_def, joint_origin_history_projection,
      frame_history_readonly] >>
  qexistsl [`LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops)) + 3`,
    `cas`, `scas`] >> simp[] >> conj_tac
  >- (irule blockSimHelpersTheory.asm_steps_compose_ok >> qexists `mid` >> simp[]) >>
  simp[normal_frame_symbolic_plan_own_at_def] >>
  qexistsl [`cas`, `n2w ret_off`, `saved' ++ rest`, `cas.as_memory`,
    `scas`, `ret_lbl`, `saved_sym ++ srest`, `scas.sym_mem_labels`] >>
  conj_tac
  >- (irule frame_stack_symbolic_plan_own_call >> simp[] >>
      qhdtm_assum `frame_stack_symbolic_plan_own` (irule_at Any) >> simp[] >>
      gvs[] >> metis_tac[]) >>
  disj2_tac >>
  `codegen_ready_fn fn'` by metis_tac[body_fn_shape_at] >>
  `enters_block fn' cs (cs with vs_inst_idx := 0)` by metis_tac[entry_prefix_enters] >>
  `t = cs with vs_inst_idx := 0` by gvs[enters_block_def] >>
  `cs.vs_params = args` by metis_tac[setup_callee_frame] >>
  `cs.vs_labels = s.vs_labels` by metis_tac[calleeTransportTheory.setup_callee_shared_fields] >>
  `entry_frame_plan_reloc_at sh lo o2pc rpolicy unit cpl prog fn' cs
     (cs with vs_inst_idx := 0) cas (n2w ret_off)
     (ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops)) + 3)
     (saved' ++ rest) cas.as_memory` by
    (irule entry_frame_plan_start_reloc >> fs[] >> qexists `j` >> simp[]) >>
  qexistsl [`cs`, `ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops)) + 3`] >>
  gvs[entry_frame_symbolic_plan_own_at_def]
QED

Theorem active_frame_symbolic_call_progress_own_bounded[local]:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) NONE
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    0 < n /\ n <= LENGTH prog
Proof
  strip_tac >>
  drule_all (PURE_REWRITE_RULE
    [focus_s7_symbolic_context_own_at_o1, active_frame_symbolic_plan_own_at_o1, normal_frame_symbolic_plan_own_at_o1, sym_steps_mode_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc prog`]
      active_frame_symbolic_call_progress_own_bounded_at)) >>
  simp[]
QED

Theorem active_frame_symbolic_call_progress_own[local]:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) NONE
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    0 < n
Proof
  strip_tac >> drule_all active_frame_symbolic_call_progress_own_bounded >>
  disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] strip_assume_tac) >>
  qexistsl [`n`, `ast1`, `ss1`] >> simp[]
QED

Theorem active_frame_symbolic_call_progress:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan env rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  ~in_revert_forward fn s /\ env = asm_data_env prog vs0.vs_code /\
  focus_s7_symbolic_context unit prog /\ focus_s7_symbolic_guard prog cpl fn inst s /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) NONE
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
      prog n ast = AsmOK ast1 /\
    sym_steps prog env n ss = SymOK ss1 /\
    normal_frame_symbolic_plan env rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    (0 < n \/
     (n = 0 /\ inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
      stk' = stk /\ fn' = fn /\ t.vs_current_bb = s.vs_current_bb /\
      t.vs_inst_idx = SUC s.vs_inst_idx /\
      ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        LENGTH bb.bb_instructions - t.vs_inst_idx <
          LENGTH bb.bb_instructions - s.vs_inst_idx))
Proof
  strip_tac >>
  `asm_static_wf prog /\ focus_s7_symbolic_context_own F unit prog` by
    gvs[focus_s7_symbolic_context_def, focus_s7_symbolic_context_own_def] >>
  drule frame_stack_symbolic_plan_to_own >> simp[] >> strip_tac >>
  `s.vs_code = vs0.vs_code` by
    (fs[joint_config_reachable_def] >>
     drule joint_origin_history_projection >> strip_tac >>
     drule frame_history_readonly >> simp[]) >>
  drule_all active_frame_symbolic_plan_to_own >> strip_tac >>
  gvs[] >>
  drule_all active_frame_symbolic_call_progress_own >>
  disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] strip_assume_tac) >>
  qexistsl [`n`, `ast1`, `ss1`] >>
  gvs[sym_steps_mode_def] >> metis_tac[normal_frame_symbolic_plan_from_own]
QED

Theorem sym_body_plan_ordinary_ok_own_bounded_at[local]:
  body_plan_inv_reloc_at sh rpolicy unit cpl prog unit.cu_context
    lo o2pc
    i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 s ast ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
  ~in_revert_forward fn s /\ step_inst fuel unit.cu_context inst s = OK post /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  focus_s7_symbolic_guard_own_at sh lo cpl fn inst s /\
  sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl fn ret srest labs0 ps ast ss ==>
  ?ops ps' rest' n ast1 ss1.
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
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    fn_frame_inv unit.cu_context cpl lo fn ra rest mem0 ps' post ast1 /\
    ast1.as_pc = ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl fn ret srest labs0 ps' ast1 ss1 /\ n <= LENGTH prog
Proof
  strip_tac >>
  drule symbolic_focus_jump_facts >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  drule body_plan_inv_facts_at >> strip_tac >>
  drule_all body_plan_inv_step_at >> strip_tac >>
  `s.vs_inst_idx = k` by fs[body_plan_inv_reloc_at_def] >>
  `!j. ~revert_forward_pair bb k j` by
    (fs[in_revert_forward_def, revert_forward_at_def] >> metis_tac[]) >>
  drule_all body_operands_le_16 >> strip_tac >>
  `(inst.inst_opcode = LOG ==>
     ?tc args. inst.inst_operands = Lit tc :: args /\ w2n tc <= 4)` by
    (strip_tac >> drule_all body_log_topics >> Cases_on `inst.inst_operands` >> simp[] >>
     rename1 `head :: tail` >> Cases_on `head` >> simp[] >> metis_tac[]) >>
  drule_all body_plan_inv_static_at >> strip_tac >>
  drule body_plan_inv_equiv_at >> disch_then drule >> disch_then drule >> strip_tac >>
  `!e. step_inst fuel unit.cu_context inst s <> Error e` by simp[] >>
  drule body_plan_inv_label_resolve_at >> disch_then drule >> disch_then drule >>
  disch_then drule >> disch_then drule >> strip_tac >>
  `fn_shape_ok_at sh fn` by
    (Cases_on `sh` >> fs[body_plan_inv_reloc_at_def, unit_shape_ok_at_def,
      unit_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  `codegen_assembly rpolicy unit = SOME prog /\ code_jump_map_ok prog lo o2pc /\
   dfg = dfg_build_function fn /\
   fn_frame_inv unit.cu_context cpl lo fn ra rest mem0 ps s ast` by
    fs[body_plan_inv_reloc_at_def] >>
  `source_memory_reads_disjoint cpl inst s /\
   context_source_memory_writes_disjoint cpl inst s /\
   (case sh of
      ShapeO1 => !dst x sz w off. inst.inst_opcode = CODECOPY /\
        inst.inst_operands = [dst; Var x; sz] /\ code_end_var fn x /\
        eval_operand (Var x) s = SOME w /\ FLOOKUP lo "code_end" = SOME off ==>
        w2n (w - n2w off) < dimword (:256) DIV 2
    | ShapeO2 => !dst x sz l z w off. inst.inst_opcode = CODECOPY /\
        inst.inst_operands = [dst; Var x; sz] /\ data_ptr_var fn l z x /\
        eval_operand (Var x) s = SOME w /\ FLOOKUP lo l = SOME off ==>
        w2n (w - n2w off) < dimword (:256) DIV 2)` by
    (Cases_on `sh` >> fs[focus_s7_symbolic_guard_own_at_def, focus_s7_symbolic_guard_own_def] >> metis_tac[]) >>
  `case sh of
     ShapeO1 => sym_data_label prog env "code_end" /\
       (MEM (Label "runtime_begin") inst.inst_operands ==>
        sym_data_label prog env "runtime_begin")
   | ShapeO2 => !l.
       MEM (Label l) inst.inst_operands \/
       (?x z. MEM (Var x) inst.inst_operands /\ data_ptr_var fn l z x) ==>
       sym_data_label prog env l` by
    (irule codegen_ordinary_sym_data_labels_at >> asm_simp_tac bool_ss [] >>
     qexistsl_tac [`rpolicy`, `unit`] >>
     Cases_on `sh` >> fs[focus_s7_symbolic_context_own_at_def]) >>
  `?n ast1 ss1.
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    fn_frame_inv unit.cu_context cpl lo fn ra rest mem0 ps' post ast1 /\
    ast1.as_pc = ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own_at sh lo prog env own unit.cu_context cpl
      fn ret srest labs0 ps' ast1 ss1 /\ n <= LENGTH prog` by
    (Cases_on `inst.inst_opcode = GAS`
     >- (`context_spill_step_safe cpl s post` by
           metis_tac[noninvoke_spill_step_safe] >>
         drule_at (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`)
           symFrameControlDischargeOwnTheory.sym_gas_frame_sim_deep_own_bounded_at >>
         disch_then (drule_at (Pat `fn_frame_inv`)) >>
         disch_then (drule_at (Pat `sym_frame_inv_own_at`)) >>
         simp[] >> disch_then irule >> metis_tac[ADD_COMM]) >>
     `(inst.inst_opcode = CODESIZE ==> allow_own)` by
       (Cases_on `allow_own` >> gvs[] >> metis_tac[symEmitSimTheory.label_flow_inst_not_codesize]) >>
     drule_at (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`)
       symFrameInstOwnTheory.sym_inst_frame_sim_deep_own_bounded_at >>
     disch_then (drule_at (Pat `fn_frame_inv`)) >>
     disch_then (drule_at (Pat `sym_frame_inv_own_at`)) >>
     disch_then (drule_at (Pat `code_jump_map_ok`)) >>
     disch_then (drule_at (Pat `step_inst`)) >>
     disch_then (qspecl_then [`allow_own`, `spill_base`, `r`] mp_tac) >>
     (impl_tac >- (simp[] >> metis_tac[])) >>
     disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] strip_assume_tac) >>
     qexistsl [`n`, `ast1`, `ss1`] >> simp[]) >>
  qexistsl_tac [`ops`, `ps'`, `rest'`, `n`, `ast1`, `ss1`] >> simp[]
QED

Theorem sym_body_plan_ordinary_ok_own_bounded[local]:
  body_plan_inv_reloc rpolicy unit cpl prog unit.cu_context
    lo (build_offset_to_pc prog)
    i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 s ast ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
  ~in_revert_forward fn s /\ step_inst fuel unit.cu_context inst s = OK post /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  focus_s7_symbolic_guard_own lo cpl fn inst s /\
  sym_frame_inv_own lo prog env own unit.cu_context cpl fn ret srest labs0 ps ast ss ==>
  ?ops ps' rest' n ast1 ss1.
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
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    fn_frame_inv unit.cu_context cpl lo fn ra rest mem0 ps' post ast1 /\
    ast1.as_pc = ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own lo prog env own unit.cu_context cpl fn ret srest labs0 ps' ast1 ss1 /\ n <= LENGTH prog
Proof
  PURE_REWRITE_TAC[body_plan_inv_reloc_o1_alias_def, sym_frame_inv_own_o1_def,
    REFL_CLAUSE, AND_CLAUSES] >> strip_tac >>
  drule_all (PURE_REWRITE_RULE [focus_s7_symbolic_context_own_at_o1, focus_s7_symbolic_guard_own_at_o1,
      sym_steps_mode_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc prog`]
      sym_body_plan_ordinary_ok_own_bounded_at)) >>
  simp[]
QED

Theorem sym_body_plan_ordinary_ok_own[local]:
  body_plan_inv_reloc rpolicy unit cpl prog unit.cu_context
    lo (build_offset_to_pc prog)
    i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 s ast ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
  ~in_revert_forward fn s /\ step_inst fuel unit.cu_context inst s = OK post /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  focus_s7_symbolic_guard_own lo cpl fn inst s /\
  sym_frame_inv_own lo prog env own unit.cu_context cpl fn ret srest labs0 ps ast ss ==>
  ?ops ps' rest' n ast1 ss1.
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
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    fn_frame_inv unit.cu_context cpl lo fn ra rest mem0 ps' post ast1 /\
    ast1.as_pc = ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own lo prog env own unit.cu_context cpl fn ret srest labs0 ps' ast1 ss1
Proof
  disch_then (mp_tac o MATCH_MP (SPEC_ALL sym_body_plan_ordinary_ok_own_bounded)) >>
  disch_then (qx_choosel_then [`ops`, `ps'`, `rest'`, `n`, `ast1`, `ss1`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`ops`, `ps'`, `rest'`, `n`, `ast1`, `ss1`] >> asm_rewrite_tac[]
QED

Theorem sym_body_plan_ordinary_ok:
  body_plan_inv rpolicy unit cpl prog unit.cu_context
    (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
    i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 s ast ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
  ~in_revert_forward fn s /\ step_inst fuel unit.cu_context inst s = OK post /\
  env = asm_data_env prog code /\ focus_s7_symbolic_context unit prog /\
  focus_s7_symbolic_guard prog cpl fn inst s /\
  sym_frame_inv prog env unit.cu_context cpl fn ret srest labs0 ps ast ss ==>
  ?ops ps' rest' n ast1 ss1.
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
    asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
      prog n ast = AsmOK ast1 /\
    fn_frame_inv unit.cu_context cpl (SND (compute_label_offsets prog))
      fn ra rest mem0 ps' post ast1 /\
    ast1.as_pc = ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) /\
    sym_steps prog env n ss = SymOK ss1 /\
    sym_frame_inv prog env unit.cu_context cpl fn ret srest labs0 ps' ast1 ss1
Proof
  strip_tac >>
  `asm_static_wf prog /\ focus_s7_symbolic_context_own F unit prog /\
   focus_s7_symbolic_guard_own (SND (compute_label_offsets prog)) cpl fn inst s` by
    gvs[focus_s7_symbolic_context_def, focus_s7_symbolic_context_own_def,
        focus_s7_symbolic_guard_def, focus_s7_symbolic_guard_own_def] >>
  `!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env` by
    metis_tac[asmDataEnvTheory.asm_data_env_header_fdom] >>
  rfs[body_plan_inv_reloc_specialize] >>
  `sym_frame_inv_own (SND (compute_label_offsets prog)) prog env ast.as_code
     unit.cu_context cpl fn ret srest labs0 ps ast ss` by
    gvs[sym_frame_inv_def, sym_frame_inv_own_def, asm_sym_rel_own_canonical] >>
  drule_at (Pat `sym_frame_inv_own`) sym_body_plan_ordinary_ok_own >>
  disch_then (drule_at (Pat `body_plan_inv_reloc`)) >>
  simp[sym_steps_mode_def, sym_frame_inv_own_def,
       sym_frame_inv_def, asm_sym_rel_own_canonical] >>
  disch_then (qspecl_then [`post`, `fuel`, `F`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`ops`, `ps'`, `rest'`, `n`, `ast1`, `ss1`] strip_assume_tac) >>
  qexistsl_tac [`ops`, `ps'`, `rest'`, `n`, `ast1`, `ss1`] >> simp[]
QED

Theorem active_frame_symbolic_next_progress_own_bounded_at[local]:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan_own sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan_own_at sh o2pc lo env own rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  ~in_revert_forward fn s /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  focus_s7_symbolic_guard_own_at sh lo cpl fn inst s /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) (SOME (OriginOrdinary fuel post))
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own_at sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    n <= LENGTH prog /\
    (0 < n \/
     (n = 0 /\ inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
      stk' = stk /\ fn' = fn /\ t.vs_current_bb = s.vs_current_bb /\
      t.vs_inst_idx = SUC s.vs_inst_idx /\
      ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        LENGTH bb.bb_instructions - t.vs_inst_idx <
          LENGTH bb.bb_instructions - s.vs_inst_idx))
Proof
  strip_tac >>
  qpat_x_assum `joint_transition _ _ _ _` mp_tac >>
  simp[Once joint_transition_cases] >> rpt strip_tac >> gvs[] >>
  fs[active_frame_symbolic_plan_own_at_def] >>
  drule_all body_plan_active_inst_at >> strip_tac >>
  drule_at (Pat `sym_frame_inv_own_at`) sym_body_plan_ordinary_ok_own_bounded_at >>
  disch_then (drule_at (Pat `body_plan_inv_reloc_at`)) >>
  disch_then (drule_at (Pat `focus_s7_symbolic_context_own_at`)) >>
  disch_then (drule_at (Pat `step_inst`)) >> simp[] >> strip_tac >>
  drule body_plan_inv_facts_at >> strip_tac >>
  `s.vs_inst_idx = k` by fs[body_plan_inv_reloc_at_def] >>
  `!j. ~revert_forward_pair bb k j` by
    (fs[in_revert_forward_def, revert_forward_at_def] >> metis_tac[]) >>
  drule body_plan_advance_at >> simp[] >>
  disch_then (drule_at (Pat `fn_frame_inv`)) >>
  simp[] >> disch_then (qspecl_then [`rest'`, `ops`, `fuel`] mp_tac) >>
  simp[] >> (impl_tac >- metis_tac[]) >> strip_tac >>
  `post.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  qexistsl [`n`, `ast1`, `ss1`] >> simp[] >>
  reverse conj_tac
  >- (Cases_on `n = 0` >> simp[] >> qexists `bb` >> gvs[]) >>
  simp[normal_frame_symbolic_plan_own_at_def] >>
  qexistsl [`saved`, `ra`, `rest`, `mem0`, `sentry`, `ret`, `srest`, `labs0`] >>
  simp[] >> disj1_tac >>
  simp[active_frame_symbolic_plan_own_at_def] >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem active_frame_symbolic_next_progress_own_bounded[local]:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  ~in_revert_forward fn s /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  focus_s7_symbolic_guard_own lo cpl fn inst s /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) (SOME (OriginOrdinary fuel post))
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    n <= LENGTH prog /\
    (0 < n \/
     (n = 0 /\ inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
      stk' = stk /\ fn' = fn /\ t.vs_current_bb = s.vs_current_bb /\
      t.vs_inst_idx = SUC s.vs_inst_idx /\
      ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        LENGTH bb.bb_instructions - t.vs_inst_idx <
          LENGTH bb.bb_instructions - s.vs_inst_idx))
Proof
  strip_tac >>
  drule_all (PURE_REWRITE_RULE [focus_s7_symbolic_context_own_at_o1, focus_s7_symbolic_guard_own_at_o1,
      active_frame_symbolic_plan_own_at_o1, normal_frame_symbolic_plan_own_at_o1,
      sym_steps_mode_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc prog`]
      active_frame_symbolic_next_progress_own_bounded_at)) >>
  simp[]
QED

Theorem active_frame_symbolic_next_progress_own[local]:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan_own ShapeO1 (build_offset_to_pc prog) allow_own lo env own rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  ~in_revert_forward fn s /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  focus_s7_symbolic_guard_own lo cpl fn inst s /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) (SOME (OriginOrdinary fuel post))
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    (0 < n \/
     (n = 0 /\ inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
      stk' = stk /\ fn' = fn /\ t.vs_current_bb = s.vs_current_bb /\
      t.vs_inst_idx = SUC s.vs_inst_idx /\
      ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        LENGTH bb.bb_instructions - t.vs_inst_idx <
          LENGTH bb.bb_instructions - s.vs_inst_idx))
Proof
  disch_then (mp_tac o MATCH_MP (SPEC_ALL active_frame_symbolic_next_progress_own_bounded)) >>
  disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`n`, `ast1`, `ss1`] >> asm_rewrite_tac[]
QED

Theorem active_frame_symbolic_next_progress:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 stk fn saved
    ra rest mem0 sentry ret srest labs0 /\
  active_frame_symbolic_plan env rpolicy unit cpl prog fn s ast ra rest mem0
    ret srest labs0 ss /\
  ~in_revert_forward fn s /\
  env = asm_data_env prog vs0.vs_code /\
  focus_s7_symbolic_context unit prog /\
  focus_s7_symbolic_guard prog cpl fn inst s /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) (SOME (OriginOrdinary fuel post))
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
      prog n ast = AsmOK ast1 /\
    sym_steps prog env n ss = SymOK ss1 /\
    normal_frame_symbolic_plan env rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    (0 < n \/
     (n = 0 /\ inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
      stk' = stk /\ fn' = fn /\ t.vs_current_bb = s.vs_current_bb /\
      t.vs_inst_idx = SUC s.vs_inst_idx /\
      ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        LENGTH bb.bb_instructions - t.vs_inst_idx <
          LENGTH bb.bb_instructions - s.vs_inst_idx))
Proof
  strip_tac >>
  `asm_static_wf prog /\ focus_s7_symbolic_context_own F unit prog /\
   focus_s7_symbolic_guard_own (SND (compute_label_offsets prog)) cpl fn inst s` by
    gvs[focus_s7_symbolic_context_def, focus_s7_symbolic_context_own_def,
        focus_s7_symbolic_guard_def, focus_s7_symbolic_guard_own_def] >>
  `!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env` by
    metis_tac[asmDataEnvTheory.asm_data_env_header_fdom] >>
  drule frame_stack_symbolic_plan_to_own >> simp[] >> strip_tac >>
  `s.vs_code = vs0.vs_code` by
    (fs[joint_config_reachable_def] >>
     drule joint_origin_history_projection >> strip_tac >>
     drule frame_history_readonly >> simp[]) >>
  drule_all active_frame_symbolic_plan_to_own >> strip_tac >>
  gvs[] >>
  drule_all active_frame_symbolic_next_progress_own >>
  disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] strip_assume_tac) >>
  qexistsl [`n`, `ast1`, `ss1`] >>
  gvs[sym_steps_mode_def] >> metis_tac[normal_frame_symbolic_plan_from_own]
QED

Theorem normal_frame_symbolic_joint_progress_own_bounded_at:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  normal_frame_symbolic_plan_own_at sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0
    (JointConfig stk PG G tn fn inst s oms om hs h) ast ss /\
  ~in_revert_forward fn s /\ code_jump_map_ok prog lo o2pc /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  focus_s7_symbolic_context_own_at sh allow_own unit prog /\
  focus_s7_symbolic_guard_own_at sh lo cpl fn inst s /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) ev
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo o2pc prog n ast = AsmOK ast1 /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own_at sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    n <= 3 * LENGTH prog /\
    (0 < n \/
     (n = 0 /\ inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
      stk' = stk /\ fn' = fn /\ t.vs_current_bb = s.vs_current_bb /\
      t.vs_inst_idx = SUC s.vs_inst_idx /\
      ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        LENGTH bb.bb_instructions - t.vs_inst_idx <
          LENGTH bb.bb_instructions - s.vs_inst_idx))
Proof
  strip_tac >>
  qhdtm_x_assum `normal_frame_symbolic_plan_own_at`
    (strip_assume_tac o REWRITE_RULE [normal_frame_symbolic_plan_own_at_def])
  >- suspend "active" >>
  Cases_on `s.vs_inst_idx < LENGTH (get_params (HD fn.fn_blocks).bb_instructions)`
  >- suspend "parameter" >>
  `s.vs_inst_idx = LENGTH (get_params (HD fn.fn_blocks).bb_instructions)` by
    (fs[entry_frame_symbolic_plan_own_at_def, entry_frame_plan_reloc_at_def] >> gvs[] >> decide_tac) >>
  drule_all entry_frame_symbolic_plan_ready_own_bounded_at >>
  disch_then (qx_choosel_then [`m`, `ready`, `rss`] strip_assume_tac) >>
  suspend "ready"
QED

Resume normal_frame_symbolic_joint_progress_own_bounded_at[active]:
  rpt strip_tac >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >> gvs[]
  >- (drule_all active_frame_symbolic_next_progress_own_bounded_at >>
      disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] (map_every assume_tac o CONJUNCTS)) >>
      qexistsl [`n`, `ast1`, `ss1`] >> fs[] >> decide_tac)
  >- (drule_all active_frame_symbolic_block_progress_own_bounded_at >>
      disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] (map_every assume_tac o CONJUNCTS)) >>
      qexistsl [`n`, `ast1`, `ss1`] >> fs[] >> decide_tac)
  >- (drule_all active_frame_symbolic_call_progress_own_bounded_at >>
      disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] (map_every assume_tac o CONJUNCTS)) >>
      qexistsl [`n`, `ast1`, `ss1`] >> fs[] >> decide_tac) >>
  drule_all active_frame_symbolic_return_progress_own_bounded_at >>
      disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] (map_every assume_tac o CONJUNCTS)) >>
      qexistsl [`n`, `ast1`, `ss1`] >> fs[] >> decide_tac
QED

Resume normal_frame_symbolic_joint_progress_own_bounded_at[parameter]:
  rpt strip_tac >>
  `entry_frame_plan_reloc_at sh lo o2pc rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0` by
    fs[entry_frame_symbolic_plan_own_at_def] >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >> gvs[] >>
  drule_all entry_frame_active_param_at >> strip_tac >> gvs[]
  >- (drule_all entry_frame_symbolic_plan_next_own_at >>
      disch_then (qspec_then `fuel` strip_assume_tac) >>
      gvs[] >> suspend "parameter_finish")
  >- (qmatch_asmsub_abbrev_tac `is_param_opcode opc` >>
      Cases_on `opc` >> fs[is_param_opcode_def, is_terminator_def])
  >- gvs[is_param_opcode_def] >>
  drule_all entry_frame_symbolic_plan_next_own_at >>
  disch_then (qspec_then `fuel` strip_assume_tac) >> gvs[]
QED

Resume normal_frame_symbolic_joint_progress_own_bounded_at[parameter_finish]:
  rpt strip_tac >>
  `post.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  qexistsl [`0`, `ast`, `ss`] >>
  simp[asm_steps_def] >>
  conj_tac
  >- (simp[normal_frame_symbolic_plan_own_at_def] >>
      qexistsl [`saved`, `ra`, `rest`, `mem0`, `sentry`, `ret`, `srest`, `labs0`] >>
      simp[] >> metis_tac[]) >>
  fs[active_inst_def] >> qexists `bb` >> simp[] >>
  irule venomExecProofsTheory.MEM_lookup_block >> simp[] >>
  fs[entry_frame_plan_reloc_at_def] >>
  `codegen_ready_fn fn` by metis_tac[body_fn_shape_at] >>
  fs[codegen_ready_fn_def, venomWfTheory.wf_function_def, fn_labels_def]
QED

Resume normal_frame_symbolic_joint_progress_own_bounded_at[ready]:
  rpt strip_tac >>
  qhdtm_x_assum `entry_frame_symbolic_plan_own_at` kall_tac >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >> gvs[]
  >- (drule_all active_frame_symbolic_next_progress_own_bounded_at >> strip_tac >> suspend "ready_compose")
  >- (drule_all active_frame_symbolic_block_progress_own_bounded_at >> strip_tac >> suspend "ready_compose")
  >- (drule_all active_frame_symbolic_call_progress_own_bounded_at >> strip_tac >> suspend "ready_compose") >>
  drule_all active_frame_symbolic_return_progress_own_bounded_at >> strip_tac >> suspend "ready_compose"
QED

Resume normal_frame_symbolic_joint_progress_own_bounded_at[ready_compose]:
  markerLib.RESUME_TAC >>
  (rpt strip_tac >>
   qexistsl [`m + n`, `ast1`, `ss1`] >>
   conj_tac
   >- (irule blockSimHelpersTheory.asm_steps_compose_ok >> qexists `ready` >> simp[]) >>
   conj_tac
   >- (irule sym_steps_mode_at_compose >> qexists `rss` >> simp[]) >>
   simp[] >> decide_tac)
QED

Finalise normal_frame_symbolic_joint_progress_own_bounded_at

Theorem normal_frame_symbolic_joint_progress_own_bounded:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
    (JointConfig stk PG G tn fn inst s oms om hs h) ast ss /\
  ~in_revert_forward fn s /\ code_labels_agree prog lo /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  focus_s7_symbolic_guard_own lo cpl fn inst s /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) ev
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    n <= 3 * LENGTH prog /\
    (0 < n \/
     (n = 0 /\ inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
      stk' = stk /\ fn' = fn /\ t.vs_current_bb = s.vs_current_bb /\
      t.vs_inst_idx = SUC s.vs_inst_idx /\
      ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        LENGTH bb.bb_instructions - t.vs_inst_idx <
          LENGTH bb.bb_instructions - s.vs_inst_idx))
Proof
  strip_tac >>
  `asm_static_wf prog` by fs[focus_s7_symbolic_context_own_def] >>
  `code_jump_map_ok prog lo (build_offset_to_pc prog)` by
    (irule code_jump_map_ok_at_static_wf >> fs[code_labels_agree_def]) >>
  drule_all (PURE_REWRITE_RULE [focus_s7_symbolic_context_own_at_o1,
      focus_s7_symbolic_guard_own_at_o1, normal_frame_symbolic_plan_own_at_o1,
      sym_steps_mode_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc prog`]
      normal_frame_symbolic_joint_progress_own_bounded_at)) >>
  simp[]
QED


Theorem normal_frame_symbolic_joint_progress_own:
  joint_config_reachable vs0 unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
    (JointConfig stk PG G tn fn inst s oms om hs h) ast ss /\
  ~in_revert_forward fn s /\ code_labels_agree prog lo /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  focus_s7_symbolic_guard_own lo cpl fn inst s /\
  joint_transition unit.cu_context
    (JointConfig stk PG G tn fn inst s oms om hs h) ev
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ==>
  ?n ast1 ss1.
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') ast1 ss1 /\
    (0 < n \/
     (n = 0 /\ inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
      stk' = stk /\ fn' = fn /\ t.vs_current_bb = s.vs_current_bb /\
      t.vs_inst_idx = SUC s.vs_inst_idx /\
      ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        LENGTH bb.bb_instructions - t.vs_inst_idx <
          LENGTH bb.bb_instructions - s.vs_inst_idx))
Proof
  disch_then (mp_tac o MATCH_MP (SPEC_ALL normal_frame_symbolic_joint_progress_own_bounded)) >>
  disch_then (qx_choosel_then [`n`, `ast1`, `ss1`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`n`, `ast1`, `ss1`] >> asm_rewrite_tac[]
QED

(* General symbolic simulation over agreeing code labels and fixed code bytes. *)
Theorem normal_frame_symbolic_trace_prefix_own_bounded_at:
  !sh rpolicy unit cpl prog.
    generate_context_plan unit.cu_context = SOME cpl /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at sh unit ==>
    ?c. !allow_own lo o2pc own j env es0 qlast qs evs q0 vs0.
      joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j <= LENGTH evs /\
      code_jump_map_ok prog lo o2pc /\
      codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl /\
      codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
      vs0.vs_code = own /\
      (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
      asm_data_env_lo_ok lo prog env own /\
      (sh = ShapeO2 ==> sym_table_lo_ok lo prog env) /\
      focus_s7_symbolic_context_own_at sh allow_own unit prog /\
      (!i stk PG G tn fn inst s oms om hs h.
        i < j /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
          ~in_revert_forward fn s /\ focus_s7_symbolic_guard_own_at sh lo cpl fn inst s) ==>
      ?n ast ss.
        n <= SUC j * c /\
        ((!i stk PG G tn fn inst s oms om hs h.
          i < j /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
          venomRunBounded$inst_create_size_ok inst s) ==>
          !m b. m < n /\ asm_steps lo o2pc prog m
            (entry_asm_state vs0 es0) = AsmOK b ==>
            asm_inst_gas_ok (2 * dimword (:256)) (EL b.as_pc prog) b.as_stack) /\
        asm_steps lo o2pc
          prog n (entry_asm_state vs0 es0) = AsmOK ast /\
        sym_steps_mode_at sh allow_own prog env own n (sym_init (entry_asm_state vs0 es0)) = SymOK ss /\
        normal_frame_symbolic_plan_own_at sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0
          (EL j (q0::qs)) ast ss
Proof
  rpt gen_tac >> strip_tac >>
  qexists `3 * LENGTH prog` >> rpt gen_tac >> strip_tac >>
  `?n ast ss.
      asm_steps lo o2pc prog n (entry_asm_state vs0 es0) = AsmOK ast /\
      sym_steps_mode_at sh allow_own prog env own n (sym_init (entry_asm_state vs0 es0)) = SymOK ss /\
      normal_frame_symbolic_plan_own_at sh o2pc allow_own lo env own rpolicy unit cpl prog vs0 es0
        (EL j (q0::qs)) ast ss /\ n <= SUC j * (3 * LENGTH prog)` by
    (ho_match_mp_tac (SIMP_RULE bool_ss []
       (Q.INST [`ctx` |-> `unit.cu_context`, `bounded` |-> `T`, `c` |-> `3 * LENGTH prog`]
         joint_trace_paired_prefix_own_bounded_at)) >> simp[] >>
     conj_tac
     >- (irule normal_frame_symbolic_initial_own_at >> fs[joint_trace_def]) >>
     rpt gen_tac >> strip_tac >>
     `i < LENGTH evs` by decide_tac >>
     drule_all joint_trace_edge_at >> strip_tac >>
     Cases_on `EL i (q0::qs)` >> Cases_on `EL (SUC i) (q0::qs)` >> gvs[] >>
     rename1 `joint_transition _ (JointConfig stk PG G tn fn inst s oms om hs h) _ _` >>
     `~in_revert_forward fn s /\ focus_s7_symbolic_guard_own_at sh lo cpl fn inst s` by metis_tac[] >>
     drule_all normal_frame_symbolic_joint_progress_own_bounded_at >> metis_tac[]) >>
  qexistsl [`n`, `ast`, `ss`] >> simp[] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `asm_steps _ _ _ n _ = AsmOK ast`
    (mp_tac o MATCH_MP (SPEC_ALL asm_steps_ok_create_safe_prefix)) >>
  simp[create_safe_prefix_def] >>
  disch_then (qspecl_then [`m`, `b`] mp_tac) >>
  simp[create_safe_imp_gas_ok]
QED

Theorem normal_frame_symbolic_trace_prefix_own_bounded:
  !rpolicy unit cpl prog.
    generate_context_plan unit.cu_context = SOME cpl /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit ==>
    ?c. !allow_own lo own j env es0 qlast qs evs q0 vs0.
      joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j <= LENGTH evs /\
      code_labels_agree prog lo /\
      codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl /\
      codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
      vs0.vs_code = own /\
      (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
      asm_data_env_lo_ok lo prog env own /\ focus_s7_symbolic_context_own allow_own unit prog /\
      (!i stk PG G tn fn inst s oms om hs h.
        i < j /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
          ~in_revert_forward fn s /\ focus_s7_symbolic_guard_own lo cpl fn inst s) ==>
      ?n ast ss.
        n <= SUC j * c /\
        ((!i stk PG G tn fn inst s oms om hs h.
          i < j /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
          venomRunBounded$inst_create_size_ok inst s) ==>
          !m b. m < n /\ asm_steps lo (build_offset_to_pc prog) prog m
            (entry_asm_state vs0 es0) = AsmOK b ==>
            asm_inst_gas_ok (2 * dimword (:256)) (EL b.as_pc prog) b.as_stack) /\
        asm_steps lo (build_offset_to_pc prog)
          prog n (entry_asm_state vs0 es0) = AsmOK ast /\
        sym_steps_mode allow_own prog env own n (sym_init (entry_asm_state vs0 es0)) = SymOK ss /\
        normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
          (EL j (q0::qs)) ast ss
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`ShapeO1`, `rpolicy`, `unit`, `cpl`, `prog`] mp_tac
    normal_frame_symbolic_trace_prefix_own_bounded_at >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `c` assume_tac) >>
  qexists `c` >> rpt gen_tac >> strip_tac >>
  `code_jump_map_ok prog lo (build_offset_to_pc prog)` by
    metis_tac[code_labels_agree_jump_map_ok,
      fnPlanPlaceDfsBlockTheory.codegen_assembly_symbols_ok] >>
  first_x_assum (qspecl_then [`allow_own`, `lo`, `build_offset_to_pc prog`,
    `own`, `j`, `env`, `es0`, `qlast`, `qs`, `evs`, `q0`, `vs0`]
      mp_tac) >>
  simp[] >> disch_then irule >> first_assum ACCEPT_TAC
QED


Theorem normal_frame_symbolic_trace_prefix_own:
  !allow_own lo own j.
  joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j <= LENGTH evs /\
  code_labels_agree prog lo /\
  generate_context_plan unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
  codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl /\
  codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
  vs0.vs_code = own /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  asm_data_env_lo_ok lo prog env own /\ focus_s7_symbolic_context_own allow_own unit prog /\
  (!i stk PG G tn fn inst s oms om hs h.
    i < j /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
      ~in_revert_forward fn s /\ focus_s7_symbolic_guard_own lo cpl fn inst s) ==>
  ?n ast ss.
    asm_steps lo (build_offset_to_pc prog)
      prog n (entry_asm_state vs0 es0) = AsmOK ast /\
    sym_steps_mode allow_own prog env own n (sym_init (entry_asm_state vs0 es0)) = SymOK ss /\
    normal_frame_symbolic_plan_own allow_own lo env own rpolicy unit cpl prog vs0 es0
      (EL j (q0::qs)) ast ss
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`rpolicy`, `unit`, `cpl`, `prog`] mp_tac
    normal_frame_symbolic_trace_prefix_own_bounded >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `c` assume_tac) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  metis_tac[]
QED

Theorem normal_frame_symbolic_trace_prefix:
  !j.
  joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j <= LENGTH evs /\
  generate_context_plan unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
  codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl /\
  codegen_asm_entry_rel cpl prog vs0 (entry_asm_state vs0 es0) /\
  env = asm_data_env prog vs0.vs_code /\ focus_s7_symbolic_context unit prog /\
  (!i stk PG G tn fn inst s oms om hs h.
    i < j /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
      ~in_revert_forward fn s /\ focus_s7_symbolic_guard prog cpl fn inst s) ==>
  ?n ast ss.
    asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
      prog n (entry_asm_state vs0 es0) = AsmOK ast /\
    sym_steps prog env n (sym_init (entry_asm_state vs0 es0)) = SymOK ss /\
    normal_frame_symbolic_plan env rpolicy unit cpl prog vs0 es0
      (EL j (q0::qs)) ast ss
Proof
  gen_tac >> strip_tac >>
  `asm_static_wf prog /\ focus_s7_symbolic_context_own F unit prog` by
    fs[focus_s7_symbolic_context_def, focus_s7_symbolic_context_own_def] >>
  `codegen_asm_entry_rel_reloc (SND (compute_label_offsets prog))
      cpl prog vs0 (entry_asm_state vs0 es0)` by
    fs[codegen_asm_entry_rel_def, codegen_asm_entry_rel_reloc_def] >>
  qspecl_then [`F`, `SND (compute_label_offsets prog)`, `vs0.vs_code`, `j`]
    mp_tac normal_frame_symbolic_trace_prefix_own >>
  impl_tac
  >- (simp[code_labels_agree_refl, asmDataEnvTheory.asm_data_env_header_fdom,
           asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env] >>
      rewrite_tac[focus_s7_symbolic_guard_own_def, GSYM focus_s7_symbolic_guard_def] >>
      rpt gen_tac >> strip_tac >> metis_tac[]) >>
  disch_then (qx_choosel_then [`n`, `ast`, `ss`] strip_assume_tac) >>
  qexistsl [`n`, `ast`, `ss`] >>
  fs[sym_steps_mode_def] >> metis_tac[normal_frame_symbolic_plan_from_own]
QED

Theorem frame_stack_symbolic_plan_projection:
  !env rpolicy unit cpl prog vs0 es0 stk fn saved ra rest mem0 sentry ret srest labs0.
    frame_stack_symbolic_plan env rpolicy unit cpl prog vs0 es0 stk fn saved
      ra rest mem0 sentry ret srest labs0 ==>
    !tail. initial_ctx_rel_tail tail cpl prog unit.cu_context vs0 es0 ==>
      frame_stack_plan rpolicy unit cpl prog vs0 es0 stk fn saved ra rest mem0
Proof
  ho_match_mp_tac frame_stack_symbolic_plan_ind >> conj_tac
  >- (rpt strip_tac >> irule frame_stack_plan_entry >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> rpt strip_tac >>
  irule frame_stack_plan_call >> metis_tac[]
QED

Theorem normal_frame_symbolic_identity_projection:
  initial_ctx_rel_tail tail cpl prog unit.cu_context vs0 es0 /\
  normal_frame_symbolic_plan env rpolicy unit cpl prog vs0 es0 q ast ss ==>
  normal_frame_plan rpolicy unit cpl prog vs0 es0 q ast /\
  asm_sym_rel prog env ast ss
Proof
  Cases_on `q` >>
  simp[normal_frame_symbolic_plan_def] >> rpt strip_tac >>
  drule_all frame_stack_symbolic_plan_projection >> strip_tac >>
  gvs[active_frame_symbolic_plan_def, entry_frame_symbolic_plan_def,
      sym_frame_inv_def, normal_frame_plan_def, active_frame_plan_def] >>
  metis_tac[]
QED

Theorem sym_frame_inv_own_at_o1[simp]:
  !lo p env own ctx cp fn ret srest labs0 ps cs ss.
  sym_frame_inv_own_at ShapeO1 lo p env own ctx cp fn ret srest labs0 ps cs ss <=>
  sym_frame_inv_own lo p env own ctx cp fn ret srest labs0 ps cs ss
Proof
  simp[codegenSymRelTheory.sym_frame_inv_own_o1_def]
QED

Theorem body_plan_inv_reloc_at_o1[simp]:
  body_plan_inv_reloc_at ShapeO1 rpolicy unit cpl prog ctx lo (build_offset_to_pc prog) i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as
      ra pc_ret rest mem0 <=>
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo (build_offset_to_pc prog) i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as
      ra pc_ret rest mem0
Proof
  simp[fnBlockBodyStepsTheory.body_plan_inv_reloc_o1_alias_def]
QED

Theorem body_inv_reloc_at_o1[simp]:
  body_inv_reloc_at ShapeO1 rpolicy unit cpl prog ctx lo (build_offset_to_pc prog) i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as Inv
      ra pc_ret rest mem0 <=>
  body_inv_reloc rpolicy unit cpl prog ctx lo (build_offset_to_pc prog) i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs as Inv
      ra pc_ret rest mem0
Proof
  simp[fnBlockBodyStepsTheory.body_inv_reloc_o1_alias_def]
QED

Theorem entry_frame_plan_reloc_at_o1[simp]:
  entry_frame_plan_reloc_at ShapeO1 lo (build_offset_to_pc prog)
      rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0 <=>
  entry_frame_plan_reloc lo rpolicy unit cpl prog fn entry s ast ra pc_ret rest mem0
Proof
  simp[fnFramePrefixEntryTheory.entry_frame_plan_reloc_o1_alias_def]
QED

Theorem active_frame_plan_reloc_at_o1[simp]:
  active_frame_plan_reloc_at ShapeO1 lo (build_offset_to_pc prog)
      rpolicy unit cpl prog fn s a ra rest mem0 <=>
  active_frame_plan_reloc lo rpolicy unit cpl prog fn s a ra rest mem0
Proof
  simp[fnFramePrefixTheory.active_frame_plan_reloc_o1_alias_def]
QED

Theorem body_inv_abort_reloc_at_o1[simp]:
  body_inv_abort_reloc_at ShapeO1 rpolicy unit cpl prog ctx lo (build_offset_to_pc prog) i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast Inv
      ra pc_ret rest mem0 <=>
  body_inv_abort_reloc rpolicy unit cpl prog ctx lo (build_offset_to_pc prog) i fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast Inv
      ra pc_ret rest mem0
Proof
  simp[fnStaticAbortBoundaryTheory.body_inv_abort_reloc_o1_alias_def]
QED
