Theory o2FunctionInlinerContract
Ancestors
  functionInlinerContract o2PassContract o2UnitShapeDefs o1PassContract
  unitShapeDefs functionInlinerDefs functionInlinerPtrCheck ptrDiscipline
  o2PtrRow o2PtrRowBase functionInlinerScopedGuard callLayoutDefs paramLayout fcgDefs venomInst venomWf list string

Definition inliner_shape_ok_at_def:
  inliner_shape_ok_at ShapeO1 C = inliner_shape_ok C /\
  inliner_shape_ok_at ShapeO2 C =
    let R = reachable_ctx C in
    ctx_inst_ids_distinct C /\
    EVERY wf_function C.ctx_functions /\
    ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions) /\
    o1_ctx_shape_at ShapeO2 R /\
    EVERY fn_defs_reach_uses R.ctx_functions /\
    EVERY fn_phis_cover_preds R.ctx_functions /\
    EVERY (\fn.
      param_layout_ok fn /\ opaque_use_ok fn /\ retpc_shape_ok fn /\
      EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts fn)) = 1)
        (FLAT (MAP (\i. i.inst_outputs)
           (FILTER (\i. i.inst_opcode = PARAM) (fn_insts fn)))) /\
      EVERY (\inst.
        (inst.inst_opcode = PHI ==>
          EVERY (\op. !l. op = Label l ==> MEM l (fn_labels fn))
            inst.inst_operands) /\
        (inst.inst_opcode = INVOKE ==>
          ALL_DISTINCT inst.inst_outputs /\
          EVERY (\op. !v. op = Var v ==> ~MEM v inst.inst_outputs)
            (TL inst.inst_operands)))
        (fn_insts fn))
      R.ctx_functions /\
    (!caller inst callee args.
       MEM caller R.ctx_functions /\ MEM inst (fn_insts caller) /\
       MEM callee R.ctx_functions /\ inst.inst_opcode = INVOKE /\
       inst.inst_operands = Label callee.fn_name :: args ==>
       IS_SOME (fn_retpc_param callee) /\
       LENGTH (rotate_invoke_ops inst.inst_operands) =
         LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) /\
       EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
         (fn_return_insts callee)) /\
    (!fn other. MEM fn R.ctx_functions /\ MEM other R.ctx_functions /\
       fn.fn_name <> other.fn_name ==> ~MEM other.fn_name (fn_labels fn)) /\
    (!entry fn inst args.
       R.ctx_entry = SOME entry /\ MEM fn R.ctx_functions /\
       MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
       inst.inst_operands <> Label entry :: args) /\
    (?rank : string -> num.
       !caller callee. fn_directly_calls R caller callee ==>
                       rank callee < rank caller) /\
    (!fn inst. MEM fn R.ctx_functions /\ MEM inst (fn_insts fn) /\
       inst.inst_opcode = DJMP ==> R.ctx_entry = SOME fn.fn_name) /\
    (!fn g inst l. MEM fn R.ctx_functions /\ MEM g R.ctx_functions /\
       MEM inst (fn_insts fn) /\ fn_data_label_operand inst l ==>
       ~MEM l (fn_labels g) /\ ~isPREFIX "inl" l)
End

Definition inliner_stage_inv_with_taint_at_def:
  (inliner_stage_inv_with_taint_at retaint ShapeO1 D C vs <=>
    inliner_shape_ok_at ShapeO1 C /\ src_inv_of retaint fn_ptr_ok D C vs /\
    (?P W. (!nm. W nm SUBSET P nm) /\
           EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
             C.ctx_functions /\ inline_ptr_ok P W (reachable_ctx C))) /\
  (inliner_stage_inv_with_taint_at retaint ShapeO2 D C vs <=>
    inliner_shape_ok_at ShapeO2 C /\ src_inv_of retaint o2_ptr_ok D C vs /\
    (?P W. (!nm. W nm SUBSET P nm) /\
           EVERY (\fn. fn_defs_reach_uses fn /\
                        o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
                        ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn))
             C.ctx_functions /\ inline_ptr_ok P W (reachable_ctx C)))
End

Definition inliner_stage_inv_at_f_def:
  inliner_stage_inv_at = inliner_stage_inv_with_taint_at F
End

Theorem inliner_stage_inv_at_def =
  PURE_REWRITE_RULE [GSYM inliner_stage_inv_at_f_def, GSYM o1_src_inv_of_fn_ptr_ok]
    (CONJ_LIST 2 inliner_stage_inv_with_taint_at_def
     |> map (Q.INST [`retaint` |-> `F`] o SPEC_ALL) |> LIST_CONJ)

Definition inliner_o2_input_memory_ok_at_def:
  inliner_o2_input_memory_ok_at retaint C vs <=>
    (?lo. fixed_region_reserved lo C /\ ptr_discipline_of retaint o2_ptr_ok lo C vs /\
      !stk PG G tn fn inst s.
        frame_reachable_while retaint (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
          vs C stk PG G tn fn inst s ==>
        (ptr_state_ok lo G tn fn inst s \/ cut_safe_decode_stop G tn fn s) /\
        allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)) /\
    mem_inv (\ctx fn inst s.
      inst_mem_below_frontiers inst s \/ in_revert_forward fn s \/
      cut_safe_decode_read_at fn inst s) C vs
End

Definition function_inliner_pass_correct_for_guard_at_def:
  function_inliner_pass_correct_for_guard_at guard retaint shape <=>
    !D C vs threshold.
      let C' = function_inliner_ctx threshold C in
      o1_run_state_ok vs /\ dead_wf D /\
      inliner_stage_inv_with_taint_at retaint shape D C vs /\ guard C /\
      inlined_allocas_fit vs C' /\ inlined_dallocas_fit vs C' /\
      (case shape of
         ShapeO1 => inliner_input_memory_ok_at retaint C vs
       | ShapeO2 => inliner_o2_input_memory_ok_at retaint C vs) /\
      mem_inv (\ctx fn inst s.
        s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
        (ctx_has_dalloca ctx ==> w2n s.vs_fmp < 2 ** 254)) C' vs ==>
      ctx_sim D C C' vs vs /\ inliner_stage_inv_with_taint_at retaint shape D C' vs
End

Definition function_inliner_pass_correct_stmt_with_taint_at_def:
  function_inliner_pass_correct_stmt_with_taint_at retaint shape <=>
    function_inliner_pass_correct_for_guard_at
      (case shape of
         ShapeO1 => inliner_input_guard
       | ShapeO2 => \C. inliner_scoped_input_guard C /\
           !f b a m k r.
             MEM f (reachable_ctx C).ctx_functions ==>
             extend_decode_window_ok f b a m k r) retaint shape
End

Definition function_inliner_pass_correct_stmt_at_f_def:
  function_inliner_pass_correct_stmt_at shape <=>
    function_inliner_pass_correct_stmt_with_taint_at F shape
End

Theorem function_inliner_pass_correct_stmt_at_def =
  PURE_REWRITE_RULE [function_inliner_pass_correct_stmt_with_taint_at_def,
    function_inliner_pass_correct_for_guard_at_def,
    GSYM inliner_stage_inv_at_f_def, GSYM inliner_input_memory_ok_f_def]
    function_inliner_pass_correct_stmt_at_f_def

Theorem inliner_shape_ok_at_o1[simp]:
  inliner_shape_ok_at ShapeO1 = inliner_shape_ok
Proof
  simp[FUN_EQ_THM, inliner_shape_ok_at_def]
QED

Theorem inliner_stage_inv_at_o1[simp]:
  inliner_stage_inv_at ShapeO1 = inliner_stage_inv
Proof
  simp[FUN_EQ_THM, inliner_stage_inv_at_def, inliner_stage_inv_def]
QED

Theorem function_inliner_pass_correct_stmt_at_o1[simp]:
  function_inliner_pass_correct_stmt_at ShapeO1 = function_inliner_pass_correct_stmt
Proof
  simp[function_inliner_pass_correct_stmt_at_def, function_inliner_pass_correct_stmt_def,
       AC CONJ_ASSOC CONJ_COMM]
QED
