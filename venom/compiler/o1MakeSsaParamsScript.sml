Theory o1MakeSsaParams
Ancestors
  o1PassContract venomExecSemantics venomInst venomState fmpAnalysisProps
  fnFrameBoundaryInvoke list words

Definition make_ssa_params_in_range_def:
  make_ssa_params_in_range fn vs <=>
    !param idx.
      MEM param (fn_insts fn) /\
      (param.inst_opcode = PARAM \/ param.inst_opcode = FMP_PARAM) /\
      param.inst_operands = [Lit idx] ==>
      w2n idx < LENGTH vs.vs_params
End

Theorem make_ssa_no_entry_params_in_range:
  entry_fn_no_params fn ==> make_ssa_params_in_range fn vs
Proof
  rw[make_ssa_params_in_range_def] >>
  fs[entry_fn_no_params_def, EVERY_MEM] >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _`
    (qspec_then `param` mp_tac) >> gvs[is_param_opcode_def]
QED

Theorem make_ssa_params_in_range_entry:
  o1_ctx_shape C /\ C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME fn ==>
  make_ssa_params_in_range fn vs
Proof
  strip_tac >>
  `MEM fn C.ctx_functions /\ fn.fn_name = name` by
    metis_tac[venomInstTheory.lookup_function_MEM,
              fmpAnalysisPropsTheory.lookup_function_name] >>
  `entry_fn_no_params fn` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  metis_tac[make_ssa_no_entry_params_in_range]
QED

Theorem make_ssa_params_in_range_callee:
  ctx_invoke_param_arity_ok C /\ MEM caller C.ctx_functions /\
  MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE /\
  decode_invoke call = SOME (name,ops) /\
  lookup_function name C.ctx_functions = SOME callee /\
  eval_operands ops vs = SOME args /\ setup_callee callee args vs = SOME cs ==>
  make_ssa_params_in_range callee cs
Proof
  rpt strip_tac >>
  imp_res_tac setup_callee_frame >>
  `LENGTH args = LENGTH ops` by
    metis_tac[eval_operands_some_length] >>
  fs[ctx_invoke_param_arity_ok_def, make_ssa_params_in_range_def] >>
  metis_tac[]
QED
