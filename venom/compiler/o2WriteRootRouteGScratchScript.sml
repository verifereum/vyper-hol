(* Route G scratch statement for the return-buffer operand. *)
Theory o2WriteRootRouteGScratch
Ancestors
  loweringInvokeIndex invokeCopyFwdCommonDefs readonlyMemoryArgsDefs venomCompilerWf
  list pair pred_set

(* The row's INVOKE operand is itself the tagged root. *)
Theorem lowered_return_buffer_operand_excludes_write_destinations:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts (addr:address) mods = SOME art /\
  exports_ok layouts addr mods exps /\ unit_wf unit ==>
  !func call r.
    MEM func unit.cu_context.ctx_functions /\ MEM call (fn_insts func) /\
    call.inst_opcode = INVOKE /\ 1 < LENGTH call.inst_operands /\
    EL 1 call.inst_operands = Var r /\
    icf_invoke_has_ret_buf (icf_fn_meta_of unit.cu_context)
      unit.cu_context.ctx_functions call ==>
    r IN alloca_roots func /\
    !i ops d. MEM i (fn_insts func) /\ mem_write_ops i = SOME ops /\
      ops.iao_ofst = Var d ==> d NOTIN pointer_derived_vars func {r}
Proof
  cheat
QED
