Theory intCallPrologueStages
Ancestors
  intCallCallee moduleLowering compileEnv emitHelper venomInst
Libs
  monadsyntax

Theorem compile_internal_function_entry_stages:
  !ce params has_rb ctor ilen rt entry ce2 pc imm after.
    compile_internal_function_entry ce params has_rb ctor ilen rt entry =
      ((ce2,pc,imm),after) ==>
    ?reserved rb rb_end pr args_end pc_end.
      (if ctor /\ ilen > 0 then
         do ar <- compile_fixed_region_with_id ilen;
            return (SOME (SND ar).buf_operand) od
       else return NONE) entry = (imm,reserved) /\
      (if has_rb then
         do p <- emit_op PARAM [Lit 0w]; return (SOME p) od
       else return NONE) reserved = (rb,rb_end) /\
      compile_internal_prologue_args ce params (if has_rb then 1 else 0) rb_end =
        (pr,args_end) /\
      emit_op RETPC_PARAM [Lit (n2w (SND pr))] args_end = (pc,pc_end) /\
      ce2 = (FST pr) with
        <|ce_return_buf :=
            (case (rb,ce.ce_return_buf) of
               (SOME p,SOME (MemLoc off sz)) => SOME (PtrVar p sz)
             | _ => ce.ce_return_buf);
          ce_return_pc := SOME (PtrVar pc 0)|> /\
      (case rt of
         SOME ty => if ce.ce_returns_count > 0 then
                      do compile_alloc_buffer (type_memory_bytes ce ty);
                         return () od
                    else return ()
       | NONE => return ()) pc_end = ((),after)
Proof
  rpt gen_tac >>
  simp[compile_internal_function_entry_def, compile_internal_prologue_def,
       comp_bind_def, comp_return_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[]
QED
