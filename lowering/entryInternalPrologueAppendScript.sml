Theory entryInternalPrologueAppend
Ancestors
  entryCompileIntervals moduleLowering compileEnv context fragExec
  stmtLoweringMono abiDecoderAppend intCallPrologueShape venomInst
Libs
  monadsyntax

Theorem cs_appends_fixed_region:
  cs_appends (compile_fixed_region_with_id n)
Proof
  simp[compile_fixed_region_with_id_def] >>
  rpt (FIRST [CHANGED_TAC (simp[cs_appends_prims, cs_appends_return]),
    gen_tac, irule cs_appends_bind, irule cs_appends_ignore_bind, conj_tac])
QED

Theorem cs_appends_internal_prologue_args:
  cs_appends (compile_internal_prologue_args ce params idx)
Proof
  rw[cs_appends_def] >>
  drule compile_internal_prologue_args_shape >> strip_tac >>
  irule cs_extends_same_block >> simp[]
QED

Theorem cs_extends_internal_entry_stages:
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
  (case rt of
     SOME ty => if ce.ce_returns_count > 0 then
                  do compile_alloc_buffer (type_memory_bytes ce ty);
                     return () od
                else return ()
   | NONE => return ()) pc_end = ((),after) ==>
  cs_extends entry reserved /\ cs_extends reserved rb_end /\
  cs_extends rb_end args_end /\ cs_extends args_end pc_end /\
  cs_extends pc_end after
Proof
  `cs_appends (if ctor /\ ilen > 0 then
       do ar <- compile_fixed_region_with_id ilen;
          return (SOME (SND ar).buf_operand) od
     else return NONE)` by
    (IF_CASES_TAC >> simp[cs_appends_fixed_region, cs_appends_return, cs_appends_bind]) >>
  `cs_appends (if has_rb then
       do p <- emit_op PARAM [Lit 0w]; return (SOME p) od
     else return NONE)` by
    (IF_CASES_TAC >> simp[cs_appends_emit_helpers, cs_appends_return, cs_appends_bind]) >>
  `cs_appends (case rt of
       SOME ty => if ce.ce_returns_count > 0 then
                    do compile_alloc_buffer (type_memory_bytes ce ty);
                       return () od
                  else return ()
     | NONE => return ())` by
    (Cases_on `rt` >> simp[cs_appends_return] >>
     IF_CASES_TAC >> simp[comp_ignore_bind_def, cs_appends_abi_alloc_buffer,
                          cs_appends_return, cs_appends_bind]) >>
  rpt strip_tac >>
  fs[cs_appends_def] >>
  metis_tac[SRULE [cs_appends_def] cs_appends_emit_helpers,
            SRULE [cs_appends_def] cs_appends_internal_prologue_args]
QED
