Theory intCallInterleavedPrologueLayout
Ancestors
  intCallPrologueStages entryInternalPrologueAppend compileEnv context fragExec
  moduleLowering venomInst
Libs
  monadsyntax

Theorem interleaved_prologue_scratch_shape[local]:
  (case rt of
     SOME ty => if ce.ce_returns_count > 0 then
                  do compile_alloc_buffer (type_memory_bytes ce ty);
                     return () od
                else return ()
   | NONE => return ()) pc_end = ((),after) ==>
  after = pc_end \/ ?n b. compile_alloc_buffer n pc_end = (b,after)
Proof
  Cases_on `rt` >- simp[comp_return_def] >>
  Cases_on `ce.ce_returns_count > 0` >>
  simp[comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  pairarg_tac >> gvs[] >> metis_tac[]
QED

Theorem interleaved_prologue_layout:
  compile_internal_function_entry ce params has_rb ctor ilen rt entry =
    ((ce2,pc,imm),after) /\ cs_extends after final /\
  fn_has_code entry final func ==>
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
    cs_extends entry pc_end /\ cs_extends pc_end after /\
    fn_has_code entry reserved func /\ fn_has_code reserved rb_end func /\
    fn_has_code rb_end args_end func /\ fn_has_code args_end pc_end func /\
    fn_has_code pc_end after func /\
    (after = pc_end \/ ?n b. compile_alloc_buffer n pc_end = (b,after))
Proof
  strip_tac >> drule compile_internal_function_entry_stages >> strip_tac >>
  drule_all cs_extends_internal_entry_stages >> strip_tac >>
  `cs_extends entry rb_end` by
    (irule cs_extends_trans >> qexists_tac `reserved` >> simp[]) >>
  `cs_extends entry args_end` by
    (irule cs_extends_trans >> qexists_tac `rb_end` >> simp[]) >>
  `cs_extends entry pc_end` by
    (irule cs_extends_trans >> qexists_tac `args_end` >> simp[]) >>
  `cs_extends entry after` by
    (irule cs_extends_trans >> qexists_tac `pc_end` >> simp[]) >>
  `fn_has_code entry after func` by metis_tac[fn_has_code_split] >>
  `fn_has_code entry pc_end func /\ fn_has_code pc_end after func` by
    metis_tac[fn_has_code_split] >>
  `fn_has_code entry args_end func /\ fn_has_code args_end pc_end func` by
    metis_tac[fn_has_code_split] >>
  `fn_has_code entry rb_end func /\ fn_has_code rb_end args_end func` by
    metis_tac[fn_has_code_split] >>
  `fn_has_code entry reserved func /\ fn_has_code reserved rb_end func` by
    metis_tac[fn_has_code_split] >>
  map_every qexists_tac [`reserved`,`rb`,`rb_end`,`pr`,`args_end`,`pc_end`] >>
  simp[] >> irule interleaved_prologue_scratch_shape >> metis_tac[]
QED
