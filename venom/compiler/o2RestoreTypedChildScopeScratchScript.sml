Theory o2RestoreTypedChildScopeScratch
Ancestors
  o2LoweringNamesUsersScratch loweringShapeDefs bodyFullExtendCodeCuts
  typedCopyDomain pointerConfinedDefs pointerClosure functionInlinerRestoreContract
  loweringCallBudgetHistory loweringStateRelDefs compilerInstructionSuffix
  runtimePeakMemoryCode stmtLowering compileEnv context fragExec venomInst
  pred_set list

(* Candidate statement, by read. Here R is the set of incoming derived names.
   The conclusion is a closed superset for the child plane of the proof. *)
Theorem typed_child_decode_scope:
  acyclic_struct_metadata ce.ce_struct_fields /\
  compile_state_ok sc /\
  plain_operand (K T) sc dst /\ plain_operand (K T) sc src /\
  (!v. v IN R ==> not_fresh_at sc v) /\
  (!v. src = Var v ==> v NOTIN R) /\
  compile_store_memory_typed ce dst dty src sty sc = ((),sc') ==>
  ?A. R SUBSET A /\
    (!v. v IN A DIFF R ==>
      ?i. MEM i (added_insts sc sc') /\ MEM v i.inst_outputs) /\
    (!i x y. MEM i (added_insts sc sc') /\
      is_pointer_preserving_op i.inst_opcode /\ MEM (Var x) i.inst_operands /\
      x IN A /\ MEM y i.inst_outputs ==> y IN A) /\
    (!i x. MEM i (added_insts sc sc') /\
      MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT] /\
      MEM (Var x) i.inst_operands ==> x NOTIN A)

Proof
  cheat
QED

val typed_stage_site = ``
  \ce src sty elem sa scratch sf fn opening a mids closing r src_base off src_elem dst_elem sc sc'.
    sty <> elem /\
    stage_extend_source ce src sty elem sa = (scratch,sf) /\
    fn_has_code sa sf fn /\
    extend_restore_ok fn.fn_blocks opening a mids closing r /\
    MEM (EL a opening.bb_instructions) (added_insts sa sf) /\
    ?len payload bytes count dst_base dst_off
      after_load after_mul before_alloc after_alloc after_read after_store
      after_src_base before_loop loop loop_body after_off after_dst_off after_src_elem.
      emit_op MLOAD [src] sa = (len,after_load) /\
      emit_op MUL [len; Lit (n2w (type_memory_bytes ce elem))] after_load =
        (payload,after_mul) /\
      emit_op ADD [Lit 32w; payload] after_mul = (bytes,before_alloc) /\
      compile_alloc_dynamic bytes before_alloc = (scratch,after_alloc) /\
      emit_op MLOAD [src] after_alloc = (count,after_read) /\
      emit_void MSTORE [scratch;count] after_read = ((),after_store) /\
      emit_op ADD [src;Lit 32w] after_store = (src_base,after_src_base) /\
      emit_op ADD [scratch;Lit 32w] after_src_base = (dst_base,before_loop) /\
      begin_slot_loop "typed_elem_copy" count before_loop = (loop,loop_body) /\
      emit_op MUL [Var (FST loop); Lit (n2w (type_memory_bytes ce sty))]
        loop_body = (off,after_off) /\
      emit_op MUL [Var (FST loop); Lit (n2w (type_memory_bytes ce elem))]
        after_off = (dst_off,after_dst_off) /\
      emit_op ADD [src_base;off] after_dst_off = (src_elem,after_src_elem) /\
      emit_op ADD [dst_base;dst_off] after_src_elem = (dst_elem,sc) /\
      compile_store_memory_typed ce dst_elem elem src_elem sty sc = ((),sc') /\
      end_slot_loop loop sc' = ((),sf)
``;

val typed_child_in_extend = ``
  \ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc'.
    compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
    compile_state_ok st /\ shape_state st /\
    cenv_shape_mode_ok (K T) F st ce /\
    value_shape_ok (not_fresh_at st) st vv /\ plain_operand (not_fresh_at st) st dst /\
    acyclic_struct_metadata ce.ce_struct_fields /\ wf_function fn /\
    (EL a opening.bb_instructions).inst_outputs = [root] /\
    MEM (EL r closing.bb_instructions) (added_insts st st') /\
    fn_has_code st st' fn /\
    (?pre post. fn_insts fn = pre ++ added_insts st st' ++ post /\
       EVERY (shape_inst_names (\v. not_fresh_at st v \/ ~not_fresh_at st' v))
         (pre ++ post)) /\
    ?src sa sf.
      unwrap_value ce vv st = (src,sa) /\
      ^typed_stage_site ce src sty elem sa (Var root) sf fn opening a mids closing r
        src_base off src_elem dst_elem sc sc'
``;

Theorem typed_child_source_add_and_offset_excluded:
  ^typed_child_in_extend ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc' /\
  inl_restore_confined fn opening a mids closing r ==>
  !v. (src_elem = Var v \/ off = Var v) ==>
    not_fresh_at sc v /\ v NOTIN pointer_derived_vars fn {root}
Proof
  cheat
QED

val child_outputs = ``
  \sc sc'. {v | ?i. MEM i (added_insts sc sc') /\ MEM v i.inst_outputs}
``;

Theorem typed_child_surrounding_writer_closure:
  R SUBSET pointer_derived_vars fn {root} /\ R SUBSET A /\
  A DIFF R SUBSET ^child_outputs sc sc' /\
  (!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts sc sc') ==>
    (!x. MEM (Var x) i.inst_operands ==> x NOTIN ^child_outputs sc sc') /\
    (!y. MEM y i.inst_outputs ==> y NOTIN ^child_outputs sc sc')) ==>
  !i x y. MEM i (fn_insts fn) /\ ~MEM i (added_insts sc sc') /\
    is_pointer_preserving_op i.inst_opcode /\ MEM (Var x) i.inst_operands /\
    x IN A UNION (pointer_derived_vars fn {root} DIFF ^child_outputs sc sc') /\
    MEM y i.inst_outputs ==>
    y IN A UNION (pointer_derived_vars fn {root} DIFF ^child_outputs sc sc')
Proof
  cheat
QED

Theorem typed_child_full_window_fence:
  ^typed_child_in_extend ce dst loc elem cap sty vv st st' fn opening a mids closing r root
    src_base off src_elem dst_elem sc sc' /\
  inl_restore_confined fn opening a mids closing r ==>
  (!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts sc sc') ==>
    (!x. MEM (Var x) i.inst_operands ==> x NOTIN ^child_outputs sc sc') /\
    (!y. MEM y i.inst_outputs ==> y NOTIN ^child_outputs sc sc')) /\
  (!i x. MEM i (added_insts sc sc') /\ MEM (Var x) i.inst_operands ==>
    not_fresh_at sc x \/ x IN ^child_outputs sc sc')
Proof
  cheat
QED
