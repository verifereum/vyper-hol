Theory functionInlinerRestoreContract
Ancestors
  extendRestoreGeometry loweringCallBudgetHistory pointerConfinedDefs
  venomInst venomWf venomState list pred_set relation

Definition inl_restore_confined_def:
  inl_restore_confined fn opening a mids closing r <=>
    ?v. (EL a opening.bb_instructions).inst_outputs = [v] /\
        !i w. MEM i (fn_insts fn) /\
              w IN pointer_derived_vars fn {v} /\ MEM (Var w) i.inst_operands ==>
              i = EL r closing.bb_instructions \/
              MEM i (inl_restore_interior opening a mids closing r)
End

Definition inl_restore_unwritten_edge_def:
  inl_restore_unwritten_edge fn v (lbl,k) next <=>
    ?bb inst. lookup_block lbl fn.fn_blocks = SOME bb /\
      get_instruction bb k = SOME inst /\ ~MEM v inst.inst_outputs /\
      (if is_terminator inst.inst_opcode then
         ?dst. MEM dst (extend_window_targets inst) /\ next = (dst,0)
       else next = (lbl,SUC k))
End

Definition inl_restore_redefined_before_use_def:
  inl_restore_redefined_before_use fn closing r roots <=>
    !v lbl k bb inst. v IN roots /\
      RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r) (lbl,k) /\
      lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME inst ==>
      ~MEM (Var v) inst.inst_operands
End

Definition inl_restore_discipline_def:
  inl_restore_discipline fn <=>
    !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
        (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
      ?opening a mids v.
        extend_restore_ok fn.fn_blocks opening a mids closing r /\
        inl_restore_confined fn opening a mids closing r /\
        (EL a opening.bb_instructions).inst_outputs = [v] /\
        inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v})
End
