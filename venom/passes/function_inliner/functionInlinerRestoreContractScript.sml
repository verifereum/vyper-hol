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

Definition extend_decode_window_ok_def:
  extend_decode_window_ok func b0 a mids bk r <=>
    extend_restore_ok func.fn_blocks b0 a mids bk r ==>
    !v. (EL a b0.bb_instructions).inst_outputs = [v] ==>
      let P = pointer_derived_vars func {v} in
      let slices =
        if b0 = bk then [(b0,SUC a,r)]
        else (b0,SUC a,LENGTH b0.bb_instructions)::
             MAP (\bb. (bb,0,LENGTH bb.bb_instructions)) mids ++ [(bk,0,r)]
      in
      EVERY (\(bb,lo,hi).
        let at = \j. EL j bb.bb_instructions in
        let reads = \j. ?x. x IN P /\ MEM (Var x) (at j).inst_operands in
        let barrier = \j.
          ~(pure_decode_opcode (at j).inst_opcode \/
            (at j).inst_opcode = ASSERT \/
            ((at j).inst_opcode = NOP /\ (at j).inst_operands = [] /\
             (at j).inst_outputs = []))
        in
        (!j. lo <= j /\ j < hi /\ (at j).inst_opcode = ASSERT ==>
             ?b. lo <= b /\ b < j /\ barrier b /\
                 !p. b < p /\ p <= j ==> ~reads p) /\
        (!k j. lo <= k /\ k < j /\ j < hi /\
               MEM (at k).inst_opcode [MLOAD; ILOAD; SHA3] /\ reads k /\
               (at j).inst_opcode = ASSERT /\
               (!p. k < p /\ p < j ==> ~barrier p) ==>
           ?len other total fits w.
             j = k + 3 /\
             (at k).inst_opcode = MLOAD /\
             (at k).inst_operands = [Var v] /\
             (at k).inst_outputs = [len] /\
             (at (k + 1)).inst_opcode = ADD /\
             (at (k + 1)).inst_operands = [other; Var len] /\
             (at (k + 1)).inst_outputs = [total] /\
             (at (k + 2)).inst_opcode = LT /\
             (at (k + 2)).inst_operands = [Var total; Lit w] /\
             (at (k + 2)).inst_outputs = [fits] /\
             (at j).inst_operands = [Var fits] /\
             (at j).inst_outputs = [])) slices
End
