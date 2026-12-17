Theory functionInlinerRestoreContract
Ancestors
  decodeAbortDefs ptrDiscipline arithmetic words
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
                 !p. b < p /\ p <= j ==> ~reads p)) slices
End

Definition inl_restore_discipline_def:
  inl_restore_discipline fn <=>
    !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
        (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
      ?opening a mids v.
        extend_restore_ok fn.fn_blocks opening a mids closing r /\
        extend_decode_window_ok fn opening a mids closing r /\
        inl_restore_confined fn opening a mids closing r /\
        (EL a opening.bb_instructions).inst_outputs = [v] /\
        inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v})
End

Definition inl_room_decoder_position_def:
  inl_room_decoder_position fn s <=>
    ?bb m.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      s.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
      (EL m bb.bb_instructions).inst_opcode = ASSERT /\
      !k. s.vs_inst_idx <= k /\ k < m ==>
        pure_decode_opcode (EL k bb.bb_instructions).inst_opcode \/
        (EL k bb.bb_instructions).inst_opcode = ASSERT \/
        (k = s.vs_inst_idx /\
         MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3])
End

Definition inl_room_fmp_position_def:
  inl_room_fmp_position pending_extend fn inst s <=>
    inst.inst_opcode = DALLOCA \/
    (inl_room_decoder_position fn s /\ ~pending_extend)
End

Definition inl_scoped_headroom_at_def:
  inl_scoped_headroom_at pending_extend C fn inst s <=>
    s.vs_alloca_next < 2 ** 254 /\
    (ctx_has_dalloca C /\ inl_room_fmp_position pending_extend fn inst s ==>
     w2n s.vs_fmp < 2 ** 254)
End

Definition inl_restore_interior_at_def:
  inl_restore_interior_at fn s <=>
    ?opening a mids closing r bb.
      extend_restore_ok fn.fn_blocks opening a mids closing r /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      s.vs_inst_idx < LENGTH bb.bb_instructions /\
      inl_restore_inside opening a mids closing r bb s.vs_inst_idx
End
