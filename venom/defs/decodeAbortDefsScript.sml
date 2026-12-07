Theory decodeAbortDefs
Ancestors
  venomEffects venomExecSemantics venomInst venomState list allocaRemapDefs

Definition decode_fault_at_def:
  decode_fault_at inst s <=>
    inst.inst_opcode = ASSERT /\
    ?c. inst.inst_operands = [c] /\ eval_operand c s = SOME 0w
End

Definition decode_prefix_opcode_def:
  decode_prefix_opcode op <=>
    ~is_terminator op /\ Eff_MEMORY NOTIN write_effects op /\
    ~is_alloca_op op /\ ~is_raw_fmp_opcode op /\ ~is_pseudo op /\
    op <> LOG /\ op <> MEMTOP
End

Definition decode_abort_run_def:
  (decode_abort_run [] s <=> F) /\
  (decode_abort_run (inst::rest) s <=>
     decode_fault_at inst s \/
     decode_prefix_opcode inst.inst_opcode /\
     ?s'. step_inst_base inst s = OK s' /\
          decode_abort_run rest (s' with vs_inst_idx := SUC s.vs_inst_idx))
End

(* The suffix aborts for every memory agreeing with s off P. *)
Definition decode_abort_off_def:
  decode_abort_off (P : num -> bool) fn s <=>
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      !m. (!i. ~P i ==> mem_byte_at m i = mem_byte_at s.vs_memory i) ==>
          decode_abort_run (DROP s.vs_inst_idx bb.bb_instructions)
            (s with vs_memory := m)
End

Definition in_decode_abort_prefix_def:
  in_decode_abort_prefix fn s <=> decode_abort_off (K F) fn s
End
