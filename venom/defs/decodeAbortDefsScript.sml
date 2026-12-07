(*
 * A straight prefix ending at a failing ASSERT, for every value its state
 * reads return.
 *
 * The prefix executes within one block until a failing ASSERT. MLOAD,
 * ILOAD and SHA3 may return every word. Other instructions step on the
 * state directly.
 *
 * The prefix disallows terminators, memory writes, allocation, raw
 * free-memory-pointer operations, pseudo instructions, LOG, MEMTOP and GAS.
 *)
Theory decodeAbortDefs
Ancestors
  venomEffects venomExecSemantics venomInst venomState list

Definition decode_fault_at_def:
  decode_fault_at inst s <=>
    inst.inst_opcode = ASSERT /\
    ?c. inst.inst_operands = [c] /\ eval_operand c s = SOME 0w
End

Definition decode_prefix_opcode_def:
  decode_prefix_opcode op <=>
    ~is_terminator op /\ Eff_MEMORY NOTIN write_effects op /\
    ~is_alloca_op op /\ ~is_raw_fmp_opcode op /\ ~is_pseudo op /\
    op <> LOG /\ op <> MEMTOP /\ op <> GAS
End

Definition decode_abort_run_def:
  (decode_abort_run [] s <=> F) /\
  (decode_abort_run (inst::rest) s <=>
     decode_fault_at inst s \/
     decode_prefix_opcode inst.inst_opcode /\
     ?s'. step_inst_base inst s = OK s' /\
          if inst.inst_outputs = [] \/ ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]
          then decode_abort_run rest (s' with vs_inst_idx := SUC s.vs_inst_idx)
          else
            ?out. inst.inst_outputs = [out] /\
                  !v. decode_abort_run rest
                        (update_var out v s' with
                           vs_inst_idx := SUC s.vs_inst_idx))
End

Definition in_decode_abort_prefix_def:
  in_decode_abort_prefix (fn:ir_function) (s:venom_state) <=>
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         decode_abort_run (DROP s.vs_inst_idx bb.bb_instructions) s
End
