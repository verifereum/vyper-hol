(*
 * A straight prefix ending at a failing ASSERT, for every value its state
 * reads return.
 *
 * in_decode_abort_prefix fn s: the rest of s's block, run from s with the
 * base step, reaches a failing ASSERT through instructions that write no
 * memory and leave the block's control alone.  An instruction whose
 * output is not computed from its operands alone (a load, a storage or
 * environment read, GAS) may return every word, so a run that reads other
 * memory, storage or environment still reaches the failing ASSERT.
 *
 * The admitted opcodes come from the opcode tables: no terminator, no
 * memory write (which also excludes INVOKE and the external calls), no
 * ALLOCA, no raw free-memory-pointer operation, no pseudo instruction,
 * no LOG and no MEMTOP.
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
    op <> LOG /\ op <> MEMTOP
End

(* The opcodes whose step computes its outputs from its operands alone:
   exec_pure1/2/3, ASSIGN, OFFSET and BUMP. *)
Definition operand_only_opcode_def:
  operand_only_opcode op <=>
    MEM op [ADD; SUB; MUL; Div; SDIV; Mod; SMOD; Exp; ADDMOD; MULMOD;
            EQ; LT; GT; SLT; SGT; ISZERO; AND; OR; XOR; NOT; SHL; SHR; SAR;
            SIGNEXTEND; BYTE; ASSIGN; OFFSET; BUMP]
End

Definition decode_abort_run_def:
  (decode_abort_run [] s <=> F) /\
  (decode_abort_run (inst::rest) s <=>
     decode_fault_at inst s \/
     decode_prefix_opcode inst.inst_opcode /\
     ?s'. step_inst_base inst s = OK s' /\
          if inst.inst_outputs = [] \/ operand_only_opcode inst.inst_opcode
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
