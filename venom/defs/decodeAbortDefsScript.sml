(*
 * A straight prefix ending at a failing ASSERT, for every value its state
 * reads return.
 *
 * in_decode_abort_prefix uses a pure suffix ending at a failing ASSERT.
 * At a memory read the suffix must be anchored and fail for every value
 * substituted for the read's result.
 *)
Theory decodeAbortDefs
Ancestors
  venomEffects venomExecSemantics venomInst venomState list

Definition decode_fault_at_def:
  decode_fault_at inst s <=>
    inst.inst_opcode = ASSERT /\
    ?c. inst.inst_operands = [c] /\ eval_operand c s = SOME 0w
End

(* The opcodes whose step computes its outputs from its operands alone:
   exec_pure1/2/3, ASSIGN, OFFSET and BUMP. *)
Definition operand_only_opcode_def:
  operand_only_opcode op <=>
    MEM op [ADD; SUB; MUL; Div; SDIV; Mod; SMOD; Exp; ADDMOD; MULMOD;
            EQ; LT; GT; SLT; SGT; ISZERO; AND; OR; XOR; NOT; SHL; SHR; SAR;
            SIGNEXTEND; BYTE; ASSIGN; OFFSET; BUMP]
End

Definition pure_decode_opcode_def:
  pure_decode_opcode op <=> operand_only_opcode op /\ op <> BUMP
End

Theorem decode_window_step_vars:
  (MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
   pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  step_inst_base inst s = OK t ==>
  t = s with vs_vars := t.vs_vars
Proof
  strip_tac >> gvs[pure_decode_opcode_def, operand_only_opcode_def] >>
  gvs[step_inst_base_opcode_eqs, exec_pure1_def, exec_pure2_def, exec_pure3_def,
      exec_read1_def, AllCaseEqs(), LET_THM, update_var_def]
QED

Definition pure_decode_run_def:
  (pure_decode_run [] s <=> F) /\
  (pure_decode_run (inst::rest) s <=>
     decode_fault_at inst s \/
     (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
     ?s'. step_inst_base inst s = OK s' /\
          pure_decode_run rest (s' with vs_inst_idx := SUC s.vs_inst_idx))
End

Theorem pure_decode_run_append:
  !xs s. pure_decode_run xs s ==> !ys. pure_decode_run (xs ++ ys) s
Proof
  Induct >> simp[pure_decode_run_def] >> metis_tac[]
QED

Theorem pure_decode_take_prefix:
  !xs n s. pure_decode_run (TAKE n xs) s ==> pure_decode_run xs s
Proof
  Induct >> simp[pure_decode_run_def] >>
  rpt gen_tac >> Cases_on `n` >>
  simp[pure_decode_run_def] >> metis_tac[]
QED

Theorem pure_decode_run_requires_assert:
  !xs s. pure_decode_run xs s ==> ?i. MEM i xs /\ i.inst_opcode = ASSERT
Proof
  Induct >> simp[pure_decode_run_def, decode_fault_at_def] >> metis_tac[]
QED

Definition writes_between_def:
  writes_between insts v lo hi <=>
    ?i. lo <= i /\ i < hi /\ i < LENGTH insts /\
        MEM v (EL i insts).inst_outputs
End

Definition pure_dda_step_def:
  pure_dda_step insts i j <=>
    j < i /\ i < LENGTH insts /\
    pure_decode_opcode (EL j insts).inst_opcode /\
    ?v. MEM v (EL j insts).inst_outputs /\
        MEM (Var v) (EL i insts).inst_operands /\
        ~writes_between insts v (SUC j) i
End

Inductive anchored_before:
[~use:]
  (!insts k p v u j.
     u <= j /\ j <= k /\
     (j = k \/ (EL j insts).inst_opcode = ASSERT) /\
     RTC (pure_dda_step insts) j u /\
     MEM (Var v) (EL u insts).inst_operands /\
     ~writes_between insts v (MIN u p) (MAX u p) ==>
     anchored_before insts k p v)
[~pure:]
  (!insts k p v d.
     d < MIN k p /\ pure_decode_opcode (EL d insts).inst_opcode /\
     MEM v (EL d insts).inst_outputs /\
     ~writes_between insts v (SUC d) p /\
     (!w. MEM (Var w) (EL d insts).inst_operands ==>
          anchored_before insts k d w) ==>
     anchored_before insts k p v)
End

Definition read_window_anchored_def:
  read_window_anchored insts k m <=>
    k < m /\ m < LENGTH insts /\
    MEM (EL k insts).inst_opcode [MLOAD; ILOAD; SHA3] /\
    (EL m insts).inst_opcode = ASSERT /\
    !p. k < p /\ p <= m ==>
        (pure_decode_opcode (EL p insts).inst_opcode \/
         (EL p insts).inst_opcode = ASSERT) /\
        !v. MEM (Var v) (EL p insts).inst_operands ==>
            (?i. k <= i /\ i < p /\ MEM v (EL i insts).inst_outputs) \/
            anchored_before insts k p v
End

Definition decode_abort_prefix_at_def:
  decode_abort_prefix_at bb (s:venom_state) <=>
    if s.vs_inst_idx < LENGTH bb.bb_instructions /\
       MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
    then
      ?m s' out.
        read_window_anchored bb.bb_instructions s.vs_inst_idx m /\
        step_inst_base (EL s.vs_inst_idx bb.bb_instructions) s = OK s' /\
        (EL s.vs_inst_idx bb.bb_instructions).inst_outputs = [out] /\
        !v. pure_decode_run
              (TAKE (m - s.vs_inst_idx)
                 (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
              (update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx)
    else pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s
End

Definition in_decode_abort_prefix_def:
  in_decode_abort_prefix (fn:ir_function) (s:venom_state) <=>
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         decode_abort_prefix_at bb s
End

(* inst is the memory read at s's position in the block s runs, and that
   block's decode-abort prefix starts there. *)
Definition decode_read_at_def:
  decode_read_at (fn:ir_function) inst (s:venom_state) <=>
    MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         get_instruction bb s.vs_inst_idx = SOME inst /\
         decode_abort_prefix_at bb s
End
