(* A straight prefix ending at a static storage or log fault. *)
Theory staticAbortDefs
Ancestors
  venomInst venomState list

Definition static_abort_terminal_opcode_def:
  static_abort_terminal_opcode (opc : opcode) <=>
    MEM opc [SSTORE; TSTORE; LOG; CREATE; CREATE2]
End

Definition static_only_abort_opcode_def:
  static_only_abort_opcode (opc : opcode) <=>
    MEM opc [SSTORE; TSTORE; LOG]
End

Definition static_abort_terminal_arity_def:
  static_abort_terminal_arity (opc : opcode) (topics : num) =
    if opc = LOG then 2 + topics
    else if opc = CREATE then 3
    else if opc = CREATE2 then 4
    else 2
End

Definition static_abort_pair_def:
  static_abort_pair (bb : basic_block) (i : num) (j : num) <=>
    i <= j /\ j < LENGTH bb.bb_instructions /\
    MEM (EL j bb.bb_instructions).inst_opcode
      [SSTORE; TSTORE; LOG; CREATE; CREATE2] /\
    !k inst.
      i <= k /\ k < j /\ get_instruction bb k = SOME inst ==>
      ~is_terminator inst.inst_opcode /\
      ~MEM inst.inst_opcode
        [INVOKE; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
         SSTORE; TSTORE; LOG]
End

Definition static_abort_at_def:
  static_abort_at (bb : basic_block) (i : num) <=>
    ?j. static_abort_pair bb i j
End

Definition in_static_abort_prefix_def:
  in_static_abort_prefix (fn : ir_function) (s : venom_state) <=>
    s.vs_call_ctx.cc_static /\
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         static_abort_at bb s.vs_inst_idx
End

Theorem static_abort_pair_terminal_opcode:
  static_abort_pair bb i j ==>
  static_abort_terminal_opcode (EL j bb.bb_instructions).inst_opcode
Proof
  simp[static_abort_pair_def, static_abort_terminal_opcode_def]
QED
