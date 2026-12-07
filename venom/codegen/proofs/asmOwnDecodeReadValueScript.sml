(* Proof-only substitution of user memory-read results. *)
Theory asmOwnDecodeReadValue
Ancestors
  asmSymOwnCode asmSymSem asmSem asmIR list

Definition own_decode_read_value_def:
  own_decode_read_value (off : bytes32) (w : bytes32) (ss : sym_state) =
    ss with <| sym_base := asm_next
                 (ss.sym_base with as_memory :=
                    asm_expand_memory (w2n off + 32) ss.sym_base.as_memory);
               sym_stack := Val w :: TL ss.sym_stack |>
End

Theorem own_decode_read_value_fields:
  ss.sym_stack = Val off :: rest ==>
  let mem = asm_expand_memory (w2n off + 32) ss.sym_base.as_memory in
  let ss' = own_decode_read_value off w ss in
    ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
    ss'.sym_base.as_memory = mem /\
    ss'.sym_stack = Val w :: rest /\
    ss'.sym_base.as_requests = ss.sym_base.as_requests /\
    ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  strip_tac >> simp[own_decode_read_value_def, asm_next_def]
QED

Definition own_decode_read_opcode_def:
  (own_decode_read_opcode NONE = AsmOp "MLOAD") /\
  (own_decode_read_opcode (SOME (sz:bytes32)) = AsmOp "SHA3")
End

Definition own_decode_read_args_def:
  (own_decode_read_args (off:bytes32) NONE = [off]) /\
  (own_decode_read_args off (SOME sz) = [off; sz])
End

Definition own_decode_read_result_def:
  (own_decode_read_result off NONE w ss = own_decode_read_value off w ss) /\
  (own_decode_read_result off (SOME sz) w ss =
    ss with <| sym_base := asm_next
                 (ss.sym_base with as_memory :=
                    if sz = 0w then ss.sym_base.as_memory
                    else asm_expand_memory (w2n off + w2n sz) ss.sym_base.as_memory);
               sym_stack := Val w :: DROP 2 ss.sym_stack |>)
End

Theorem own_decode_read_opcode_cases:
  own_decode_read_opcode read_size = AsmOp "MLOAD" \/
  own_decode_read_opcode read_size = AsmOp "SHA3"
Proof
  Cases_on `read_size` >> simp[own_decode_read_opcode_def]
QED
