(* Proof-only substitution of the selected user MLOAD result. *)
Theory asmOwnDecodeReadValue
Ancestors
  asmSymOwnCode asmSymSem asmSem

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
