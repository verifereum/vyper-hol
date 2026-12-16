(* Decoding to fresh memory preserves the source bytes. *)
Theory abiDecodeAliasTest
Ancestors
  builtinAbi abiEncoder venomExecSemantics venomState context words
  exprLoweringProps valueEncodingDefs vyperABI
Libs
  wordsLib

Definition alias_compile_state_def:
  alias_compile_state = <| cs_next_var := 0; cs_next_label := 0;
    cs_next_id := 0; cs_current_bb := "entry"; cs_current_insts := [];
    cs_blocks := []; cs_data_sections := [] |>
End

Definition alias_bytes_def:
  alias_bytes = REPLICATE 31 (0w:word8) ++ [1w;1w] ++ REPLICATE 31 0w
End

Definition alias_initial_def:
  alias_initial = mstore 256 64w (mstore 288 1w
    (mstore 320 (n2w (2 ** 248))
      ((init_venom_state "entry") with
        vs_alloca_next := 384)))
End

Definition alias_code_def:
  alias_code = (SND (lower_abi_decode (Lit 256w) (DecBytestring 1) 64 64 64
    alias_compile_state)).cs_current_insts
End

Theorem alias_decode_preserves_input:
  case run_inst_seq alias_code alias_initial of
    OK actual => mload 256 actual = 64w /\
      mem_bytes_at 288 (LENGTH alias_bytes) actual.vs_memory = alias_bytes
  | _ => F
Proof
  EVAL_TAC
QED

Theorem alias_decode_returns_fresh_output:
  case run_inst_seq alias_code alias_initial of
    OK actual =>
      eval_operand (FST (lower_abi_decode (Lit 256w) (DecBytestring 1)
        64 64 64 alias_compile_state)) actual = SOME 384w
  | _ => F
Proof
  EVAL_TAC
QED

Theorem alias_decode_copies_value:
  case run_inst_seq alias_code alias_initial of
    OK actual =>
      val_in_memory (BaseTV (BytesT (Dynamic 1))) (vyperValue$BytesV [1w])
        384 actual.vs_memory
  | _ => F
Proof
  EVAL_TAC
QED
