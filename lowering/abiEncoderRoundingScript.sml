(* The emitted low-five-bit mask computes the ABI contractABI$ceil32 length. *)
Theory abiEncoderRounding
Ancestors
  venomMemProps contractABI contractABIProps[qualified,ignore_grammar] words arithmetic
Libs wordsLib

Theorem abi_encoder_round_ceil32:
  cnt + 31 < dimword (:256) ==>
  (0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE0w:bytes32) &&
    (31w + n2w cnt) = n2w (contractABI$ceil32 cnt)
Proof
  strip_tac >>
  `31w + (n2w cnt:bytes32) = n2w (cnt+31)` by simp[word_add_n2w, ADD_COMM] >>
  asm_simp_tac (srw_ss()) [contractABIPropsTheory.abi_encoder_round_mask_n2w, ceil32_def]
QED

Theorem abi_encoder_ceil32_bounds:
  cnt <= contractABI$ceil32 cnt /\ contractABI$ceil32 cnt < cnt+32
Proof
  simp_tac bool_ss [le_ceil32] >>
  mp_tac (Q.SPEC `cnt+31` (MATCH_MP DIVISION (DECIDE ``0 < 32:num``))) >>
  simp[ceil32_def] >> decide_tac
QED
