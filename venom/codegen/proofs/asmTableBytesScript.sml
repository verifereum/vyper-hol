Theory asmTableBytes
Ancestors
  asmIR asmToBytecodeProofs symbolResolve venomLayout vfmTypes
  arithmetic list rich_list words byte cv_std divides

val _ = augment_srw_ss [rewrites [dimindex_256]];

Theorem table_word_bytes:
  n < 2 ** (8 * symbol_size) ==>
  DROP (32 - symbol_size) (word_to_bytes (n2w n : bytes32) T) =
    pad_bytes symbol_size (encode_num_bytes n)
Proof
  simp[symbol_size_def] >> strip_tac >>
  `n < dimword (:256)` by fs[dimword_def] >>
  `TAKE 2 (bytes_of_num 32 n) = [n2w n; n2w (n DIV 256)]` by
    (qspecl_then [`bytes_of_num 32 n`, `1`] mp_tac TAKE_EL_SNOC >>
     qspecl_then [`bytes_of_num 32 n`, `0`] mp_tac TAKE_EL_SNOC >>
     simp[SNOC_APPEND, EL_bytes_of_num]) >>
  simp[GSYM word_to_bytes_be_def, word_to_bytes_be_eq_bytes_of_num,
       w2n_n2w, LESS_MOD, DROP_REVERSE, BUTLASTN_TAKE_UNCOND] >>
  `encode_num_bytes_fuel 2 n = encode_num_bytes n` by
    (irule encode_num_bytes_fuel_eq >> simp[]) >>
  `n DIV 256 DIV 256 = 0` by simp[DIV_EQ_0, DIV_LT_X] >>
  qpat_x_assum `encode_num_bytes_fuel 2 n = _` (SUBST1_TAC o SYM) >>
  Cases_on `n = 0` >> Cases_on `n DIV 256 = 0` >>
  gvs[SRULE [] (Q.SPEC `1` (CONJUNCT2 encode_num_bytes_fuel_def)),
      SRULE [] (Q.SPEC `0` (CONJUNCT2 encode_num_bytes_fuel_def)),
      encode_num_bytes_fuel_def, pad_bytes_def] >> EVAL_TAC
QED

Theorem table_bytes_offset_inj:
  m < 2 ** (8 * symbol_size) /\ n < 2 ** (8 * symbol_size) /\
  pad_bytes symbol_size (encode_num_bytes m) =
    pad_bytes symbol_size (encode_num_bytes n) ==>
  m = n
Proof
  strip_tac >>
  qpat_x_assum `pad_bytes _ _ = _`
    (mp_tac o AP_TERM ``\bs. word_of_bytes F (0w:bytes32) (REVERSE bs)``) >>
  `m < dimword (:256) /\ n < dimword (:256)` by
    fs[symbol_size_def, dimword_def] >>
  simp[word_of_bytes_pad_encode_roundtrip, compute_divides, n2w_11, LESS_MOD]
QED
