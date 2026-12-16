(* Metadata, rather than a fresh standalone source gate, bounds decoded byte
   payloads even when a child's actual suffix exceeds its own size bound. *)
Theory abiDecoderValidBytesInput
Ancestors
  abiValidBytes abiDecoderFrame abiDecoderValidContract abiDecoderValidBytes abiDecoderBytes abiDecoderBytesTyped
  abiDecoderString abiDecoderTypedContract abiDecoderContract abiDecoderCoherence
  abiDecoderReentry abiDecoderBytesShape
  compileEnv valueEncoding vyperABI vyperValue contractABI
  venomState words list arithmetic

Theorem abi_decoder_dynamic_bytes_value:
  dec (Bytes NONE) bs = contractABI$BytesV (TAKE (abi_head_word bs) (DROP 32 bs)) /\
  dec String bs = contractABI$BytesV (TAKE (abi_head_word bs) (DROP 32 bs))
Proof
  simp_tac bool_ss [dec_def, GSYM abi_head_word_def, LET_THM]
QED

Theorem abi_decoder_valid_bytes_metadata:
  (ty = BaseT (BytesT (Dynamic n)) \/ ty = BaseT (StringT n)) /\
  abi_decoder_metadata ce env ty tv di (dec (vyper_to_abi_type env ty) bs) v ==>
  ?at payload. vyper_to_abi_type env ty = at /\ (at = Bytes NONE \/ at = String) /\
    dec at bs = contractABI$BytesV payload /\ LENGTH payload <= n /\
    (!mem d. val_in_memory (BaseTV (BytesT (Dynamic n))) (vyperValue$BytesV payload) d mem /\
      val_in_memory (BaseTV (StringT n)) (StringV (MAP (CHR o w2n) payload)) d mem ==>
      val_in_memory tv v d mem)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qexistsl_tac [`vyper_to_abi_type env ty`, `TAKE (abi_head_word bs) (DROP 32 bs)`] >>
  gvs[abi_decoder_metadata_def, abi_decoder_dynamic_bytes_value, LET_THM, abi_to_vyper_def,
      compatible_bound_def, evaluate_type_def, AllCaseEqs(),
      Excl "dec_def", Excl "valid_enc_def"]
QED

Theorem abi_decoder_valid_bytes_input:
  (ty = BaseT (BytesT (Dynamic n)) \/ ty = BaseT (StringT n)) /\
  (base_op = Lit 0w \/ opc = MLOAD) /\
  abi_decoder_valid_pre ce env sf ty tv bs v st src dst opc base_op hi B sb d b cap initial ==>
  ?at payload. abi_decoder_valid_bytes_pre n at bs payload st src dst opc base_op hi B sb d
      (abi_decoder_prune_vars st.cs_next_var initial) /\
    type_to_abi_dec_info sf ce ty = DecBytestring n /\
    type_memory_bytes ce ty = abi_decode_bytes_copy_size n /\
    (!mem. val_in_memory (BaseTV (BytesT (Dynamic n))) (vyperValue$BytesV payload) d mem /\
      val_in_memory (BaseTV (StringT n)) (StringV (MAP (CHR o w2n) payload)) d mem ==>
      val_in_memory tv v d mem)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (INST_TYPE [alpha |-> ``:string``, beta |-> ``:num``] abi_valid_bytes_lowering) >>
  impl_tac >- asm_simp_tac bool_ss [] >> strip_tac >>
  qhdtm_assum `abi_decoder_valid_pre`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_decoder_valid_pre_def]) >>
  drule_all abi_decoder_valid_bytes_metadata >>
  disch_then (qx_choose_then `at` (qx_choose_then `payload`
    (MAP_EVERY assume_tac o CONJUNCTS))) >>
  qhdtm_assum `abi_decoder_ranges`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_decoder_ranges_def]) >>
  mp_tac (cj 3 abi_decoder_bytes_copy_size) >> strip_tac >>
  `n < dimword (:256)` by
    (qpat_assum `d + type_memory_bytes ce ty < _` mp_tac >>
     asm_simp_tac bool_ss [] >> decide_tac) >>
  `vyper_decode_valid_enc at bs` by metis_tac[] >>
  drule_all abi_valid_bytes_decode >> strip_tac >>
  `base_op <> Lit 0w \/ opc = MLOAD ==>
    B + sb + 32 + LENGTH payload <= d \/ d + abi_decode_bytes_copy_size n <= B + sb` by
    (strip_tac >> `opc = MLOAD` by metis_tac[] >>
     qpat_x_assum `opc = MLOAD ==> _` drule >>
     simp_tac bool_ss [abi_footprint_disjoint_def, listTheory.EVERY_DEF, pairTheory.FST,
       pairTheory.SND] >> asm_simp_tac bool_ss [] >>
     disch_then (qspecl_then [`d`, `abi_decode_bytes_copy_size n`] mp_tac) >>
     simp[] >> decide_tac) >>
  `abi_decoder_valid_bytes_pre n at bs payload st src dst opc base_op hi B sb d
     (abi_decoder_prune_vars st.cs_next_var initial)` by
    (asm_simp_tac bool_ss [abi_decoder_valid_bytes_pre_def, abi_decoder_prune_fresh,
      abi_decoder_prune_eval, abi_decoder_prune_source] >>
     metis_tac[]) >>
  qexistsl_tac [`at`, `payload`] >> asm_simp_tac bool_ss [] >>
  rpt strip_tac >> first_x_assum irule >> asm_simp_tac bool_ss []
QED
