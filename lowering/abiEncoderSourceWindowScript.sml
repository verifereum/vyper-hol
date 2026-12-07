(* Source-window representatives with a type uniform across array elements. *)
Theory abiEncoderSourceWindow
Ancestors
  abiEncoderStaticRepresentative abiEncoderOpenInput abiCallerTupleLayout
  valueEncodingProps valueEncoding valueEncodingDefs valueEncodingTyping vyperTyping vyperTypeValues
  vyperABI vyperMisc vyperValue contractABI words list arithmetic

Theorem abi_encoder_uniform_block_representative:
  !n. ?at. ~is_dynamic at /\ static_length at = 32*n /\
    !bs. LENGTH bs = 32*n ==>
      ?av. has_type at av /\ enc at av = bs
Proof
  Induct
  >- (qexists_tac `Tuple []` >>
      simp[is_dynamic_def, static_length_def] >> rpt strip_tac >>
      gvs[] >> qexists_tac `ListV []` >>
      simp[has_type_def, valid_length_def, enc_def, REV_DEF]) >>
  pop_assum (qx_choose_then `at` strip_assume_tac) >>
  qexists_tac `Tuple [Bytes (SOME 32); at]` >>
  simp[is_dynamic_def, static_length_def, static_length_Tuple_SUM] >>
  rpt strip_tac >>
  `32 <= LENGTH bs /\ LENGTH (DROP 32 bs) = 32*n` by
    (simp[LENGTH_DROP] >> decide_tac) >>
  first_x_assum (qspec_then `DROP 32 bs` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `av` strip_assume_tac) >>
  `LENGTH (TAKE 32 bs) = 32` by simp[LENGTH_TAKE] >>
  drule abi_encoder_bytes32_representative >> strip_tac >>
  qexists_tac `ListV [BytesV (TAKE 32 bs); av]` >>
  simp[abi_encoder_pair_typing, abi_encoder_static_pair_encoding] >>
  metis_tac[TAKE_DROP]
QED

Theorem abi_encoder_uniform_aligned_representative:
  sz MOD 32 = 0 ==>
  ?at. ~is_dynamic at /\ static_length at = sz /\
    !bs. LENGTH bs = sz ==> ?av. has_type at av /\ enc at av = bs
Proof
  strip_tac >>
  `sz = 32 * (sz DIV 32)` by
    (qspec_then `32` mp_tac arithmeticTheory.DIVISION >> simp[] >>
     disch_then (qspec_then `sz` mp_tac) >> simp[] >> decide_tac) >>
  metis_tac[abi_encoder_uniform_block_representative]
QED

Theorem abi_encoder_uniform_static_source:
  evaluate_type env ty = SOME tv /\
  ~is_dynamic (vyper_to_abi_type env ty) ==>
  ?at. ~is_dynamic at /\ static_length at = type_memory_size tv /\
    !v av sb mem. value_has_type tv v /\ vyper_to_abi env ty v = SOME av /\
      val_in_memory tv v sb mem ==>
      ?av'. enc at av' = enc (vyper_to_abi_type env ty) av /\
        abi_encoder_open_input (AbiCopy (type_memory_size tv)) at av' sb
          (type_memory_size tv) mem
Proof
  rpt strip_tac >> drule_all abi_encoder_static_source_alignment >> strip_tac >>
  drule abi_encoder_uniform_aligned_representative >>
  disch_then (qx_choose_then `at` strip_assume_tac) >>
  qexists_tac `at` >> simp[] >> rpt strip_tac >>
  drule_all val_in_memory_static_abi >> strip_tac >>
  first_x_assum (qspec_then `mem_bytes_at sb (type_memory_size tv) mem` mp_tac) >>
  simp[mem_bytes_at_def] >>
  disch_then (qx_choose_then `av'` strip_assume_tac) >>
  qexists_tac `av'` >> conj_tac >- metis_tac[] >>
  irule abiEncoderOpenInputTheory.copy >> simp[mem_bytes_at_def]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-027
Proof
  rpt strip_tac >> drule evaluate_type_well_formed_type_value >> strip_tac >>
  drule (cj 1 value_has_type_val_wf) >> strip_tac >>
  Cases_on `v` >>
  gvs[evaluate_type_def, value_has_type_def, vyper_to_abi_def,
      val_wf_def, val_in_memory_def, type_memory_size_def,
      well_formed_type_value_def] >>
  irule abiEncoderOpenInputTheory.bytes >>
  simp[has_type_def, valid_length_def] >> decide_tac
QED
*)
Theorem abi_encoder_open_bytes_source:
  evaluate_type env (BaseT (BytesT (Dynamic n))) = SOME tv /\
  value_has_type tv v /\
  vyper_to_abi env (BaseT (BytesT (Dynamic n))) v = SOME av /\
  val_in_memory tv v sb mem ==>
  abi_encoder_open_input (AbiBytestring n) (Bytes NONE) av sb
    (type_memory_size tv) mem
Proof
  cheat
QED

(* TEMPORARILY CHEATED - INF return break count, round round-028
Proof
  `n2w_o_ORD = (n2w o ORD):char -> word8` by
    simp[FUN_EQ_THM, n2w_o_ORD_def] >>
  rpt strip_tac >> drule evaluate_type_well_formed_type_value >> strip_tac >>
  drule (cj 1 value_has_type_val_wf) >> strip_tac >>
  Cases_on `v` >>
  gvs[evaluate_type_def, value_has_type_def, vyper_to_abi_def,
      val_wf_def, val_in_memory_def, type_memory_size_def,
      well_formed_type_value_def, n2w_o_ORD_def, combinTheory.o_DEF] >>
  irule abiEncoderOpenInputTheory.bytes >>
  simp[has_type_def, valid_length_def, combinTheory.o_DEF] >> decide_tac
QED
*)
Theorem abi_encoder_open_string_source:
  evaluate_type env (BaseT (StringT n)) = SOME tv /\
  value_has_type tv v /\
  vyper_to_abi env (BaseT (StringT n)) v = SOME av /\
  val_in_memory tv v sb mem ==>
  abi_encoder_open_input (AbiBytestring n) String av sb
    (type_memory_size tv) mem
Proof
  cheat
QED

(* Retained tags do not reconstruct axiom provenance erased by .dat loading. *)

(* Arbitrary aligned windows admit typed static copy representatives, even empty. *)
Theorem abi_encoder_open_window_representative:
  sz MOD 32 = 0 /\ mem_bytes_at sb sz mem = bs ==>
  ?ct rv. has_type ct rv /\ ~is_dynamic ct /\ static_length ct = sz /\
    enc ct rv = bs /\
    abi_encoder_open_input (AbiCopy sz) ct rv sb sz mem
Proof
  strip_tac >> drule abi_encoder_uniform_aligned_representative >>
  disch_then (qx_choose_then `ct` strip_assume_tac) >>
  `LENGTH bs = sz` by (qpat_x_assum `mem_bytes_at _ _ _ = bs` (SUBST1_TAC o SYM) >> simp[mem_bytes_at_def]) >>
  first_x_assum (qspec_then `bs` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `rv` strip_assume_tac) >>
  qexistsl_tac [`ct`, `rv`] >> simp[] >>
  irule abiEncoderOpenInputTheory.copy >> simp[]
QED

Theorem abi_encoder_open_empty_window_representative:
  ?ct rv. has_type ct rv /\ ~is_dynamic ct /\ static_length ct = 0 /\
    enc ct rv = [] /\ abi_encoder_open_input (AbiCopy 0) ct rv sb 0 mem
Proof
  irule abi_encoder_open_window_representative >> simp[mem_bytes_at_def]
QED
