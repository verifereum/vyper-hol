(* MLOAD singleton setup preserves the recursive decoder contract. *)
Theory abiDecoderMemorySingletonFragment
Ancestors rich_list[qualified,ignore_grammar]
  abiDecoderSingletonTyped abiDecoderSingletonSetup abiDecoderMemorySingletonSetup
  abiDecoderPointed abiDecoderTypedCompose abiDecoderTypedContract abiDecoderCoherence
  abiDecoderDynamic abiDecoderAppend abiDecoderContract abiDecoderEmpty
  abiDecoderReservation abiValidSingletonSetup
  emitHelperProps
  fragExec exprLoweringProps compileEnv emitHelper valueEncoding
  venomExecSemantics venomState instIdxIndep combin list

Definition abi_decoder_memory_pure_prefix_def:
  abi_decoder_memory_pure_prefix initial mid <=>
    (!op w. eval_operand op initial = SOME w ==> eval_operand op mid = SOME w) /\
    mid.vs_memory = initial.vs_memory /\
    mid.vs_call_ctx = initial.vs_call_ctx /\
    mid.vs_data_section = initial.vs_data_section
End

Theorem abi_decoder_memory_singleton_setup_fragment:
  abi_decode_memory_singleton_setup dst src base_op hi st = ((child_src,child_dst),middle) /\
  abi_decoder_recursive_pre ce env sf (TupleT [ty]) (TupleTV [tv]) di
    (ListV [av]) (ArrayV (TupleV [v])) st last src dst MLOAD base_op hi B sb d b cap initial /\
  is_dynamic (vyper_to_abi_type env ty) ==>
  frag_exec ctx st middle (\s. s = initial)
    (\mid. abi_decoder_recursive_pre ce env sf ty tv
       (type_to_abi_dec_info sf ce ty) av v middle last child_src child_dst
       MLOAD base_op hi B (sb + 32) d b cap mid /\
     abi_decoder_memory_pure_prefix initial mid) (K F)
Proof
  strip_tac >>
  qhdtm_assum `abi_decoder_recursive_pre`
    (strip_assume_tac o PURE_REWRITE_RULE [abi_decoder_recursive_pre_def]) >>
  `abi_decoder_coherent ce env sf ty tv` by
    fs[abi_decoder_coherent_tuple_iff] >>
  drule_all abi_decoder_singleton_setup_pre >> strip_tac >>
  `abi_valid_singleton_setup_pre st src dst MLOAD base_op hi B sb d 32 initial` by
    (qpat_assum `abi_decode_singleton_setup_pre _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp_tac bool_ss [abi_valid_singleton_setup_pre_def, abi_decode_singleton_setup_pre_def] >>
     metis_tac[]) >>
  drule_all abi_decode_memory_singleton_setup_sequence >>
  disch_then (qx_choose_then `t` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule abi_decode_memory_singleton_setup_shape >> strip_tac >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\ ~is_alloca_op i.inst_opcode)
    (emitted_insts st middle)` by fs[EVERY_CONJ] >>
  drule_all abi_decode_sequence_allocation_frame >> strip_tac >>
  drule_all abi_decoder_pre_pure_transport >> strip_tac >>
  drule_all abi_decoder_singleton_pre_child >> strip_tac >>
  drule_all abi_decoder_pre_destination_value >> strip_tac >>
  irule frag_exec_run_inst_seq >>
  fs[EVERY_CONJ, abi_decoder_recursive_pre_inst_idx,
    abi_decoder_recursive_pre_def, abi_decoder_memory_pure_prefix_def, eval_op_inst_idx]
QED
