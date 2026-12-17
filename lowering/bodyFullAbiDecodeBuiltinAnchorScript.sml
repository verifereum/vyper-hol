Theory bodyFullAbiDecodeBuiltinAnchor
Ancestors
  abiBuiltinDecodeSetup abiBuiltinDecodeAnchor decodeAbortDefs abiDecoderReentry
  abiDecodePtrBytesMember bodyFullAbiDecodeArrayCases fragExec venomState venomInst
  pair arithmetic

Theorem abi_builtin_decode_ready_anchors_end:
  abi_builtin_decode_setup data min_size max_size outsz st = (ops,ready) /\
  compile_abi_decode_to_buf (FST ops) (FST (SND ops)) MLOAD (Lit 0w) (SND (SND ops))
    info ready = ((),last_st) /\
  fn_has_code ready last_st func /\ FST ops = Var dst /\
  abi_decoder_operand_live ready.cs_next_var (FST (SND ops)) /\
  abi_decoder_operand_live ready.cs_next_var (SND (SND ops)) /\
  t.vs_current_bb = ready.cs_current_bb /\ t.vs_inst_idx = LENGTH ready.cs_current_insts ==>
  (((?maxn. info = DecBytestring maxn) ==>
    !bb v. SND (SND ops) = Var v /\
      lookup_block t.vs_current_bb func.fn_blocks = SOME bb ==>
      anchored_before bb.bb_instructions t.vs_inst_idx (t.vs_inst_idx+6) v) /\
   ((?ei asz msz dyn maxn. info = DecDynArray ei asz msz dyn maxn) ==>
    !bb v. SND (SND ops) = Var v /\
      lookup_block t.vs_current_bb func.fn_blocks = SOME bb ==>
      anchored_before bb.bb_instructions t.vs_inst_idx (t.vs_inst_idx+7) v))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule abi_builtin_decode_setup_trace >> strip_tac >>
  drule abi_builtin_decode_header_outputs >> strip_tac >>
  qabbrev_tac `src = STRING #"%" (toString (st.cs_next_var+1))` >>
  qabbrev_tac `hi = STRING #"%" (toString (st.cs_next_var+2))` >>
  `SND inputs = (Var src,Var hi)` by metis_tac[pairTheory.PAIR] >>
  `ops = (Var dst,Var src,Var hi)` by gvs[] >>
  qpat_x_assum `ops = _` SUBST_ALL_TAC >>
  gvs[] >>
  qpat_x_assum `Var dst = buf.buf_operand` (SUBST_ALL_TAC o SYM) >>
  conj_tac >> rpt strip_tac >> gvs[]
  >| [drule_all abi_decode_bytes_absolute_anchor_code >> strip_tac,
      drule_all abi_decode_dynarray_compile_anchor_code >> strip_tac] >> irule abi_builtin_decode_setup_anchors_end >>
  goal_assum (drule_at Any) >>
  simp[] >> goal_assum (drule_at Any) >>
  qpat_assum `bb.bb_instructions = _` (fn code =>
    qpat_assum `MEM (Var src) _` (ACCEPT_TAC o REWRITE_RULE [code]))
QED
