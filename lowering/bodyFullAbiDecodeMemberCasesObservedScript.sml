Theory bodyFullAbiDecodeMemberCasesObserved
Ancestors
  robustCopyTransportPtr exprSimProps exprSimMemoryTransport
  abiCanonicalHeadSize bodyPtrDefs pred_set
  bodyFullAbiDecodeCutComplexBind
  bodyFullAbiDecodeComplexPrefixObserved bodyFullAbiDecodeInputOrigin
  bodyFullAbiDecodeMemberLayout bodyFullAbiDecodeMemberPrefix valueEncodingTyping
  fragGasOriginPtrLoop fragGasPath fragExec externalEntryShape abiDecodePtrPrims
  abiDecoderMemberInfos abiDecoderCoherence abiEncoder
  compileEnv words list rich_list finite_map bodyFullAbiDecodeCutMemberBind

Libs
  bodyFullAbiDecodeLoopObservedSyntaxLib

Theorem abi_decode_complex_observed_conditional:
  (^bounded_complex_plus_typed) dst src opc base_op hi infos 0 0 ==>
  (^guarded_plus_typed) dst src opc base_op hi (DecComplex dyn infos)
Proof
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> disch_tac >>
  MATCH_MP_TAC (PURE_REWRITE_RULE [AND_CLAUSES, IMP_CLAUSES, FORALL_SIMP]
    (BETA_RULE (Q.INST
    [`Good` |-> `\(b:compile_state) (v:venom_state). T`,
     `Bad` |-> `\(v:venom_state). T`,
     `Span` |-> `\(a:compile_state) (b:compile_state). T`]
     abi_decode_complex_marked_bind))) >>
  conj_tac
  >- (rpt gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE abi_decode_complex_prefix_observed)) >>
  first_assum ACCEPT_TAC
QED

Theorem abi_decode_member_observed_conditional:
  ((elems = []) \/
   (?ei asz msz rest. elems = (ei,asz,msz)::rest /\
     (!elem_dst elem_src.
       (^guarded_plus_typed) elem_dst elem_src opc base_op hi ei) /\
     (^bounded_complex_plus_typed) dst src opc base_op hi rest
       (ao+asz) (vo+msz))) ==>
  (^bounded_complex_plus_typed) dst src opc base_op hi elems ao vo
Proof
  let
    val norm = REDEPTH_CONV BETA_CONV THENC REWRITE_CONV [CONJ_ASSOC, AND_CLAUSES]
    val th = CONV_RULE norm (Q.INST
      [`Good` |-> `\a s. T`, `Bad` |-> `\s. T`, `Span` |-> `\a b. T`]
      abi_decode_member_marked_bind)
  in
    CONV_TAC norm >> disch_tac >> MATCH_MP_TAC th >>
    (reverse conj_tac >- first_assum ACCEPT_TAC) >>
    rpt gen_tac >>
    MATCH_ACCEPT_TAC (CONV_RULE norm abi_decode_member_prefix_joint_observed)
  end
QED
