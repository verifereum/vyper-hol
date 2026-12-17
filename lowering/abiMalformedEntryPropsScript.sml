Theory abiMalformedEntryProps
Ancestors
  abiMalformedRecursiveInterface
  allocaSiteResource[qualified,ignore_grammar]
  exprLoweringProps[qualified,ignore_grammar]
  bodyFullHashKeccakFixed[qualified,ignore_grammar]

Theorem abi_decode_source_alloca_bound:
  stmt_state_rel H ctx func cenv cx es s /\
  FLOOKUP s.vs_allocas id = SOME (b,sz) ==>
  b + sz < 2 ** 254
Proof
  strip_tac >>
  `alloca_inv s /\ s.vs_alloca_next < 2 ** 254` by
    fs[exprLoweringPropsTheory.stmt_state_rel_def,
       exprLoweringPropsTheory.alloca_room_def] >>
  drule_all allocaSiteResourceTheory.alloca_site_registered_below >>
  decide_tac
QED

Theorem abi_malformed_entry_allocas_below_fmp:
  abi_malformed_entry H ctx func cenv cx es st sites dstid live
    base_op hi src dst B L xs p d n s ==>
  ctx_has_dalloca ctx ==> allocas_below_fmp s
Proof
  rewrite_tac[abi_malformed_entry_def] >> strip_tac >>
  drule bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp >>
  disch_then ACCEPT_TAC
QED
