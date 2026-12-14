Theory asmOwnProtectedPeephole
Ancestors
  asmFinalizerPrefixPeephole asmOwnProtectedWindow asmSplice asmWf asmOptimizer
  asmOwnProtectedPeepDupSwap2Swap1 asmOwnProtectedPeepDupSwapPop
  asmOwnProtectedPeepSwapPopPop asmOwnProtectedPeepSwapPair
  asmOwnProtectedPeepSwapComm asmOwnProtectedPeepDupSwap list

Theorem stack_peephole_opts_own_protected_if_splice:
  !Rel.
    (!p. Rel p p) /\
    (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\
    (!pre pat repl post. asm_own_protected_window pre pat repl post ==>
      Rel (pre ++ pat ++ post) (pre ++ repl ++ post)) ==>
    !p q c. asm_static_wf p /\ stack_peephole_opts p = SOME (q,c) ==> Rel p q
Proof
  gen_tac >> strip_tac >>
  `!pre pat repl post.
    (!l. ~MEM (AsmLabel l) pat) /\ asm_own_protected_window pre pat repl post ==>
    asm_static_wf (pre ++ repl ++ post) /\ Rel (pre ++ pat ++ post) (pre ++ repl ++ post)`
    by (rpt gen_tac >> strip_tac >> reverse conj_tac
        >- (first_x_assum irule >> simp[]) >>
        gvs[asm_own_protected_window_def] >> metis_tac[asm_splice_static_wf_src]) >>
  qspec_then `\p q. asm_static_wf p ==> asm_static_wf q /\ Rel p q`
    mp_tac peephole_walk_relation >>
  (impl_tac >- (BETA_TAC >>
    conj_tac >- simp[] >>
    conj_tac >- metis_tac[] >>
    conj_tac >- suspend "dup_swap2_swap1" >>
    conj_tac >- suspend "dup_swap_pop" >>
    conj_tac >- suspend "swap_pop_pop" >>
    conj_tac >- suspend "swap_pair" >>
    conj_tac >- suspend "swap_comm" >>
    suspend "dup_swap")) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`p`, `[]`, `q`, `c`] mp_tac) >> simp[]
QED

Resume stack_peephole_opts_own_protected_if_splice[dup_swap2_swap1]:
  rpt gen_tac >> strip_tac >>
  qpat_assum `!pre pat repl post. _ ==> asm_static_wf _ /\ Rel _ _`
    (qspecl_then [`pre`, `[AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"]`,
                 `[AsmOp "SWAP1"; AsmOp "DUP2"]`, `rest`] mp_tac) >>
  impl_tac
  >- (simp[] >> irule asm_own_protected_window_dup1_swap2_swap1 >>
      pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Resume stack_peephole_opts_own_protected_if_splice[dup_swap_pop]:
  rpt gen_tac >> strip_tac >>
  qpat_assum `!pre pat repl post. _ ==> asm_static_wf _ /\ Rel _ _`
    (qspecl_then [`pre`, `[AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"]`,
                 `[]`, `rest`] mp_tac) >>
  impl_tac
  >- (simp[] >> irule asm_own_protected_window_dup1_swap1_pop >>
      pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Resume stack_peephole_opts_own_protected_if_splice[swap_pop_pop]:
  rpt gen_tac >> strip_tac >>
  qpat_assum `!pre pat repl post. _ ==> asm_static_wf _ /\ Rel _ _`
    (qspecl_then [`pre`, `[AsmOp "SWAP1"; AsmOp "POP"; AsmOp "POP"]`,
                 `[AsmOp "POP"; AsmOp "POP"]`, `rest`] mp_tac) >>
  impl_tac
  >- (simp[] >> irule asm_own_protected_window_swap1_pop_pop >>
      pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Resume stack_peephole_opts_own_protected_if_splice[swap_pair]:
  rpt gen_tac >> ntac 2 strip_tac >>
  qpat_assum `!pre pat repl post. _ ==> asm_static_wf _ /\ Rel _ _`
    (qspecl_then [`pre`, `[AsmOp name; AsmOp name]`, `[]`, `rest`] mp_tac) >>
  impl_tac
  >- (simp[] >> irule asm_own_protected_window_swap_pair >>
      pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Resume stack_peephole_opts_own_protected_if_splice[swap_comm]:
  rpt gen_tac >> ntac 2 strip_tac >>
  `!l. y <> AsmLabel l` by (Cases_on `y` >> fs[asm_commutative_op_def]) >>
  qpat_assum `!pre pat repl post. _ ==> asm_static_wf _ /\ Rel _ _`
    (qspecl_then [`pre`, `[AsmOp "SWAP1"; y]`, `[y]`, `rest`] mp_tac) >>
  impl_tac
  >- (simp[] >> irule asm_own_protected_window_swap1_commutative >>
      pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Resume stack_peephole_opts_own_protected_if_splice[dup_swap]:
  rpt gen_tac >> strip_tac >>
  qpat_assum `!pre pat repl post. _ ==> asm_static_wf _ /\ Rel _ _`
    (qspecl_then [`pre`, `[AsmOp "DUP1"; AsmOp "SWAP1"]`, `[AsmOp "DUP1"]`, `rest`] mp_tac) >>
  impl_tac
  >- (simp[] >> irule asm_own_protected_window_dup1_swap1 >>
      pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Finalise stack_peephole_opts_own_protected_if_splice
