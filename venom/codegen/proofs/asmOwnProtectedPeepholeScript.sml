Theory asmOwnProtectedPeephole
Ancestors
  asmOptWithinPeephole asmOwnProtectedWindow asmSpliceWithinOwn asmSplice asmWf list

Theorem stack_peephole_opts_own_protected_if_splice:
  !Rel.
    (!p. Rel p p) /\
    (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\
    (!pre pat repl post. asm_own_protected_window pre pat repl post ==>
      Rel (pre ++ pat ++ post) (pre ++ repl ++ post)) ==>
    !p q c. asm_static_wf p /\ stack_peephole_opts p = SOME (q,c) ==> Rel p q
Proof
  gen_tac >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST
    [`Rel` |-> `\p q. asm_static_wf p ==> asm_static_wf q /\ Rel p q`]
    stack_peephole_opts_plain_for)) >>
  (impl_tac >-
    (conj_tac >- simp[] >>
     conj_tac >- metis_tac[] >>
     rpt gen_tac >> strip_tac >> strip_tac >>
     conj_tac >- (drule_all asm_splice_static_wf_src >> simp[]) >>
     qpat_assum `!pre pat repl post. _ ==> Rel _ _` irule >>
     match_mp_tac (BETA_RULE asm_own_protected_plain_window) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (qpat_assum `asm_static_wf _ ==> _` drule >> disch_then ACCEPT_TAC)))) >>
  disch_then (fn th => rpt gen_tac >> strip_tac >> mp_tac (Q.SPECL [`p`, `q`, `c`] th)) >>
  simp[]
QED
