Theory asmOwnProtectedSpliceSite
Ancestors
  asmOwnProtectedWindow asmOptOwnPruneUnreachable asmSpliceOwn asmSplice
  asmSymPc asmSymSem asmSem asmWf list arithmetic

Definition asm_own_protected_splice_rel_def:
  asm_own_protected_splice_rel pre pat repl post u v <=>
    u.sym_base.as_stack = [] /\
    sym_state_labels_in (asm_label_refs (pre ++ pat ++ post)) u /\
    (u.sym_base.as_pc = LENGTH pre \/
     u.sym_base.as_pc < LENGTH pre \/
     LENGTH pre + LENGTH pat <= u.sym_base.as_pc) /\
    v = sym_with_pc
      (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl)
        u.sym_base.as_pc) u
End

Theorem asm_own_protected_splice_head_marked:
  !pre pat repl post env own u v.
    asm_own_protected_window pre pat repl post /\
    asm_own_protected_splice_rel pre pat repl post u v /\
    u.sym_base.as_pc = LENGTH pre ==>
    ?d. 0 < d /\
      (!n a. n < d /\
        sym_steps_own (pre ++ pat ++ post) env own n u = SymOK a /\
        a.sym_base.as_pc < LENGTH (pre ++ pat ++ post) ==>
        ~asm_own_protected_mark (EL a.sym_base.as_pc (pre ++ pat ++ post))) /\
      (!a. sym_steps_own (pre ++ pat ++ post) env own d u = SymOK a ==>
        ?e b. sym_steps_own (pre ++ repl ++ post) env own e v = SymOK b /\
          asm_own_protected_splice_rel pre pat repl post a b) /\
      (sym_terminal (sym_steps_own (pre ++ pat ++ post) env own d u) ==>
        ?e. sym_result_rel
          (sym_steps_own (pre ++ pat ++ post) env own d u)
          (sym_steps_own (pre ++ repl ++ post) env own e v))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `asm_own_protected_splice_rel _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [asm_own_protected_splice_rel_def]) >>
  qpat_x_assum `asm_own_protected_window _ _ _ _`
    (map_every assume_tac o CONJUNCTS o SIMP_RULE bool_ss [asm_own_protected_window_def, LET_THM]) >>
  qpat_x_assum `!env own u. _ ==> ?d. _`
    (qspecl_then [`env`,`own`,`u`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `d` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `d` >> asm_rewrite_tac[] >>
  gen_tac >> disch_tac >>
  drule_all sym_steps_own_preserves_splice_invariant >> strip_tac >>
  qpat_x_assum `!a. sym_steps_own _ _ _ d u = SymOK a ==> _` drule >>
  disch_then (fn th => assume_tac (CONJUNCT1 th) >>
                       qx_choose_then `e` assume_tac (CONJUNCT2 th)) >>
  qexistsl_tac [`e`, `sym_with_pc
    (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl) a.sym_base.as_pc) a`] >>
  simp[asm_own_protected_splice_rel_def] >>
  decide_tac
QED
