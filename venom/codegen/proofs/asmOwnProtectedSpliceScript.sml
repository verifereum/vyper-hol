(* Full-state transport at a protected symbolic splice. *)
Theory asmOwnProtectedSplice
Ancestors
  asmOwnProtectedWindow asmOwnProtectedSpliceBoundary asmOwnDecodeReadSplice
  asmOwnDecodeReadValue asmOwnSpliceStep asmOptOwnPruneUnreachable
  asmSpliceOwn asmSplice asmSymPc asmSymSem asmSem asmWf list arithmetic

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

Theorem asm_own_protected_splice_head:
  !pre pat repl post env own u v.
    asm_own_protected_window pre pat repl post /\
    asm_own_protected_splice_rel pre pat repl post u v /\
    u.sym_base.as_pc = LENGTH pre ==>
    ?d. 0 < d /\
      (!n a. n < d /\
        sym_steps_own (pre ++ pat ++ post) env own n u = SymOK a /\
        a.sym_base.as_pc < LENGTH (pre ++ pat ++ post) ==>
        EL a.sym_base.as_pc (pre ++ pat ++ post) <> AsmOp "MLOAD" /\
        EL a.sym_base.as_pc (pre ++ pat ++ post) <> AsmOp "MCOPY" /\
        EL a.sym_base.as_pc (pre ++ pat ++ post) <> AsmOp "SHA3") /\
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

Theorem protected_splice_outside_one:
  asm_splice_ok pat repl /\
  (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pre ++ pat ++ post))) /\
  asm_own_protected_splice_rel pre pat repl post u v /\
  (u.sym_base.as_pc < LENGTH pre \/ LENGTH pre + LENGTH pat <= u.sym_base.as_pc) /\
  sym_steps_own (pre ++ pat ++ post) env own 1 u = SymOK a ==>
  ?b. sym_steps_own (pre ++ repl ++ post) env own 1 v = SymOK b /\
        asm_own_protected_splice_rel pre pat repl post a b
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `asm_own_protected_splice_rel _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE[asm_own_protected_splice_rel_def]) >>
  drule_all sym_steps_own_preserves_splice_invariant >> strip_tac >>
  `u.sym_base.as_pc < LENGTH (pre ++ pat ++ post) /\
   sym_step_own (pre ++ pat ++ post) env own
     (EL u.sym_base.as_pc (pre ++ pat ++ post)) u = SymOK a` by
    (qpat_x_assum `sym_steps_own _ _ _ 1 u = SymOK a` mp_tac >>
     PURE_REWRITE_TAC[sym_steps_own_one] >> IF_CASES_TAC >>
     fs[GSYM NOT_LESS, GREATER_EQ]) >>
  drule_all splice_inst_step_own_ok >> disch_then (CONJUNCTS_THEN2 assume_tac kall_tac) >>
  qexists_tac `sym_with_pc
    (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl) a.sym_base.as_pc) a` >>
  conj_tac
  >- (qpat_assum `v = sym_with_pc _ u` (fn th => PURE_REWRITE_TAC[th]) >>
      irule splice_steps_own_one_outside >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[asm_own_protected_splice_rel_def] >>
  metis_tac[LESS_OR_EQ]
QED

Theorem protected_splice_outside_success[local]:
  asm_splice_ok pat repl /\
  (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pre ++ pat ++ post))) /\
  asm_own_protected_splice_rel pre pat repl post u v /\
  (u.sym_base.as_pc < LENGTH pre \/ LENGTH pre + LENGTH pat <= u.sym_base.as_pc) /\
  sym_steps_own (pre ++ pat ++ post) env own 1 u = SymOK a ==>
  ?e b. sym_steps_own (pre ++ repl ++ post) env own e v = SymOK b /\
        asm_own_protected_splice_rel pre pat repl post a b
Proof
  disch_then (mp_tac o MATCH_MP protected_splice_outside_one) >> strip_tac >>
  qexistsl_tac [`1`,`b`] >> simp[]
QED

Theorem asm_own_protected_splice_chunks:
  !pre pat repl post env own u v.
    asm_own_protected_window pre pat repl post /\
    asm_own_protected_splice_rel pre pat repl post u v ==>
    ?d. 0 < d /\
      (!n a. n < d /\ sym_steps_own (pre ++ pat ++ post) env own n u = SymOK a /\
        a.sym_base.as_pc < LENGTH (pre ++ pat ++ post) /\
        (EL a.sym_base.as_pc (pre ++ pat ++ post) =
         AsmOp "MLOAD" \/
         EL a.sym_base.as_pc (pre ++ pat ++ post) =
         AsmOp "MCOPY" \/
         EL a.sym_base.as_pc (pre ++ pat ++ post) = AsmOp "SHA3") ==>
        ?m b. sym_steps_own (pre ++ repl ++ post) env own m v = SymOK b /\
          b.sym_base.as_pc < LENGTH (pre ++ repl ++ post) /\
          EL b.sym_base.as_pc (pre ++ repl ++ post) = EL a.sym_base.as_pc (pre ++ pat ++ post) /\
          asm_own_protected_splice_rel pre pat repl post a b) /\
      (!a. sym_steps_own (pre ++ pat ++ post) env own d u = SymOK a ==>
        ?e b. sym_steps_own (pre ++ repl ++ post) env own e v = SymOK b /\
          asm_own_protected_splice_rel pre pat repl post a b) /\
      (sym_terminal (sym_steps_own (pre ++ pat ++ post) env own d u) ==>
        ?e. sym_result_rel (sym_steps_own (pre ++ pat ++ post) env own d u)
          (sym_steps_own (pre ++ repl ++ post) env own e v))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `u.sym_base.as_pc = LENGTH pre`
  >- (drule_all asm_own_protected_splice_head >>
      disch_then (qspecl_then [`env`, `own`]
        (qx_choose_then `d` (map_every assume_tac o CONJUNCTS))) >>
      qexists_tac `d` >> asm_rewrite_tac[] >> metis_tac[]) >>
  qpat_assum `asm_own_protected_splice_rel _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE[asm_own_protected_splice_rel_def]) >>
  qpat_x_assum `asm_own_protected_window _ _ _ _`
    (map_every assume_tac o List.take o (fn ths => (ths,3)) o CONJUNCTS o
      SIMP_RULE bool_ss [asm_own_protected_window_def, LET_THM]) >>
  qpat_x_assum `u.sym_base.as_pc = LENGTH pre \/ _` mp_tac >>
  asm_rewrite_tac[] >> disch_then assume_tac >>
  `pat <> []` by fs[asm_splice_ok_def] >>
  `!pc s. (sym_with_pc pc s).sym_base.as_pc = pc` by simp[sym_with_pc_def] >>
  qexists_tac `1` >> conj_tac >- decide_tac >> conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `n = 0` by decide_tac >> `a = u` by fs[sym_steps_own_def] >>
      qpat_x_assum `a = u` SUBST_ALL_TAC >>
      qexistsl_tac [`0`, `v`] >> pure_rewrite_tac[sym_steps_own_def] >>
      `v.sym_base.as_pc < LENGTH (pre ++ repl ++ post) /\
       EL v.sym_base.as_pc (pre ++ repl ++ post) =
         EL u.sym_base.as_pc (pre ++ pat ++ post)` by
        (asm_rewrite_tac[] >> irule splice_fetch >> asm_rewrite_tac[]) >>
      asm_rewrite_tac[]) >>
  conj_tac
  >- (gen_tac >> disch_tac >> irule protected_splice_outside_success >>
      asm_rewrite_tac[] >> qexists_tac `u` >>
      asm_rewrite_tac[asm_own_protected_splice_rel_def]) >>
  Cases_on `u.sym_base.as_pc < LENGTH (pre ++ pat ++ post)`
  >- (drule_all splice_fetch >> disch_then (qspec_then `repl` strip_assume_tac) >>
      qpat_assum `v = sym_with_pc _ u` (fn th => PURE_REWRITE_TAC[th]) >>
      PURE_REWRITE_TAC[sym_steps_own_one] >>
      asm_rewrite_tac[GSYM NOT_LESS, GREATER_EQ] >> strip_tac >>
      qexists_tac `1` >>
      asm_rewrite_tac[sym_steps_own_one, GSYM NOT_LESS, GREATER_EQ] >>
      irule splice_inst_step_own_terminal >> asm_rewrite_tac[]) >>
  PURE_REWRITE_TAC[sym_steps_own_one, GREATER_EQ, GSYM NOT_LESS] >>
  asm_rewrite_tac[sym_terminal_def]
QED

Theorem protected_splice_read_outside:
  !pre pat repl post u v.
    asm_splice_ok pat repl /\ u.sym_base.as_pc <> LENGTH pre /\
    asm_own_protected_splice_rel pre pat repl post u v /\
    u.sym_base.as_pc < LENGTH (pre ++ pat ++ post) /\
    (EL u.sym_base.as_pc (pre ++ pat ++ post) = AsmOp "MLOAD" \/
     EL u.sym_base.as_pc (pre ++ pat ++ post) = AsmOp "SHA3") ==>
    !off read_size w. asm_own_protected_splice_rel pre pat repl post
      (own_decode_read_result off read_size w u) (own_decode_read_result off read_size w v)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `asm_own_protected_splice_rel _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE[asm_own_protected_splice_rel_def]) >>
  qpat_x_assum `u.sym_base.as_pc = LENGTH pre \/ _` mp_tac >>
  asm_rewrite_tac[] >> disch_then assume_tac >>
  `pat <> []` by fs[asm_splice_ok_def] >>
  drule_all (SIMP_RULE bool_ss [LET_THM] own_decode_read_result_splice) >>
  disch_then (qspec_then `repl` (map_every assume_tac o CONJUNCTS)) >>
  rpt gen_tac >>
  `(own_decode_read_result off read_size w u).sym_base.as_pc = SUC u.sym_base.as_pc` by
    (Cases_on `read_size` >> simp[own_decode_read_result_def, own_decode_read_value_def,
                            asm_next_def, ADD1]) >>
  asm_rewrite_tac[asm_own_protected_splice_rel_def] >>
  Cases_on `read_size` >>
  simp[own_decode_read_result_def, own_decode_read_value_def, asm_next_def,
       sym_state_labels_in_def] >>
  rpt strip_tac >> fs[sym_state_labels_in_def] >>
  metis_tac[MEM_TL, rich_listTheory.MEM_DROP_IMP]
QED

Theorem asm_own_protected_splice_read:
  !pre pat repl post u v.
    asm_own_protected_window pre pat repl post /\
    asm_own_protected_splice_rel pre pat repl post u v /\
    u.sym_base.as_pc < LENGTH (pre ++ pat ++ post) /\
    (EL u.sym_base.as_pc (pre ++ pat ++ post) = AsmOp "MLOAD" \/
     EL u.sym_base.as_pc (pre ++ pat ++ post) = AsmOp "SHA3") ==>
    !off read_size w. asm_own_protected_splice_rel pre pat repl post
      (own_decode_read_result off read_size w u) (own_decode_read_result off read_size w v)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `u.sym_base.as_pc <> LENGTH pre` by
    (strip_tac >> drule_all asm_own_protected_splice_head >>
     disch_then (qspecl_then [`env`, `own`]
       (qx_choose_then `d` (map_every assume_tac o CONJUNCTS))) >>
     qpat_x_assum `!n a. n < d /\ _ ==> _` (qspecl_then [`0`, `u`] mp_tac) >>
     asm_rewrite_tac[sym_steps_own_def] >> metis_tac[]) >>
  irule protected_splice_read_outside >> fs[asm_own_protected_window_def]
QED
