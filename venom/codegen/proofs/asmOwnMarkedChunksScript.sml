(* A common source cut suffices to transport a marked or terminal prefix. *)
Theory asmOwnMarkedChunks
Ancestors
  asmSpliceOwn asmSymSem asmSem arithmetic list

Theorem own_steps_cut[local]:
  d <= n ==>
  sym_steps_own p env own n u =
    case sym_steps_own p env own d u of
      SymOK a => sym_steps_own p env own (n - d) a
    | r => r
Proof
  strip_tac >> `n = d + (n - d)` by decide_tac >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  pure_once_rewrite_tac[sym_steps_own_add] >> simp[]
QED

Theorem asm_own_marked_prefix_if_chunks:
  !p q env own R Mark.
    (!u v. R u v ==>
       ?d. 0 < d /\
           (!n a. n < d /\ sym_steps_own p env own n u = SymOK a /\
                  a.sym_base.as_pc < LENGTH p /\
                  Mark (EL a.sym_base.as_pc p) ==>
              ?m b. sym_steps_own q env own m v = SymOK b /\
                    b.sym_base.as_pc < LENGTH q /\
                    EL b.sym_base.as_pc q = EL a.sym_base.as_pc p /\ R a b) /\
           (!a. sym_steps_own p env own d u = SymOK a ==>
              ?m b. sym_steps_own q env own m v = SymOK b /\ R a b) /\
           (sym_terminal (sym_steps_own p env own d u) ==>
              ?m. sym_result_rel (sym_steps_own p env own d u)
                                  (sym_steps_own q env own m v))) ==>
    !n u v. R u v ==>
      (!a. sym_steps_own p env own n u = SymOK a /\
           a.sym_base.as_pc < LENGTH p /\ Mark (EL a.sym_base.as_pc p) ==>
         ?m b. sym_steps_own q env own m v = SymOK b /\
               b.sym_base.as_pc < LENGTH q /\
               EL b.sym_base.as_pc q = EL a.sym_base.as_pc p /\ R a b) /\
      (sym_terminal (sym_steps_own p env own n u) ==>
         ?m. sym_result_rel (sym_steps_own p env own n u)
                             (sym_steps_own q env own m v))
Proof
  rpt gen_tac >> disch_tac >> completeInduct_on `n` >>
  pop_assum (mk_asm "ih") >> rpt gen_tac >> disch_tac >>
  qpat_assum `!u v. R u v ==> ?d. _` drule >>
  disch_then (qx_choose_then `d` strip_assume_tac) >>
  Cases_on `n < d`
  >- suspend "short" >>
  `d <= n` by decide_tac >>
  `n - d < n` by decide_tac >>
  Cases_on `?c. sym_steps_own p env own d u = SymOK c`
  >- suspend "advance" >>
  suspend "absorbed"
QED

Resume asm_own_marked_prefix_if_chunks[short]:
  conj_tac
  >- (rpt strip_tac >> qpat_assum `!i a. i < d /\ _ ==> _` drule_all >> simp[]) >>
  disch_tac >>
  `d = n + (d - n)` by decide_tac >>
  `sym_steps_own p env own d u = sym_steps_own p env own n u` by
    (pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     pure_once_rewrite_tac[sym_steps_own_add] >>
     Cases_on `sym_steps_own p env own n u` >> fs[sym_terminal_def]) >>
  metis_tac[]
QED

Resume asm_own_marked_prefix_if_chunks[advance]:
  pop_assum (qx_choose_then `c` assume_tac) >>
  qpat_assum `!a. sym_steps_own p env own d u = SymOK a ==> _` drule >>
  disch_then (qx_choosel_then [`k`, `c'`] strip_assume_tac) >>
  `sym_steps_own p env own n u = sym_steps_own p env own (n-d) c` by
    (drule own_steps_cut >>
     disch_then (fn th => pure_once_rewrite_tac[th]) >> simp[]) >>
  asm "ih" (qspec_then `n-d` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`c`, `c'`] mp_tac) >> simp[] >>
  strip_tac >> conj_tac
  >- (rpt strip_tac >> qpat_assum `!a. _ /\ _ /\ _ ==> _` drule_all >>
      disch_then (qx_choosel_then [`m`, `b`] strip_assume_tac) >>
      qexistsl_tac [`k + m`, `b`] >> simp[Once sym_steps_own_add]) >>
  disch_tac >> qpat_assum `sym_terminal _ ==> ?m. _` drule_all >>
  disch_then (qx_choose_then `m` assume_tac) >>
  qexists_tac `k + m` >> simp[Once sym_steps_own_add]
QED

Resume asm_own_marked_prefix_if_chunks[absorbed]:
  `sym_steps_own p env own n u = sym_steps_own p env own d u` by
    (drule own_steps_cut >>
     disch_then (fn th => pure_once_rewrite_tac[th]) >> simp[] >>
     Cases_on `sym_steps_own p env own d u` >> fs[]) >>
  metis_tac[]
QED

Finalise asm_own_marked_prefix_if_chunks
