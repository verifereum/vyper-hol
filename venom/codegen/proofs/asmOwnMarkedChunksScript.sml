(* A common source cut suffices to transport a marked or terminal prefix. *)
Theory asmOwnMarkedChunks
Ancestors
  asmSpliceOwn asmSplice asmSymSem asmSem arithmetic list

Theorem own_steps_cut:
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

Theorem own_steps_non_ok_mono:
  n <= d /\ (!a. sym_steps_own p env own n u <> SymOK a) ==>
  sym_steps_own p env own d u = sym_steps_own p env own n u
Proof
  strip_tac >>
  drule own_steps_cut >>
  disch_then (fn th => pure_once_rewrite_tac[th]) >>
  Cases_on `sym_steps_own p env own n u` >> fs[]
QED

Theorem own_steps_terminal_eq:
  n <= d /\ sym_terminal (sym_steps_own p env own n u) ==>
  0 < n /\ sym_steps_own p env own d u = sym_steps_own p env own n u
Proof
  strip_tac >> conj_tac >- (Cases_on `n` >> fs[sym_steps_own_def, sym_terminal_def]) >>
  match_mp_tac own_steps_non_ok_mono >> simp[] >>
  Cases_on `sym_steps_own p env own n u` >> fs[sym_terminal_def]
QED

Triviality steps_ok_prefix:
  (!(j:num) m s. Run (j + m) s =
    case Run j s of SymOK t => Run m t | r => r) /\
  j <= n /\ Run n s = SymOK a ==> ?t. Run j s = SymOK t
Proof
  strip_tac >> `n = j + (n - j)` by decide_tac >>
  qpat_x_assum `Run n s = _` mp_tac >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  first_assum (qspecl_then [`j`, `n - j`, `s`] (PURE_ONCE_REWRITE_TAC o single)) >>
  Cases_on `Run j s` >> simp[]
QED

Theorem own_steps_ok_prefix:
  j <= n /\ sym_steps_own p env own n ss = SymOK a ==>
  ?t. sym_steps_own p env own j ss = SymOK t
Proof
  strip_tac >> irule steps_ok_prefix >>
  conj_tac >- simp[sym_steps_own_add] >> qexistsl_tac [`a`, `n`] >> simp[]
QED

Theorem sym_steps_ok_prefix:
  j <= n /\ sym_steps p env n ss = SymOK a ==> ?t. sym_steps p env j ss = SymOK t
Proof
  strip_tac >> irule steps_ok_prefix >>
  conj_tac >- simp[sym_steps_add] >> qexistsl_tac [`a`, `n`] >> simp[]
QED

Overload own_observation_transport = ``\Src Dst Bound Seen Agree source target n u v.
  Src n u /\ Seen (source n u) ==> ?m.
    Bound n m /\ Dst m v /\ Agree (source n u) (target m v)``

Theorem own_observation_if_chunks:
  (!d n u. d <= n /\ Src n u ==> Src d u) /\
  (!d n u a. d <= n /\ Src n u /\ sym_steps_own p env own d u = SymOK a ==>
     Src (n - d) a) /\
  (!j m v b. Dst j v /\ Dst m b /\ sym_steps_own q env own j v = SymOK b ==>
     Dst (j + m) v) /\
  (!d n m. d <= n /\ Bound d m ==> Bound n m) /\
  (!d n j m. Bound d j /\ Bound n m ==> Bound (d + n) (j + m)) /\
  (!u v. R u v ==> ?d. 0 < d /\
    (!n. (n < d \/ n = d /\ (!a. sym_steps_own p env own d u <> SymOK a)) ==>
       own_observation_transport Src Dst Bound Seen Agree
         (sym_steps_own p env own) (sym_steps_own q env own) n u v) /\
    (!a. sym_steps_own p env own d u = SymOK a /\ Src d u ==>
      ?j b. Bound d j /\ Dst j v /\ sym_steps_own q env own j v = SymOK b /\ R a b)) ==>
  !n u v. R u v ==>
    own_observation_transport Src Dst Bound Seen Agree
      (sym_steps_own p env own) (sym_steps_own q env own) n u v
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  completeInduct_on `n` >> pop_assum (mk_asm "ih") >>
  rpt gen_tac >> disch_tac >>
  qpat_assum `!u v. R u v ==> _` drule >>
  disch_then (qx_choose_then `d` (map_every assume_tac o CONJUNCTS)) >>
  Cases_on `n < d`
  >- (qpat_assum `!n. _ \/ _ ==> _` (qspec_then `n` mp_tac) >>
      simp_tac bool_ss [] >> metis_tac[]) >>
  `d <= n /\ n - d < n` by decide_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `Src d u` by metis_tac[] >>
  Cases_on `?a. sym_steps_own p env own d u = SymOK a`
  >- suspend "advance" >>
  suspend "absorbed"
QED

Resume own_observation_if_chunks[advance]:
  pop_assum (qx_choose_then `a` assume_tac) >>
  `Src (n - d) a` by metis_tac[] >>
  `sym_steps_own p env own n u = sym_steps_own p env own (n - d) a` by
    (qpat_assum `d <= n` (mp_tac o MATCH_MP own_steps_cut) >> simp[]) >>
  qpat_assum `!a. sym_steps_own p env own d u = SymOK a /\ _ ==> _` drule_all >>
  disch_then (qx_choosel_then [`j`, `b`] (map_every assume_tac o CONJUNCTS)) >>
  asm "ih" (qspec_then `n - d` mp_tac) >>
  disch_then (mp_tac o C MATCH_MP (ASSUME ``(n:num) - d < n``)) >>
  disch_then (qspecl_then [`a`, `b`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  (impl_tac >- (rpt conj_tac >> metis_tac[])) >>
  disch_then (qx_choose_then `m` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `j + m` >> rpt conj_tac
  >- (`n = d + (n - d)` by decide_tac >> metis_tac[])
  >- metis_tac[] >>
  qpat_assum `sym_steps_own p env own n u = _` (PURE_ONCE_REWRITE_TAC o single) >>
  PURE_ONCE_REWRITE_TAC [sym_steps_own_add] >> simp[]
QED

Resume own_observation_if_chunks[absorbed]:
  `sym_steps_own p env own n u = sym_steps_own p env own d u` by
    (irule own_steps_non_ok_mono >> metis_tac[]) >>
  qpat_assum `!n. _ \/ _ ==> _` (qspec_then `d` mp_tac) >>
  (impl_tac >- metis_tac[]) >>
  (impl_tac >- (rpt conj_tac >> metis_tac[])) >>
  disch_then (qx_choose_then `m` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `m` >> rpt conj_tac >> metis_tac[]
QED

Finalise own_observation_if_chunks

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
  rpt gen_tac >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [
    `Src` |-> `\(n:num) (u:sym_state). T`,
    `Dst` |-> `\(n:num) (u:sym_state). T`,
    `Bound` |-> `\(n:num) (m:num). T`,
    `Seen` |-> `\r. (case r of SymOK a =>
       a.sym_base.as_pc < LENGTH p /\ Mark (EL a.sym_base.as_pc p) | _ => sym_terminal r)`,
    `Agree` |-> `\r t. (case (r,t) of
      (SymOK a, SymOK b) => b.sym_base.as_pc < LENGTH q /\
         EL b.sym_base.as_pc q = EL a.sym_base.as_pc p /\ R a b
      | (SymOK a, _) => F | _ => sym_result_rel r t)`] own_observation_if_chunks)) >>
  simp_tac bool_ss [] >>
  (impl_tac >- suspend "chunks") >>
  strip_tac >> rpt gen_tac >> strip_tac >> conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!n u v. R u v ==> _`
        (qspecl_then [`n`, `u`, `v`]
           (mp_tac o C MATCH_MP (ASSUME ``(R:sym_state -> sym_state -> bool) u v``))) >>
      (impl_tac >- simp[]) >> disch_then (qx_choose_then `m` mp_tac) >>
      Cases_on `sym_steps_own q env own m v` >> simp[] >> metis_tac[]) >>
  strip_tac >> qpat_assum `!n u v. R u v ==> _`
    (qspecl_then [`n`, `u`, `v`]
       (mp_tac o C MATCH_MP (ASSUME ``(R:sym_state -> sym_state -> bool) u v``))) >>
  Cases_on `sym_steps_own p env own n u` >>
  fs[sym_terminal_def]
QED

Resume asm_own_marked_prefix_if_chunks[chunks]:
  rpt gen_tac >> strip_tac >>
  qpat_assum `!u v. R u v ==> _` drule >>
  disch_then (qx_choose_then `d` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `d` >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
  >- (gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      Cases_on `sym_steps_own p env own n u`
      >- (strip_tac >> `n < d` by metis_tac[] >> fs[] >>
          qpat_assum `!j a. (j:num) < d /\ _ ==> _` drule_all >>
          disch_then (qx_choosel_then [`m`, `b`] strip_assume_tac) >>
          qexists_tac `m` >> simp[]) >>
      simp[] >> strip_tac >>
      `sym_steps_own p env own d u = sym_steps_own p env own n u` by
        (`n <= d` by metis_tac[LESS_IMP_LESS_OR_EQ, LESS_EQ_REFL] >>
         mp_tac (Q.INST [`n` |-> `n`, `d` |-> `d`, `u` |-> `u`] own_steps_terminal_eq) >> simp[]) >>
      fs[] >> metis_tac[]) >>
  metis_tac[]
QED

Finalise asm_own_marked_prefix_if_chunks
