Theory asmOwnProtectedBoundTransport
Ancestors
  asmOwnProtectedWithin asmOwnDecodeReadValue asmOwnMarkedChunks asmSpliceWithin asmSpliceOwn
  asmSymWithin asmSymSemWithin asmSymOwnCode asmSymSem asmSem asmIR arithmetic list
  asmRefinesWithin asmOptOwnPruneUnreachable

Overload own_gas_prefix = ``\p env own H n s.
  sym_prefix_all (sym_steps_own p env own) (sym_gas_ok H) (\i. F) p n s``

Overload protected_read_op = ``\i. i = AsmOp "MLOAD" \/ i = AsmOp "SHA3"``

Overload own_protected_read_at = ``\p s.
  s.sym_base.as_pc < LENGTH p /\ protected_read_op (EL s.sym_base.as_pc p)``

Overload own_protected_handoff = ``\p q H R a b.
  R a b /\ b.sym_base.as_pc < LENGTH q /\
  EL b.sym_base.as_pc q = EL a.sym_base.as_pc p /\
  (sym_gas_ok H (EL a.sym_base.as_pc p) a.sym_stack ==>
   sym_gas_ok H (EL b.sym_base.as_pc q) b.sym_stack)``

Overload own_gas_chunk = ``\c p q env own H R u v d.
    0 < d /\
      (!n a. n < d /\ sym_steps_own p env own n u = SymOK a /\
         own_protected_read_at p a ==> n = 0 /\ own_protected_handoff p q H R a v) /\
      (!a. sym_steps_own p env own d u = SymOK a /\ own_gas_prefix p env own H d u ==>
         ?e b. e <= c * d /\ sym_steps_own q env own e v = SymOK b /\
                own_gas_prefix q env own H e v /\ R a b) /\
      (!n. n <= d /\ own_gas_prefix p env own H n u /\
         sym_terminal (sym_steps_own p env own n u) ==>
         ?e. e <= c * n /\ sym_terminal (sym_steps_own q env own e v) /\
              own_gas_prefix q env own H e v)``

Overload own_gas_chunks = ``\c p q env own H R.
  !u v. R u v ==> ?d. own_gas_chunk c p q env own H R u v d``

Triviality own_gas_prefix_join:
  sym_steps_own p env own j u = SymOK a /\
  own_gas_prefix p env own H j u /\ own_gas_prefix p env own H n a ==>
  own_gas_prefix p env own H (j + n) u
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `m < j` >- (first_x_assum drule_all >> simp[]) >>
  `m = j + (m - j) /\ m - j < n` by decide_tac >>
  `sym_steps_own p env own (m - j) a = SymOK t` by
    (qpat_x_assum `sym_steps_own _ _ _ m u = _` mp_tac >>
     qpat_assum `m = j + _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[sym_steps_own_add]) >>
  metis_tac[]
QED

Theorem own_gas_prefix_one:
  own_gas_prefix p env own H 1 u <=>
  u.sym_base.as_pc < LENGTH p /\ sym_gas_ok H (EL u.sym_base.as_pc p) u.sym_stack
Proof
  simp[sym_steps_own_def, DECIDE ``(m:num) < 1 <=> m = 0``]
QED

Theorem own_gas_prefix_first:
  0 < n /\ own_gas_prefix p env own H n u ==> own_gas_prefix p env own H 1 u
Proof
  simp[own_gas_prefix_one] >> strip_tac >>
  first_x_assum (qspecl_then [`0`,`u`] mp_tac) >> simp[sym_steps_own_def]
QED

Theorem own_gas_chunk_one:
  0 < c /\ R u v /\
  (u.sym_base.as_pc < LENGTH p ==> own_protected_handoff p q H R u v) /\
  (!a. sym_steps_own p env own 1 u = SymOK a ==>
     ?b. sym_steps_own q env own 1 v = SymOK b /\ R a b) /\
  (sym_terminal (sym_steps_own p env own 1 u) ==>
     sym_terminal (sym_steps_own q env own 1 v)) ==>
  own_gas_chunk c p q env own H R u v 1
Proof
  BETA_TAC >> strip_tac >> conj_tac >- decide_tac >> conj_tac
  >- (rpt strip_tac >> `n = 0` by decide_tac >> gvs[sym_steps_own_def] >> metis_tac[]) >>
  `own_gas_prefix p env own H 1 u ==> own_gas_prefix q env own H 1 v` by
    (simp[own_gas_prefix_one] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >>
      qexistsl_tac [`1`,`b`] >> rpt conj_tac >|
        [simp[], first_assum ACCEPT_TAC,
         qpat_assum `own_gas_prefix p env own H 1 u ==> _`
           (mp_tac o BETA_RULE) >>
         (impl_tac >- first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC,
         first_assum ACCEPT_TAC]) >>
  rpt strip_tac >> `n = 1` by
    (Cases_on `n` >> fs[sym_steps_own_def, sym_terminal_def]) >> pop_assum SUBST_ALL_TAC >>
  qexists_tac `1` >> rpt conj_tac >|
    [simp[], first_x_assum drule >> simp[],
     qpat_assum `own_gas_prefix p env own H 1 u ==> _`
       (mp_tac o BETA_RULE) >>
         (impl_tac >- first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC]
QED

Triviality own_gas_prefix_parts:
  d <= n /\ sym_steps_own p env own d u = SymOK a /\
  own_gas_prefix p env own H n u ==>
  own_gas_prefix p env own H d u /\ own_gas_prefix p env own H (n - d) a
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- (rpt strip_tac >> `m < n` by decide_tac >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `d + m < n` by decide_tac >>
  `sym_steps_own p env own (d+m) u = SymOK t` by simp[sym_steps_own_add] >>
  metis_tac[]
QED

Triviality sym_within_terminal_steps:
  !k u.
    sym_run_within_for (sym_step_own p env own) (sym_gas_ok H) (\i. F) p k u ==>
    ?n. n <= k /\ sym_terminal (sym_steps_own p env own n u) /\
        own_gas_prefix p env own H n u
Proof
  Induct >- simp[sym_run_within_for_def] >> gen_tac >>
  simp[Once sym_run_within_for_def] >>
  Cases_on `u.sym_base.as_pc < LENGTH p` >> simp[] >>
  Cases_on `sym_step_own p env own (EL u.sym_base.as_pc p) u` >> simp[]
  >- (strip_tac >> first_x_assum drule >>
      disch_then (qx_choose_then `n` strip_assume_tac) >>
      rename1 `sym_step_own _ _ _ _ u = SymOK a` >>
      `sym_steps_own p env own 1 u = SymOK a` by simp[sym_steps_own_one] >>
      `own_gas_prefix p env own H 1 u` by simp[own_gas_prefix_one] >>
      qexists_tac `1 + n` >> simp[Once sym_steps_own_add] >>
      mp_tac (Q.INST [`j` |-> `1`, `a` |-> `a`, `u` |-> `u`, `n` |-> `n`,
        `p` |-> `p`, `env` |-> `env`, `own` |-> `own`, `H` |-> `H`] own_gas_prefix_join) >>
      fs[] >> impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  strip_tac >> qexists_tac `1` >>
  simp[CONJUNCT1 sym_steps_own_def, sym_steps_own_one, sym_terminal_def]
QED

Triviality own_gas_steps_within:
  sym_terminal (sym_steps_own p env own n u) /\ own_gas_prefix p env own H n u ==>
  sym_run_within_for (sym_step_own p env own) (sym_gas_ok H) (\i. F) p n u
Proof
  strip_tac >>
  mp_tac (Q.INST [`stepf` |-> `sym_step_own p env own`,
        `runf` |-> `sym_steps_own p env own`, `Q` |-> `\i. F`,
        `P` |-> `sym_gas_ok H`] (INST_TYPE [alpha |-> ``:asm_inst``]
          sym_prefix_all_terminal_within)) >>
  simp[sym_steps_own_def] >> disch_then (qspecl_then [`n`,`u`] mp_tac) >> simp[] >>
  qpat_x_assum `own_gas_prefix p env own H n u` (mp_tac o BETA_RULE) >> metis_tac[]
QED

Triviality chunk_budget_add:
  (d:num) <= n /\ e <= c * d /\ m <= c * (n - d) ==> e + m <= c * n
Proof
  strip_tac >>
  `c * (d + (n - d)) = c * n` by simp[] >>
  pop_assum (assume_tac o REWRITE_RULE [LEFT_ADD_DISTRIB]) >>
  `e + m <= e + c * (n - d)` by simp[LE_ADD_LCANCEL] >>
  `e + c * (n - d) <= c * d + c * (n - d)` by simp[LE_ADD_RCANCEL] >>
  metis_tac[LESS_EQ_TRANS]
QED

Triviality own_gas_chunks_marked:
  own_gas_chunks c p q env own H R ==>
  !n u v a. R u v /\ sym_steps_own p env own n u = SymOK a /\
    own_gas_prefix p env own H n u /\ own_protected_read_at p a ==>
    ?m b. m <= c * n /\ sym_steps_own q env own m v = SymOK b /\
          own_gas_prefix q env own H m v /\ own_protected_handoff p q H R a b
Proof
  BETA_TAC >> strip_tac >> completeInduct_on `n` >> pop_assum (mk_asm "ih") >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!u v. R u v ==> _` drule >>
  disch_then (qx_choose_then `d` strip_assume_tac) >>
  Cases_on `n < d`
  >- (qpat_assum `!n a. n < d /\ _ ==> _` (qspecl_then [`n`,`a`] mp_tac) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      strip_tac >> qexistsl_tac [`0`,`v`] >>
      simp_tac (srw_ss()) [sym_steps_own_def] >> BETA_TAC >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `d <= n /\ n - d < n` by decide_tac >>
  `?mid. sym_steps_own p env own d u = SymOK mid` by
    (qpat_assum `d <= n` (mp_tac o MATCH_MP own_steps_cut) >>
     qpat_assum `sym_steps_own p env own n u = SymOK a` (PURE_ONCE_REWRITE_TAC o single) >>
     Cases_on `sym_steps_own p env own d u` >> simp_tac (srw_ss()) []) >>
  `sym_steps_own p env own (n-d) mid = SymOK a` by
    (qpat_assum `d <= n` (mp_tac o MATCH_MP own_steps_cut) >>
     qpat_assum `sym_steps_own p env own d u = SymOK mid` (ONCE_REWRITE_TAC o single) >>
     qpat_assum `sym_steps_own p env own n u = SymOK a` (ONCE_REWRITE_TAC o single) >>
     simp_tac (srw_ss()) []) >>
  drule_all (BETA_RULE own_gas_prefix_parts) >> strip_tac >>
  qpat_assum `!a. sym_steps_own _ _ _ d u = SymOK a /\ _ ==> _` drule_all >>
  disch_then (qx_choosel_then [`e`,`mid'`] strip_assume_tac) >>
  asm "ih" (qspec_then `n - d` mp_tac) >>
  disch_then (mp_tac o (fn th => MATCH_MP th (ASSUME ``(n:num) - d < n``))) >>
  disch_then (qspecl_then [`mid`,`mid'`,`a`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`m`,`b`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`e + m`,`b`] >> rpt conj_tac
  >- metis_tac[chunk_budget_add]
  >- (pure_once_rewrite_tac[sym_steps_own_add] >>
      qpat_assum `sym_steps_own q env own e v = SymOK mid'` (ONCE_REWRITE_TAC o single) >>
      simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC)
  >- (mp_tac (Q.INST [`p` |-> `q`, `u` |-> `v`, `j` |-> `e`, `n` |-> `m`,
        `a` |-> `mid'`] (BETA_RULE own_gas_prefix_join)) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp_tac (srw_ss()) []) >>
  first_assum ACCEPT_TAC
QED

Triviality own_gas_chunks_terminal:
  own_gas_chunks c p q env own H R ==>
  !n u v. R u v /\ sym_terminal (sym_steps_own p env own n u) /\
    own_gas_prefix p env own H n u ==>
    ?m. m <= c * n /\ sym_terminal (sym_steps_own q env own m v) /\
        own_gas_prefix q env own H m v
Proof
  BETA_TAC >> strip_tac >> completeInduct_on `n` >> pop_assum (mk_asm "ih") >>
  rpt gen_tac >> strip_tac >> qpat_assum `!u v. R u v ==> _` drule >>
  disch_then (qx_choose_then `d` strip_assume_tac) >>
  Cases_on `n <= d` >- (qpat_assum `!n. n <= d /\ _ ==> _` drule_all >> simp[]) >>
  `d < n /\ d <= n /\ n - d < n` by decide_tac >>
  `own_gas_prefix p env own H d u` by (BETA_TAC >> metis_tac[LESS_TRANS]) >>
  Cases_on `?mid. sym_steps_own p env own d u = SymOK mid`
  >- (pop_assum (qx_choose_then `mid` assume_tac) >>
      `sym_terminal (sym_steps_own p env own (n-d) mid)` by
        (qpat_assum `d <= n` (mp_tac o MATCH_MP own_steps_cut) >>
         qpat_assum `sym_steps_own p env own d u = SymOK mid` (ONCE_REWRITE_TAC o single) >>
         simp_tac (srw_ss()) [] >> disch_then (SUBST_ALL_TAC o SYM) >> first_assum ACCEPT_TAC) >>
      drule_all (BETA_RULE own_gas_prefix_parts) >> strip_tac >>
      qpat_assum `!a. sym_steps_own _ _ _ d u = SymOK a /\ _ ==> _` drule_all >>
      disch_then (qx_choosel_then [`e`,`mid'`] strip_assume_tac) >>
      asm "ih" (qspec_then `n - d` mp_tac) >>
      disch_then (mp_tac o (fn th => MATCH_MP th (ASSUME ``(n:num) - d < n``))) >>
      disch_then (qspecl_then [`mid`,`mid'`] mp_tac) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then (qx_choose_then `m` strip_assume_tac) >>
      qexists_tac `e + m` >> rpt conj_tac
      >- metis_tac[chunk_budget_add]
      >- (pure_once_rewrite_tac[sym_steps_own_add] >>
          qpat_assum `sym_steps_own q env own e v = SymOK mid'` (ONCE_REWRITE_TAC o single) >>
          simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
      mp_tac (Q.INST [`p` |-> `q`, `u` |-> `v`, `j` |-> `e`, `n` |-> `m`,
        `a` |-> `mid'`] (BETA_RULE own_gas_prefix_join)) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp_tac (srw_ss()) []) >>
  `sym_steps_own p env own n u = sym_steps_own p env own d u` by
    (qpat_assum `d <= n` (PURE_ONCE_REWRITE_TAC o single o MATCH_MP own_steps_cut) >>
     qpat_x_assum `~(?mid. sym_steps_own p env own d u = SymOK mid)` mp_tac >>
     Cases_on `sym_steps_own p env own d u` >> simp_tac (srw_ss()) []) >>
  `sym_terminal (sym_steps_own p env own d u)` by
    (qpat_assum `sym_steps_own p env own n u = _` (ONCE_REWRITE_TAC o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `!n. n <= d /\ _ ==> _` (qspec_then `d` mp_tac) >>
  simp_tac (srw_ss()) [] >>
  (impl_tac >- (rpt conj_tac >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o BETA_RULE))) >>
  disch_then (qx_choose_then `e` strip_assume_tac) >>
  qexists_tac `e` >> rpt conj_tac
  >- (irule LESS_EQ_TRANS >> qexists_tac `c * d` >> conj_tac >- first_assum ACCEPT_TAC >>
      simp_tac (srw_ss()) [] >> disj2_tac >> first_assum ACCEPT_TAC) >>
  first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
QED

Triviality own_gas_chunks_within:
  own_gas_chunks c p q env own H R /\ R u v /\
  sym_run_within_for (sym_step_own p env own) (sym_gas_ok H) (\i. F) p k u ==>
  sym_run_within_for (sym_step_own q env own) (sym_gas_ok H) (\i. F) q (c * k) v
Proof
  strip_tac >> drule sym_within_terminal_steps >>
  disch_then (qx_choose_then `n` strip_assume_tac) >>
  drule_all own_gas_chunks_terminal >>
  disch_then (qx_choose_then `m` strip_assume_tac) >>
  drule_all own_gas_steps_within >> strip_tac >>
  irule sym_run_within_for_mono >> qexists_tac `m` >> simp[] >>
  irule LESS_EQ_TRANS >> qexists_tac `c * n` >> simp[]
QED

Theorem sym_protected_within_if_gas_chunks:
  0 < c /\ own_gas_chunks c p q env own H R /\
  (!a b off read_size stk.
    own_protected_handoff p q H R a b /\
    a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
    own_protected_read_at p a /\
    EL a.sym_base.as_pc p = own_decode_read_opcode read_size ==>
    ?rest. b.sym_stack = MAP Val (own_decode_read_args off read_size) ++ rest /\
      !w. R (own_decode_read_result off read_size w a)
            (own_decode_read_result off read_size w b)) ==>
  !h k u v. R u v /\ sym_protected_within (sym_gas_ok H) p env own h k u ==>
    sym_protected_within (sym_gas_ok H) q env own h (c * k) v
Proof
  strip_tac >> Induct >-
    (simp[sym_protected_within_def] >> rpt strip_tac >>
     drule_all own_gas_chunks_within >> simp[]) >>
  rpt gen_tac >> simp[sym_protected_within_def] >> strip_tac
  >- (disj1_tac >> drule_all own_gas_chunks_within >> simp[]) >>
  disj2_tac >>
  rename1 `sym_steps_own p env own n u = SymOK a` >>
  rename1 `a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk` >>
  SUBGOAL_THEN ``own_protected_read_at (p:asm_inst list) (a:sym_state)`` assume_tac
  >- simp[own_decode_read_opcode_cases] >>
  qpat_assum `own_gas_chunks c p q env own H R`
    (qspecl_then [`n`,`u`,`v`,`a`] mp_tac o MATCH_MP own_gas_chunks_marked) >>
  (impl_tac >- (rpt conj_tac >|
    [first_assum ACCEPT_TAC, first_assum ACCEPT_TAC,
     simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC, first_assum ACCEPT_TAC,
     qpat_assum `own_protected_read_at p a` (ACCEPT_TAC o CONJUNCT2 o BETA_RULE)])) >>
  disch_then (qx_choosel_then [`m`,`b`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!a b off read_size stk. _ ==> _`
    (qspecl_then [`a`,`b`,`off`,`read_size`,`stk`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >>
    FIRST [first_assum ACCEPT_TAC,
      qpat_assum `own_protected_read_at p a` (ACCEPT_TAC o CONJUNCT2 o BETA_RULE)])) >>
  disch_then (qx_choose_then `rest` strip_assume_tac) >>
  `c * k = c * n + c + c * (k - (n+1))` by
    (`n + 1 + (k - (n+1)) = k` by decide_tac >>
     metis_tac[LEFT_ADD_DISTRIB, MULT_RIGHT_1]) >>
  `m < c * k /\ c * (k - (n+1)) <= c * k - (m+1)` by decide_tac >>
  qexistsl_tac [`m`,`b`,`off`,`read_size`,`rest`] >> rpt conj_tac >|
    [first_assum ACCEPT_TAC,
     first_assum ACCEPT_TAC,
     first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) []),
     first_assum ACCEPT_TAC,
     qpat_assum `EL b.sym_base.as_pc q = EL a.sym_base.as_pc p`
       (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC,
     first_assum ACCEPT_TAC,
     qpat_assum `sym_gas_ok H (EL a.sym_base.as_pc p) a.sym_stack ==> _`
       (ACCEPT_TAC o (fn th => MATCH_MP th (ASSUME
         ``sym_gas_ok (H:num) (EL a.sym_base.as_pc p) a.sym_stack``))),
     qx_gen_tac `w` >> irule sym_protected_within_mono >>
     qexists_tac `c * (k - (n+1))` >> conj_tac >- first_assum ACCEPT_TAC >>
     first_x_assum irule >> qexists_tac `own_decode_read_result off read_size w a` >> simp[]]
QED
