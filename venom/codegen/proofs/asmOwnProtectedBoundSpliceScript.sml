Theory asmOwnProtectedBoundSplice
Ancestors
  asmOwnProtectedBoundTransport asmOwnProtectedSplice asmOwnProtectedSpliceBoundary
  asmOwnProtectedWindow asmOptOwnPruneUnreachable asmOwnSpliceStep asmSpliceWithinOwn
  asmSpliceOwn asmSplice asmSymWithin asmSymPc asmSymSem asmSem asmWf list arithmetic
  asmOwnMarkedChunks asmOwnProtectedWithin asmSymSemWithin finalizerContract
  asmSymOwnStraightPc asmOptimizer

Overload own_counted_window = ``\pre pat repl post.
  !env own u. u.sym_base.as_pc = LENGTH pre /\ u.sym_base.as_stack = [] ==>
    ?d e. 0 < d /\ e <= 2 * d /\
      own_window_results pre pat repl post env own u d e /\
      (!i a. i < d /\ sym_steps_own (pre ++ pat ++ post) env own i u = SymOK a /\
        a.sym_base.as_pc < LENGTH (pre ++ pat ++ post) ==>
        ~protected_read_op (EL a.sym_base.as_pc (pre ++ pat ++ post))) /\
      (!H. own_gas_prefix (pre ++ pat ++ post) env own H 1 u ==>
        own_gas_prefix (pre ++ repl ++ post) env own H e u) /\
      (sym_terminal (sym_steps_own (pre ++ pat ++ post) env own d u) ==> e <= 2)``

Theorem own_counted_window_plain:
  (!env own u. u.sym_base.as_pc = LENGTH pre /\ u.sym_base.as_stack = [] ==>
    ?d e. 0 < d /\ e <= 2 * d /\ own_window_results pre pat repl post env own u d e /\
      sym_prefix_all (sym_steps_own (pre ++ pat ++ post) env own)
        (\i stk. asm_plain_inst i) (\i. F) (pre ++ pat ++ post) d u /\
      sym_prefix_all (sym_steps_own (pre ++ repl ++ post) env own)
        (\i stk. asm_plain_inst i) (\i. F) (pre ++ repl ++ post) e u /\
      (sym_terminal (sym_steps_own (pre ++ pat ++ post) env own d u) ==> e <= 2)) ==>
  own_counted_window pre pat repl post
Proof
  disch_tac >> BETA_TAC >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`env`,`own`,`u`] mp_tac) >>
  asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`d`,`e`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`d`,`e`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac
  >- (first_x_assum drule_all >> simp[asm_plain_inst_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> first_x_assum drule_all >> strip_tac >> simp[] >>
  mp_tac (Q.INST [`H` |-> `H`] sym_within_ok_gas) >>
  simp[sym_within_ok_def] >> metis_tac[]
QED

Theorem own_counted_window_straight:
  pat <> [] /\ LENGTH repl <= 2 /\ LENGTH repl <= 2 * LENGTH pat /\
  EVERY asm_straight_plain pat /\ EVERY asm_straight_plain repl /\
  (!env own ss. ss.sym_base.as_pc = LENGTH pre /\ ss.sym_base.as_stack = [] ==>
     own_window_results pre pat repl post env own ss (LENGTH pat) (LENGTH repl)) ==>
  own_counted_window pre pat repl post
Proof
  strip_tac >> match_mp_tac own_counted_window_plain >> rpt gen_tac >> strip_tac >>
  `0 < LENGTH pat` by (Cases_on `pat` >> fs[]) >>
  `own_window_results pre pat repl post env own u (LENGTH pat) (LENGTH repl)` by
    (qpat_assum `!env own ss. _ ==> _` (qspecl_then [`env`,`own`,`u`] mp_tac) >> simp[]) >>
  `sym_prefix_all (sym_steps_own (pre ++ pat ++ post) env own)
    (\i stk. asm_plain_inst i) (\i. F) (pre ++ pat ++ post) (LENGTH pat) u` by
    (mp_tac (Q.INST [`chunk` |-> `pat`, `ss` |-> `u`] plain_chunk_prefix) >> simp[]) >>
  `sym_prefix_all (sym_steps_own (pre ++ repl ++ post) env own)
    (\i stk. asm_plain_inst i) (\i. F) (pre ++ repl ++ post) (LENGTH repl) u` by
    (mp_tac (Q.INST [`chunk` |-> `repl`, `ss` |-> `u`] plain_chunk_prefix) >> simp[]) >>
  qexistsl_tac [`LENGTH pat`,`LENGTH repl`] >>
  fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

fun first_gas_step count =
  mp_tac (BETA_RULE (Q.INST [`n` |-> count, `p` |-> `pre ++ pat ++ post`]
    own_gas_prefix_first)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_then ACCEPT_TAC;

Triviality own_counted_window_at_head:
  asm_splice_ok pat repl /\ own_counted_window pre pat repl post /\
  asm_own_protected_splice_rel pre pat repl post u v /\ u.sym_base.as_pc = LENGTH pre ==>
  ?d. own_gas_chunk 2 (pre ++ pat ++ post) (pre ++ repl ++ post) env own H
    (asm_own_protected_splice_rel pre pat repl post) u v d
Proof
  strip_tac >>
  `u.sym_base.as_stack = [] /\ sym_state_labels_in (asm_label_refs (pre ++ pat ++ post)) u /\
   v = u` by
    (fs[asm_own_protected_splice_rel_def, splice_pc_def] >>
     qpat_assum `u.sym_base.as_pc = LENGTH pre` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     simp[sym_with_pc_def]) >>
  qpat_x_assum `own_counted_window _ _ _ _` (mp_tac o BETA_RULE) >>
  disch_then (qspecl_then [`env`,`own`,`u`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`d`,`e`] (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `d` >> BETA_TAC >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
  >- (rpt strip_tac >> first_x_assum drule_all >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all sym_steps_own_preserves_splice_invariant >> strip_tac >>
      qpat_assum `!a. sym_steps_own _ _ _ d u = SymOK a ==> _` drule >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      rename1 `sym_steps_own _ _ _ d u = SymOK a` >>
      qexistsl_tac [`e`, `sym_with_pc (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl)
                            a.sym_base.as_pc) a`] >>
      rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- (qpat_assum `v = u` (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC)
      >- (qpat_assum `v = u` (PURE_ONCE_REWRITE_TAC o single) >>
          qpat_assum `!H. _ ==> _` (qspec_then `H` mp_tac) >>
          (impl_tac >- (first_gas_step `d`)) >>
          disch_then ACCEPT_TAC) >>
      simp[asm_own_protected_splice_rel_def] >> decide_tac) >>
  rpt gen_tac >> strip_tac >>
  `0 < n` by (Cases_on `n` >> fs[sym_steps_own_def, sym_terminal_def]) >>
  `sym_steps_own (pre ++ pat ++ post) env own d u =
   sym_steps_own (pre ++ pat ++ post) env own n u` by
    (qpat_assum `n <= d` (PURE_ONCE_REWRITE_TAC o single o MATCH_MP own_steps_cut) >>
     qpat_x_assum `sym_terminal (sym_steps_own _ _ _ n u)` mp_tac >>
     Cases_on `sym_steps_own (pre ++ pat ++ post) env own n u` >> simp[sym_terminal_def]) >>
  `sym_terminal (sym_steps_own (pre ++ pat ++ post) env own d u)` by
    (qpat_assum `sym_steps_own _ _ _ d u = sym_steps_own _ _ _ n u` (PURE_ONCE_REWRITE_TAC o single) >>
     first_assum ACCEPT_TAC) >>
  qexists_tac `e` >> rpt conj_tac
  >- (`e <= 2` by metis_tac[] >> decide_tac)
  >- (qpat_assum `v = u` (PURE_ONCE_REWRITE_TAC o single) >>
      qpat_assum `sym_terminal (sym_steps_own _ _ _ d u) ==> sym_result_rel _ _`
        (drule_then (ACCEPT_TAC o CONJUNCT2 o MATCH_MP sym_result_rel_terminal))) >>
  qpat_assum `v = u` (PURE_ONCE_REWRITE_TAC o single) >>
  qpat_assum `!H. _ ==> _` (qspec_then `H` mp_tac) >>
  (impl_tac >- (first_gas_step `n`)) >>
  disch_then ACCEPT_TAC
QED

Triviality protected_splice_outside_gas:
  asm_splice_ok pat repl /\
  (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pre ++ pat ++ post))) /\
  asm_own_protected_splice_rel pre pat repl post u v /\
  u.sym_base.as_pc <> LENGTH pre ==>
  own_gas_chunk 2 (pre ++ pat ++ post) (pre ++ repl ++ post) env own H
    (asm_own_protected_splice_rel pre pat repl post) u v 1
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `pat <> []` by fs[asm_splice_ok_def] >>
  SUBGOAL_THEN ``u.sym_base.as_pc < LENGTH (pre:asm_inst list) \/
     LENGTH pre + LENGTH (pat:asm_inst list) <= u.sym_base.as_pc`` assume_tac
  >- fs[asm_own_protected_splice_rel_def] >>
  `v = sym_with_pc (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl)
                      u.sym_base.as_pc) u /\ v.sym_stack = u.sym_stack` by
    fs[asm_own_protected_splice_rel_def, sym_with_pc_def] >>
  `u.sym_base.as_pc < LENGTH (pre ++ pat ++ post) ==>
   v.sym_base.as_pc < LENGTH (pre ++ repl ++ post) /\
   EL v.sym_base.as_pc (pre ++ repl ++ post) = EL u.sym_base.as_pc (pre ++ pat ++ post)` by
    (strip_tac >> qpat_assum `v = sym_with_pc _ _` (PURE_ONCE_REWRITE_TAC o single) >>
     PURE_REWRITE_TAC[sym_with_pc_def] >> simp_tac (srw_ss()) [] >>
     mp_tac (Q.INST [`pfx` |-> `pre`, `sfx` |-> `post`, `i` |-> `u.sym_base.as_pc`]
       (INST_TYPE [alpha |-> ``:asm_inst``] splice_fetch)) >> fs[]) >>
  match_mp_tac own_gas_chunk_one >> BETA_TAC >> simp[] >>
  conj_tac
  >- (gen_tac >> strip_tac >>
      mp_tac (Q.INST [`a` |-> `a`, `u` |-> `u`, `v` |-> `v`, `env` |-> `env`,
        `own` |-> `own`] protected_splice_outside_one) >> simp[]) >>
  Cases_on `u.sym_base.as_pc < LENGTH (pre ++ pat ++ post)`
  >- (qpat_assum `u.sym_base.as_pc < LENGTH _ ==> _` drule >> strip_tac >>
      PURE_REWRITE_TAC[sym_steps_own_one, GREATER_EQ, GSYM NOT_LESS] >>
      pure_asm_rewrite_tac[COND_CLAUSES] >> strip_tac >>
      qpat_assum `v = sym_with_pc _ _` (PURE_ONCE_REWRITE_TAC o single) >>
      metis_tac[splice_inst_step_own_terminal, sym_result_rel_terminal]) >>
  simp[sym_steps_own_one, GREATER_EQ, GSYM NOT_LESS, sym_terminal_def]
QED

Overload gas_protected_program_rel = ``\p q.
  asm_static_wf p ==> asm_static_wf q /\
  ?c. 0 < c /\ !H env own h k start. start.as_pc = 0 /\
    sym_protected_within (sym_gas_ok H) p env own h k (sym_init start) ==>
    sym_protected_within (sym_gas_ok H) q env own h (c * k) (sym_init start)``

Theorem gas_protected_program_refl:
  gas_protected_program_rel p p
Proof
  BETA_TAC >> strip_tac >> simp[] >> qexists_tac `1` >> simp[]
QED

Theorem gas_protected_program_trans:
  gas_protected_program_rel p q /\ gas_protected_program_rel q r ==>
  gas_protected_program_rel p r
Proof
  BETA_TAC >> strip_tac >> strip_tac >>
  qpat_assum `asm_static_wf p ==> _` drule >> strip_tac >>
  qpat_assum `asm_static_wf q ==> _` drule >> strip_tac >> simp[] >>
  qmatch_asmsub_rename_tac `sym_protected_within _ q _ _ _ (ca * _) _` >>
  qmatch_asmsub_rename_tac `sym_protected_within _ r _ _ _ (cb * _) _` >>
  qexists_tac `cb * ca` >> conj_tac >- simp[] >> rpt gen_tac >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [GSYM MULT_ASSOC] >>
  qpat_assum `!H env own h k start. _ ==> sym_protected_within _ r _ _ _ _ _`
    (qspecl_then [`H`,`env`,`own`,`h`,`ca*k`,`start`] mp_tac) >>
  (impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
    qpat_assum `!H env own h k start. _ ==> sym_protected_within _ q _ _ _ _ _`
      (qspecl_then [`H`,`env`,`own`,`h`,`k`,`start`] mp_tac) >> simp[])) >>
  disch_then ACCEPT_TAC
QED

Theorem gas_protected_splice_site:
  asm_splice_ok pat repl /\
  (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pre ++ pat ++ post))) /\
  (asm_static_wf (pre ++ pat ++ post) ==> own_counted_window pre pat repl post) ==>
  gas_protected_program_rel (pre ++ pat ++ post) (pre ++ repl ++ post)
Proof
  strip_tac >> BETA_TAC >> strip_tac >> conj_tac
  >- (`!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pre ++ repl ++ post))` by
        (fs[asm_splice_ok_def, asm_label_refs_def] >> metis_tac[]) >>
      drule_all asm_splice_static_wf >> simp[]) >>
  qexists_tac `2` >> simp_tac (srw_ss()) [] >> rpt gen_tac >> strip_tac >>
  qpat_assum `asm_static_wf _ ==> own_counted_window _ _ _ _` drule >>
  disch_then assume_tac >>
  mp_tac (BETA_RULE (Q.INST [`p` |-> `pre ++ pat ++ post`, `q` |-> `pre ++ repl ++ post`,
    `c` |-> `2`, `R` |-> `asm_own_protected_splice_rel pre pat (repl:asm_inst list) post`]
    sym_protected_within_if_gas_chunks)) >>
  (impl_tac >- (conj_tac >- decide_tac >> conj_tac
    >- (rpt gen_tac >> strip_tac >> Cases_on `u.sym_base.as_pc = LENGTH pre`
      >- (mp_tac (BETA_RULE (Q.INST [`u` |-> `u`, `v` |-> `v`]
            own_counted_window_at_head)) >>
          (impl_tac >- (rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE))) >>
          simp_tac (srw_ss()) []) >>
      mp_tac (BETA_RULE (Q.INST [`u` |-> `u`, `v` |-> `v`]
          protected_splice_outside_gas)) >>
      (impl_tac >- simp[]) >> disch_then assume_tac >>
      qexists_tac `1` >> first_assum ACCEPT_TAC) >>
    rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
    `a.sym_base.as_pc <> LENGTH pre` by
      (strip_tac >> `a.sym_base.as_stack = []` by fs[asm_own_protected_splice_rel_def] >>
       qpat_assum `own_counted_window _ _ _ _`
         (qspecl_then [`env`,`own`,`a`] mp_tac o BETA_RULE) >>
       asm_rewrite_tac[] >>
       disch_then (qx_choosel_then [`d`,`e`] (map_every assume_tac o CONJUNCTS)) >>
       qpat_assum `!i x. i < d /\ _ ==> ~_` (qspecl_then [`0`,`a`] mp_tac) >>
       simp[sym_steps_own_def]) >>
    `!w. asm_own_protected_splice_rel pre pat repl post
       (own_decode_read_result off read_size w a) (own_decode_read_result off read_size w b)` by
      (irule protected_splice_read_outside >> simp[]) >>
    qexists_tac `stk` >> fs[asm_own_protected_splice_rel_def, sym_with_pc_def])) >>
  disch_then (qspecl_then [`h`,`k`,`sym_init start`,`sym_init start`] mp_tac) >>
  simp[asm_own_protected_splice_rel_def, sym_with_pc_def, splice_pc_def,
       sym_init_def, sym_state_labels_in_def, MEM_MAP] >> Cases_on `pre` >> simp[]
QED

Theorem own_counted_window_keep_first:
  0 < d /\ d <= LENGTH pat /\ HD pat = x /\
  (!i. i < d ==> ~protected_read_op (EL i pat) /\
    (SUC i < d ==> EL i pat <> AsmOp "JUMP" /\ EL i pat <> AsmOp "JUMPI")) /\
  (!env own u. u.sym_base.as_pc = LENGTH pre /\ u.sym_base.as_stack = [] ==>
     own_window_results pre pat [x] post env own u d 1) ==>
  own_counted_window pre pat [x] post
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> BETA_TAC >> rpt gen_tac >> strip_tac >>
  qpat_assum `!env own u. _ ==> _` (qspecl_then [`env`,`own`,`u`] mp_tac) >>
  (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (map_every assume_tac o CONJUNCTS o BETA_RULE) >>
  qexistsl_tac [`d`,`1`] >> rpt conj_tac >|
    [first_assum ACCEPT_TAC,
     decide_tac,
     first_assum ACCEPT_TAC,
     first_assum ACCEPT_TAC,
     rpt strip_tac >>
     `a.sym_base.as_pc = LENGTH pre + i` by
       (mp_tac (Q.INST [`p` |-> `pre ++ pat ++ post`, `env` |-> `env`,
           `own` |-> `own`] own_straight_steps_pc |>
           Q.SPECL [`i`, `u`, `a`]) >>
        impl_tac >- (conj_tac >-
         (qx_gen_tac `j` >> strip_tac >>
          `SUC j < d` by decide_tac >>
          qpat_assum `!i. i < d ==> _` (qspec_then `j` mp_tac) >>
          `j < LENGTH pat` by decide_tac >> simp[EL_APPEND_EQN]) >>
         first_assum ACCEPT_TAC) >>
        simp[]) >>
     `i < LENGTH pat` by decide_tac >>
     qpat_assum `!i. i < d ==> _`
       (assume_tac o CONJUNCT1 o C MATCH_MP (ASSUME ``(i:num) < d``) o Q.SPEC `i`) >>
     fs[EL_APPEND_EQN],
     gen_tac >>
     Cases_on `pat` >- fs[] >>
     fs[sym_steps_own_def, EL_APPEND_EQN, arithmeticTheory.ADD_CLAUSES],
     simp[]]
QED
