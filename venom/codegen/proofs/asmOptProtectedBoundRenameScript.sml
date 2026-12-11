Theory asmOptProtectedBoundRename
Ancestors
  asmOwnProtectedBoundTransport asmOwnProtectedBoundSplice asmOwnProtectedRename
  asmOwnDecodeReadRename asmOwnMergeRename asmFinalizerPrefixRename asmOptMergeJumpdests
  asmOptOwnMergeJumpdests
  asmOwnMarkedChunks asmOptOwnPruneUnreachable asmOwnProtectedWithin asmSymWithin
  asmSpliceOwn asmSplice asmSymOwnCode asmSymSem asmSem asmOptimizer asmWf list arithmetic
  finalizerContract

Triviality rename_gas_step:
  rn_rel x y u v /\ own_gas_prefix p env own H 1 u ==>
  own_gas_prefix (MAP (rename_push_label x y) p) env own H 1 v
Proof
  simp[own_gas_prefix_one] >> strip_tac >>
  `v.sym_base = u.sym_base /\ LIST_REL (sv_rel x y) u.sym_stack v.sym_stack` by fs[rn_rel_def] >>
  mp_tac (Q.INST [`R` |-> `sym_gas_ok H`, `Q` |-> `\i. F`,
    `i` |-> `EL u.sym_base.as_pc p`, `stk` |-> `u.sym_stack`, `stk'` |-> `v.sym_stack`]
    within_ok_rename) >> simp[sym_within_ok_gas, EL_MAP]
QED

Triviality rename_gas_handoff:
  rn_rel x y u v /\ own_protected_read_at p u ==>
  own_protected_handoff p (MAP (rename_push_label x y) p) H (rn_rel x y) u v
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `v.sym_base = u.sym_base` by fs[rn_rel_def] >>
  `v.sym_base.as_pc < LENGTH (MAP (rename_push_label x y) p) /\
   EL v.sym_base.as_pc (MAP (rename_push_label x y) p) = EL u.sym_base.as_pc p` by
    (irule own_rename_fetch >> metis_tac[]) >>
  simp[] >> strip_tac >>
  mp_tac (SIMP_RULE (srw_ss()) [sym_steps_own_def] (BETA_RULE
    (Q.INST [`p` |-> `p`, `H` |-> `H`] rename_gas_step))) >> simp[]
QED

Triviality rename_counted_chunk:
  0 < d /\ rn_rel x y u v /\
  (!n a. 0 < n /\ n < d /\ sym_steps_own p env own n u = SymOK a ==>
    ~own_protected_read_at p a) /\
  (!a. sym_steps_own p env own d u = SymOK a ==>
    ?b. sym_steps_own (MAP (rename_push_label x y) p) env own 1 v = SymOK b /\ rn_rel x y a b) /\
  (sym_terminal (sym_steps_own p env own d u) ==>
    sym_terminal (sym_steps_own (MAP (rename_push_label x y) p) env own 1 v)) ==>
  own_gas_chunk 1 p (MAP (rename_push_label x y) p) env own H (rn_rel x y) u v d
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `n = 0` by (spose_not_then assume_tac >> `0 < n` by decide_tac >> metis_tac[]) >>
      `a = u` by fs[sym_steps_own_def] >> pop_assum SUBST_ALL_TAC >> simp[] >>
      mp_tac (BETA_RULE rename_gas_handoff) >> simp[]) >>
  `!n. 0 < n /\ own_gas_prefix p env own H n u ==>
       own_gas_prefix (MAP (rename_push_label x y) p) env own H 1 v` by
    (rpt gen_tac >> BETA_TAC >> strip_tac >>
     mp_tac (BETA_RULE (Q.INST [`p` |-> `p`, `n` |-> `n`] own_gas_prefix_first)) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     mp_tac (BETA_RULE rename_gas_step) >> simp_tac (srw_ss()) [] >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!a. sym_steps_own _ _ _ d u = SymOK a ==> _` drule >>
      disch_then (qx_choose_then `b` strip_assume_tac) >>
      qexistsl_tac [`1`,`b`] >> simp_tac (srw_ss()) [] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qpat_assum `!n. 0 < n /\ _ ==> _`
        (qspec_then `d` (mp_tac o SIMP_RULE (srw_ss()) [] o BETA_RULE)) >>
      simp_tac (srw_ss()) [] >>
      (impl_tac >- (rpt conj_tac >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) []))) >>
      disch_then ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >>
  `0 < n` by (Cases_on `n` >> fs[sym_steps_own_def, sym_terminal_def]) >>
  `sym_steps_own p env own d u = sym_steps_own p env own n u` by
    (qpat_assum `n <= d` (PURE_ONCE_REWRITE_TAC o single o MATCH_MP own_steps_cut) >>
     qpat_x_assum `sym_terminal (sym_steps_own _ _ _ n u)` mp_tac >>
     Cases_on `sym_steps_own p env own n u` >> simp[sym_terminal_def]) >>
  `sym_terminal (sym_steps_own p env own d u)` by simp[] >>
  qexists_tac `1` >> simp_tac (srw_ss()) [] >> rpt conj_tac
  >- decide_tac
  >- (first_x_assum drule >> simp[]) >>
  qpat_assum `!n. 0 < n /\ _ ==> _`
    (qspec_then `n` (mp_tac o SIMP_RULE (srw_ss()) [] o BETA_RULE)) >>
  (impl_tac >- (rpt conj_tac >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) []))) >>
  disch_then ACCEPT_TAC
QED

Triviality own_rename_gas_chunks:
  p = pre ++ AsmLabel x :: next :: third :: more /\ asm_static_wf p /\
  (next = AsmLabel y /\ y <> x \/ next = AsmPushLabel y /\ third = AsmOp "JUMP") ==>
  own_gas_chunks 1 p (MAP (rename_push_label x y) p) env own H (rn_rel x y)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> BETA_TAC >> rpt gen_tac >> strip_tac >>
  `MEM (AsmLabel x) p` by simp[] >>
  Cases_on `u.sym_base.as_pc < LENGTH p`
  >- (drule_all own_rename_one >>
      disch_then (qspecl_then [`own`,`env`] mp_tac) >>
      Cases_on `sym_steps_own p env own 1 u` >>
      PURE_REWRITE_TAC [TypeBase.case_def_of ``:sym_result``] >>
      CONV_TAC (LAND_CONV (DEPTH_CONV BETA_CONV))
      >- (rename1 `sym_steps_own p env own 1 u = SymOK t` >>
          disch_then strip_assume_tac
          >- (qexists_tac `1` >> mp_tac (BETA_RULE (Q.INST [`d` |-> `1`] rename_counted_chunk)) >>
              (impl_tac >- (conj_tac >- decide_tac >> conj_tac >- first_assum ACCEPT_TAC >>
                qpat_assum `sym_steps_own p env own 1 u = _` (PURE_REWRITE_TAC o single) >>
                simp_tac (srw_ss()) [sym_terminal_def] >> qexists_tac `t'` >>
                conj_tac >> first_assum ACCEPT_TAC)) >>
              disch_then ACCEPT_TAC) >>
          drule_all own_rename_redirect_window >>
          disch_then (qspecl_then [`own`,`env`] (qx_choose_then `h` strip_assume_tac)) >>
          `!k. sym_steps_own p env own (1+k) u = sym_steps_own p env own k t` by
            (gen_tac >> simp[Once sym_steps_own_add]) >>
          qexists_tac `1+h` >> mp_tac (BETA_RULE (Q.INST [`d` |-> `1+h`] rename_counted_chunk)) >>
          (impl_tac >- (conj_tac >- decide_tac >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
            >- (rpt gen_tac >> strip_tac >>
                `n = 1 + (n-1) /\ n-1 < h` by decide_tac >>
                `sym_steps_own p env own (n-1) t = SymOK a` by metis_tac[] >>
                qpat_assum `!k a. k < h /\ _ ==> _`
                  (qspecl_then [`n-1`,`a`] mp_tac) >> simp[]) >>
            qpat_assum `!k. sym_steps_own p env own (1+k) u = _`
              (PURE_REWRITE_TAC o single) >>
            qpat_assum `sym_steps_own p env own h t = _`
              (PURE_REWRITE_TAC o single) >>
            Cases_on `INDEX_OF (AsmLabel y) p` >>
            simp_tac (srw_ss()) [sym_terminal_def] >> metis_tac[])) >>
          disch_then ACCEPT_TAC) >>
      rpt disch_tac >> qexists_tac `1` >>
      mp_tac (BETA_RULE (Q.INST [`d` |-> `1`] rename_counted_chunk)) >>
      (impl_tac >- (conj_tac >- decide_tac >> conj_tac >- first_assum ACCEPT_TAC >>
        qpat_assum `sym_steps_own p env own 1 u = _`
          (PURE_REWRITE_TAC o single) >> simp_tac (srw_ss()) [sym_terminal_def] >>
        first_assum (ACCEPT_TAC o CONJUNCT2 o MATCH_MP sym_result_rel_terminal o
          SIMP_RULE (srw_ss()) [sym_terminal_def]))) >>
      disch_then ACCEPT_TAC) >>
  `sym_steps_own p env own 1 u = SymError "pc out of bounds"` by
    simp[sym_steps_own_one, GREATER_EQ, GSYM NOT_LESS] >>
  qexists_tac `1` >> mp_tac (BETA_RULE (Q.INST [`d` |-> `1`] rename_counted_chunk)) >>
  (impl_tac >- (conj_tac >- decide_tac >> conj_tac >- first_assum ACCEPT_TAC >>
    qpat_assum `sym_steps_own p env own 1 u = _` (PURE_REWRITE_TAC o single) >>
    simp_tac (srw_ss()) [sym_terminal_def])) >> disch_then ACCEPT_TAC
QED

Overload gas_protected_same_budget[local] = ``\p q.
  !H env own h k start. start.as_pc = 0 /\
    sym_protected_within (sym_gas_ok H) p env own h k (sym_init start) ==>
    sym_protected_within (sym_gas_ok H) q env own h k (sym_init start)``

Triviality rename_site_gas_protected:
  (next = AsmLabel y /\ y <> x \/ next = AsmPushLabel y /\ third = AsmOp "JUMP") /\
  asm_static_wf (pre ++ AsmLabel x :: next :: third :: more) ==>
  gas_protected_same_budget (pre ++ AsmLabel x :: next :: third :: more)
    (MAP (rename_push_label x y) (pre ++ AsmLabel x :: next :: third :: more))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `p = pre ++ AsmLabel x :: next :: third :: more` >>
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`c` |-> `1`, `q` |-> `MAP (rename_push_label x y) p`,
    `R` |-> `rn_rel x y`] sym_protected_within_if_gas_chunks) >>
  (impl_tac >- (simp_tac (srw_ss()) [] >> conj_tac
    >- (mp_tac (Q.INST [`p` |-> `p`, `pre` |-> `pre`, `next` |-> `next`,
            `third` |-> `third`, `more` |-> `more`] own_rename_gas_chunks) >>
        simp[Abbr `p`]) >>
    rpt gen_tac >> strip_tac >> irule own_decode_read_result_rename >> simp[] >>
    goal_assum ACCEPT_TAC)) >>
  disch_then (qspecl_then [`h`,`k`,`sym_init start`,`sym_init start`] mp_tac) >>
  simp[rn_rel_def, sym_init_def, ml_rel_def, mem_blocks_ok_def]
QED

Theorem merge_jumpdests_protected_within:
  asm_static_wf p /\ start.as_pc = 0 /\
  sym_protected_within (sym_gas_ok H) p env own h k (sym_init start) ==>
  sym_protected_within (sym_gas_ok H) (FST (merge_jumpdests p))
    env own h k (sym_init start)
Proof
  strip_tac >>
  mp_tac (Q.SPEC `gas_protected_same_budget` merge_jumpdests_prefix_transport_for) >>
  BETA_TAC >>
  (impl_tac >- (conj_tac >- simp[] >>
    conj_tac >- (rpt gen_tac >> disch_tac >>
      mp_tac (BETA_RULE rename_site_gas_protected) >> simp[]) >>
    metis_tac[])) >>
  disch_then (mp_tac o C MATCH_MP (ASSUME ``asm_static_wf p``) o Q.SPEC `p`) >>
  BETA_TAC >>
  disch_then (qspecl_then [`H`,`env`,`own`,`h`,`k`,`start`] mp_tac) >> simp[]
QED

Theorem merge_jumpdests_gas_protected:
  gas_protected_program_rel p (FST (merge_jumpdests p))
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- (mp_tac (Q.SPEC `p` merge_jumpdests_refines_own) >> simp[asm_refines_own_def]) >>
  qexists_tac `1` >> simp[] >>
  rpt gen_tac >> strip_tac >> irule merge_jumpdests_protected_within >> simp[]
QED
