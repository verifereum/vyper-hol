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
  match_mp_tac (BETA_RULE own_gas_chunk_target_one) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- decide_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (disch_tac >> BETA_TAC >> mp_tac (BETA_RULE rename_gas_handoff) >>
    (impl_tac >- (conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE))) >>
    disch_then ACCEPT_TAC) >>
  conj_tac >- (disch_tac >> BETA_TAC >> mp_tac (BETA_RULE rename_gas_step) >>
    (impl_tac >- (conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE))) >>
    disch_then ACCEPT_TAC) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality own_rename_gas_chunks:
  p = pre ++ AsmLabel x :: next :: third :: more /\ asm_static_wf p /\
  (next = AsmLabel y /\ y <> x \/ next = AsmPushLabel y /\ third = AsmOp "JUMP") ==>
  own_gas_chunks 1 p (MAP (rename_push_label x y) p) env own H (rn_rel x y)
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`q` |-> `MAP (rename_push_label x y) p`] own_rename_chunk_diagram) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choose_then `d` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `d` >> match_mp_tac (BETA_RULE rename_counted_chunk) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!k a. 0 < k /\ k < d /\ _ ==> _` drule_all >>
      BETA_TAC >> metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  qpat_assum `sym_terminal (sym_steps_own p env own d u) ==> sym_result_rel _ _` drule >>
  disch_then (ACCEPT_TAC o CONJUNCT2 o MATCH_MP sym_result_rel_terminal)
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

Triviality merge_jumpdests_same_budget_wf:
  asm_static_wf p ==>
  asm_static_wf (FST (merge_jumpdests p)) /\
  gas_protected_same_budget p (FST (merge_jumpdests p))
Proof
  strip_tac >>
  mp_tac (Q.SPEC `gas_protected_same_budget` merge_jumpdests_prefix_transport_wf_for) >>
  BETA_TAC >>
  (impl_tac >- (conj_tac >- simp[] >>
    conj_tac >- (rpt gen_tac >> disch_tac >>
      mp_tac (BETA_RULE rename_site_gas_protected) >> simp[]) >>
    metis_tac[])) >>
  disch_then (qspec_then `p` mp_tac) >> simp[]
QED

Theorem merge_jumpdests_protected_within:
  asm_static_wf p /\ start.as_pc = 0 /\
  sym_protected_within (sym_gas_ok H) p env own h k (sym_init start) ==>
  sym_protected_within (sym_gas_ok H) (FST (merge_jumpdests p))
    env own h k (sym_init start)
Proof
  strip_tac >> drule merge_jumpdests_same_budget_wf >>
  disch_then (mp_tac o BETA_RULE o CONJUNCT2) >> metis_tac[]
QED

Theorem merge_jumpdests_gas_protected:
  gas_protected_program_rel p (FST (merge_jumpdests p))
Proof
  BETA_TAC >> strip_tac >> drule merge_jumpdests_same_budget_wf >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `1` >> simp[] >> rpt strip_tac >>
  irule merge_jumpdests_protected_within >> simp[]
QED
