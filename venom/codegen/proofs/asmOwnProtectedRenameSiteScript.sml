(* Local chunk diagrams for one actual merge-jumpdests rename site. *)
Theory asmOwnProtectedRenameSite
Ancestors
  asmOwnProtectedWindow asmOwnMergeCodecopy asmOwnMergeStep asmOwnMergeRename asmOptOwnPruneUnreachable
  asmOptMergeJumpdests asmSpliceOwn asmSymPcOwn asmSymOwnCode asmSplice asmSpliceWithin asmSymSemWithin asmSymPc
  asmSymSem asmWf asmSem asmOptimizer asmIR list arithmetic

Theorem own_rename_adjacent_window[local]:
  p = pre ++ AsmLabel x :: AsmLabel y :: more /\
  asm_labels_unique p /\ y <> x /\
  t.sym_base.as_pc = LENGTH pre /\ t.sym_base.as_stack = [] ==>
  (!k a. k < 1 /\ sym_steps_own p env own k t = SymOK a ==>
     ~asm_own_protected_mark (EL a.sym_base.as_pc p)) /\
  sym_steps_own p env own 1 t =
    (case INDEX_OF (AsmLabel y) p of NONE => SymBad "jump target"
      | SOME j => SymOK (sym_with_pc j t))
Proof
  strip_tac >> conj_tac
  >- (rpt strip_tac >> `k = 0` by decide_tac >>
      gvs[sym_steps_own_def, EL_APPEND_EQN, asm_own_protected_mark_def]) >>
  `INDEX_OF (AsmLabel y) p = SOME (LENGTH pre + 1)` by
    (drule_all rename_adjacent_label_steps >> simp_tac bool_ss [] >> metis_tac[]) >>
  simp[sym_steps_own_pos, EL_APPEND_EQN, sym_steps_own_def, sym_step_own_eq,
       sym_step_label_skip, sym_with_pc_def]
QED

Theorem own_rename_trampoline_window[local]:
  p = pre ++ AsmLabel x :: AsmPushLabel y :: AsmOp "JUMP" :: more /\
  t.sym_base.as_pc = LENGTH pre /\ t.sym_base.as_stack = [] ==>
  (!k a. k < 3 /\ sym_steps_own p env own k t = SymOK a ==>
     ~asm_own_protected_mark (EL a.sym_base.as_pc p)) /\
  sym_steps_own p env own 3 t =
    (case INDEX_OF (AsmLabel y) p of NONE => SymBad "jump target"
      | SOME j => SymOK (sym_with_pc j t))
Proof
  strip_tac >>
  `!k. k <= 3 ==> sym_steps_own p env own k t = sym_steps p env k t` by
    (mp_tac (Q.INST [`p` |-> `p`, `pre` |-> `pre`, `x` |-> `x`,
       `y` |-> `y`, `more` |-> `more`] rename_trampoline_own_agree) >>
     simp[]) >>
  drule_all rename_jump_steps >> disch_then (qspec_then `env` mp_tac) >>
  disch_then (assume_tac o CONJUNCT1) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `p = _` SUBST_ALL_TAC >>
      qpat_x_assum `sym_steps_own _ _ _ k t = SymOK a`
        (assume_tac o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
      mp_tac (Q.INST [
        `chunk` |-> `[AsmLabel x; AsmPushLabel y; AsmOp "JUMP"]`,
        `post` |-> `more`, `Mark` |-> `asm_own_protected_mark`,
        `i` |-> `k`, `u` |-> `t`] own_straight_prefix_unmarked) >>
      pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[] >>
      (impl_tac >- (qx_gen_tac `i` >> strip_tac >>
        `i = 0 \/ i = 1 \/ i = 2` by decide_tac >>
        gvs[asm_own_protected_mark_def])) >> simp[]) >>
  qpat_assum `!k. (k:num) <= 3 ==> _`
    (qspec_then `3` (PURE_ONCE_REWRITE_TAC o single o SIMP_RULE (srw_ss()) [])) >>
  qpat_assum `!n. sym_steps p env (SUC (SUC (SUC n))) t = _`
    (qspec_then `0` mp_tac) >>
  Cases_on `INDEX_OF (AsmLabel y) p` >>
  simp_tac (srw_ss()) [CONJUNCT1 sym_steps_def, sym_with_pc_def, EVAL ``SUC (SUC (SUC 0))``]
QED

Theorem own_rename_redirect_window_marked:
  p = pre ++ AsmLabel x :: next :: third :: more /\ asm_static_wf p /\
  (next = AsmLabel y /\ y <> x \/ next = AsmPushLabel y /\ third = AsmOp "JUMP") /\
  INDEX_OF (AsmLabel x) p = SOME t.sym_base.as_pc /\ t.sym_base.as_stack = [] ==>
  ?d. 0 < d /\
      (!k a. k < d /\ sym_steps_own p env own k t = SymOK a ==>
         ~asm_own_protected_mark (EL a.sym_base.as_pc p)) /\
      sym_steps_own p env own d t =
        (case INDEX_OF (AsmLabel y) p of NONE => SymBad "jump target"
          | SOME j => SymOK (sym_with_pc j t))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `asm_labels_unique p` by fs[asm_static_wf_def] >>
  `~MEM (AsmLabel x) pre` by
    (irule asm_labels_unique_append_not_mem >>
     qexists_tac `AsmLabel x :: next :: third :: more` >> conj_tac
     >- (qpat_assum `p = _` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
         FIRST_ASSUM ACCEPT_TAC) >>
     simp[]) >>
  `t.sym_base.as_pc = LENGTH pre` by
    (qpat_x_assum `INDEX_OF (AsmLabel x) p = _` mp_tac >>
     simp[INDEX_OF_APPEND, INDEX_OF_CONS]) >>
  qpat_x_assum `next = _ /\ _ \/ _` strip_assume_tac
  >- (qexists `1` >>
      `p = pre ++ AsmLabel x :: AsmLabel y :: (third :: more)` by simp[] >>
      drule_all own_rename_adjacent_window >>
      disch_then (qspecl_then [`own`, `env`] mp_tac) >> simp[]) >>
  qexists `3` >> simp[] >>
  irule own_rename_trampoline_window >> simp[] >>
  qexistsl_tac [`more`, `pre`, `x`] >> simp[]
QED

Theorem own_rename_fetch_marked:
  rn_rel x y a b /\ a.sym_base.as_pc < LENGTH p /\
  asm_own_protected_mark (EL a.sym_base.as_pc p) ==>
  b.sym_base.as_pc < LENGTH (MAP (rename_push_label x y) p) /\
  EL b.sym_base.as_pc (MAP (rename_push_label x y) p) = EL a.sym_base.as_pc p
Proof
  strip_tac >> fs[rn_rel_def, EL_MAP, rename_push_label_def, asm_own_protected_mark_def]
QED

Theorem own_rename_chunk_diagram_marked:
  p = pre ++ AsmLabel x :: next :: third :: more /\ asm_static_wf p /\
  (next = AsmLabel y /\ y <> x \/ next = AsmPushLabel y /\ third = AsmOp "JUMP") /\
  q = MAP (rename_push_label x y) p /\ rn_rel x y u v ==>
  ?d. 0 < d /\
    (!k a. 0 < k /\ k < d /\ sym_steps_own p env own k u = SymOK a ==>
       ~asm_own_protected_mark (EL a.sym_base.as_pc p)) /\
    (!a. sym_steps_own p env own d u = SymOK a ==>
       ?b. sym_steps_own q env own 1 v = SymOK b /\ rn_rel x y a b) /\
    (sym_terminal (sym_steps_own p env own d u) ==>
       sym_result_rel (sym_steps_own p env own d u) (sym_steps_own q env own 1 v))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM (AsmLabel x) p` by simp[] >>
  Cases_on `u.sym_base.as_pc < LENGTH p`
  >- (drule_all own_rename_one >>
      disch_then (qspecl_then [`own`, `env`] mp_tac) >>
      qpat_assum `q = MAP _ p` (fn th => pure_rewrite_tac[GSYM th]) >>
      Cases_on `sym_steps_own p env own 1 u` >>
      simp_tac (srw_ss()) [sym_terminal_def]
      >- (rename1 `sym_steps_own p env own 1 u = SymOK t` >>
          disch_then strip_assume_tac
          >- (qexists `1` >>
              qpat_assum `sym_steps_own p env own 1 u = _` (fn th =>
                simp_tac (srw_ss()) [th, sym_terminal_def]) >> metis_tac[]) >>
          drule_all own_rename_redirect_window_marked >>
          disch_then (qspecl_then [`own`, `env`]
            (qx_choose_then `h` strip_assume_tac)) >>
          `!k. sym_steps_own p env own (1+k) u = sym_steps_own p env own k t` by
            (gen_tac >> once_rewrite_tac[sym_steps_own_add] >>
             qpat_assum `sym_steps_own p env own 1 u = _` (fn th => simp_tac (srw_ss()) [th])) >>
          qexists `1+h` >> conj_tac >- decide_tac >> conj_tac
          >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
              `k = 1+(k-1) /\ k-1 < h` by decide_tac >>
              metis_tac[]) >>
          qpat_assum `!k. sym_steps_own p env own (1+k) u = _` (fn th =>
            pure_rewrite_tac[th]) >>
          qpat_assum `sym_steps_own p env own h t = _` (fn th => pure_rewrite_tac[th]) >>
          Cases_on `INDEX_OF (AsmLabel y) p` >> simp_tac (srw_ss()) [sym_terminal_def] >>
          metis_tac[]) >>
      rpt disch_tac >> qexists `1` >>
      qpat_assum `sym_steps_own p env own 1 u = _` (fn th =>
        simp_tac (srw_ss()) [th, sym_terminal_def]) >> metis_tac[]) >>
  `LENGTH p <= u.sym_base.as_pc` by decide_tac >>
  `sym_steps_own p env own 1 u = SymError "pc out of bounds"` by
    (qpat_assum `LENGTH p <= _` (fn th => simp_tac (srw_ss()) [th, GREATER_EQ, sym_steps_own_one])) >>
  qexists `1` >>
  qpat_assum `sym_steps_own p env own 1 u = _` (fn th =>
    simp_tac (srw_ss()) [th, sym_terminal_def]) >> metis_tac[]
QED
