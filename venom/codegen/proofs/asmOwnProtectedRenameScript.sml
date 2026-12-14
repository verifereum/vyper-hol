(* Local chunk diagrams for one actual merge-jumpdests rename site. *)
Theory asmOwnProtectedRename
Ancestors
  asmOwnMergeCodecopy asmOwnMergeStep asmOwnMergeRename asmOptOwnPruneUnreachable
  asmOptMergeJumpdests asmSpliceOwn asmSymPcOwn asmSymOwnCode asmSplice asmSpliceWithin asmSymSemWithin asmSymPc
  asmSymSem asmWf asmSem asmOptimizer asmIR list arithmetic

Theorem own_rename_adjacent_window[local]:
  p = pre ++ AsmLabel x :: AsmLabel y :: more /\
  asm_labels_unique p /\ y <> x /\
  t.sym_base.as_pc = LENGTH pre /\ t.sym_base.as_stack = [] ==>
  (!k a. k < 1 /\ sym_steps_own p env own k t = SymOK a ==>
     EL a.sym_base.as_pc p <> AsmOp "MLOAD" /\
     EL a.sym_base.as_pc p <> AsmOp "MCOPY" /\
     EL a.sym_base.as_pc p <> AsmOp "SHA3") /\
  sym_steps_own p env own 1 t =
    (case INDEX_OF (AsmLabel y) p of NONE => SymBad "jump target"
      | SOME j => SymOK (sym_with_pc j t))
Proof
  strip_tac >> conj_tac
  >- (rpt strip_tac >> `k = 0` by decide_tac >>
      gvs[sym_steps_own_def, EL_APPEND_EQN]) >>
  `INDEX_OF (AsmLabel y) p = SOME (LENGTH pre + 1)` by
    (drule_all rename_adjacent_label_steps >> simp_tac bool_ss [] >> metis_tac[]) >>
  simp[sym_steps_own_pos, EL_APPEND_EQN, sym_steps_own_def, sym_step_own_eq,
       sym_step_label_skip, sym_with_pc_def]
QED

Theorem own_rename_trampoline_window[local]:
  p = pre ++ AsmLabel x :: AsmPushLabel y :: AsmOp "JUMP" :: more /\
  t.sym_base.as_pc = LENGTH pre /\ t.sym_base.as_stack = [] ==>
  (!k a. k < 3 /\ sym_steps_own p env own k t = SymOK a ==>
     EL a.sym_base.as_pc p <> AsmOp "MLOAD" /\
     EL a.sym_base.as_pc p <> AsmOp "MCOPY" /\
     EL a.sym_base.as_pc p <> AsmOp "SHA3") /\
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
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qspec_then `\i. i = AsmOp "MLOAD" \/ i = AsmOp "MCOPY" \/ i = AsmOp "SHA3"` mp_tac)) >>
  (impl_tac >- (simp[asm_plain_inst_def] >> metis_tac[])) >>
  simp_tac (srw_ss()) [sym_steps_ok_as_prefix_all] >> disch_then assume_tac >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `sym_steps p env k t = SymOK a` by metis_tac[LESS_IMP_LESS_OR_EQ] >>
      qpat_assum `!j b. (j:num) < 3 /\ _ ==> _`
        (qspecl_then [`k`, `a`] mp_tac) >>
      (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then (ACCEPT_TAC o CONJUNCT2)) >>
  qpat_assum `!k. (k:num) <= 3 ==> _`
    (qspec_then `3` (PURE_ONCE_REWRITE_TAC o single o SIMP_RULE (srw_ss()) [])) >>
  qpat_assum `!n. sym_steps p env (SUC (SUC (SUC n))) t = _`
    (qspec_then `0` mp_tac) >>
  Cases_on `INDEX_OF (AsmLabel y) p` >>
  simp_tac (srw_ss()) [CONJUNCT1 sym_steps_def, sym_with_pc_def, EVAL ``SUC (SUC (SUC 0))``]
QED

Theorem own_rename_redirect_window:
  p = pre ++ AsmLabel x :: next :: third :: more /\ asm_static_wf p /\
  (next = AsmLabel y /\ y <> x \/ next = AsmPushLabel y /\ third = AsmOp "JUMP") /\
  INDEX_OF (AsmLabel x) p = SOME t.sym_base.as_pc /\ t.sym_base.as_stack = [] ==>
  ?d. 0 < d /\
      (!k a. k < d /\ sym_steps_own p env own k t = SymOK a ==>
         EL a.sym_base.as_pc p <> AsmOp "MLOAD" /\
         EL a.sym_base.as_pc p <> AsmOp "MCOPY" /\
         EL a.sym_base.as_pc p <> AsmOp "SHA3") /\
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

Theorem own_rename_fetch:
  rn_rel x y a b /\ a.sym_base.as_pc < LENGTH p /\
  (EL a.sym_base.as_pc p = AsmOp "MLOAD" \/
   EL a.sym_base.as_pc p = AsmOp "MCOPY" \/
   EL a.sym_base.as_pc p = AsmOp "SHA3") ==>
  b.sym_base.as_pc < LENGTH (MAP (rename_push_label x y) p) /\
  EL b.sym_base.as_pc (MAP (rename_push_label x y) p) = EL a.sym_base.as_pc p
Proof
  strip_tac >> fs[rn_rel_def, EL_MAP, rename_push_label_def]
QED

Theorem own_rename_one:
  asm_static_wf p /\ MEM (AsmLabel x) p /\ rn_rel x y u v /\ u.sym_base.as_pc < LENGTH p ==>
  case sym_steps_own p env own 1 u of
    SymOK t =>
      (?t'. sym_steps_own (MAP (rename_push_label x y) p) env own 1 v = SymOK t' /\ rn_rel x y t t') \/
      (INDEX_OF (AsmLabel x) p = SOME t.sym_base.as_pc /\ t.sym_base.as_stack = [] /\
       !j. INDEX_OF (AsmLabel y) p = SOME j ==>
         ?t'. sym_steps_own (MAP (rename_push_label x y) p) env own 1 v = SymOK t' /\
               rn_rel x y (sym_with_pc j t) t')
  | r => sym_terminal r ==>
         sym_result_rel r (sym_steps_own (MAP (rename_push_label x y) p) env own 1 v)
Proof
  strip_tac >>
  `~sym_data_label p env x` by metis_tac[asm_static_wf_def, sym_data_label_def] >>
  `v.sym_base = u.sym_base /\ u.sym_base.as_stack = []` by fs[rn_rel_def] >>
  `!a b. rn_rel x y a b /\ ~sym_data_label p env x ==>
       res_rel x y (sym_codecopy_own p env own a) (sym_codecopy_own p env own b)`
    by metis_tac[codecopy_rel_own] >>
  drule rename_step_own_under >>
  disch_then (qspecl_then [`u`, `v`, `EL u.sym_base.as_pc p`] mp_tac) >>
  simp[sym_steps_own_one, EL_MAP] >>
  Cases_on `sym_step_own p env own (EL u.sym_base.as_pc p) u` >>
  simp[res_rel_def, sym_terminal_def, sym_result_rel_def, sym_obs_def, sym_with_pc_def]
  >- (rename1 `sym_step_own _ _ _ _ _ = SymOK t` >>
      `t.sym_base.as_stack = []` by (drule_all sym_step_own_base_stack >> simp[]) >>
      simp[]) >>
  strip_tac >> simp[sym_result_rel_def, sym_obs_def]
QED

Theorem own_rename_chunk_diagram:
  p = pre ++ AsmLabel x :: next :: third :: more /\ asm_static_wf p /\
  (next = AsmLabel y /\ y <> x \/ next = AsmPushLabel y /\ third = AsmOp "JUMP") /\
  q = MAP (rename_push_label x y) p /\ rn_rel x y u v ==>
  ?d. 0 < d /\
    (!k a. 0 < k /\ k < d /\ sym_steps_own p env own k u = SymOK a ==>
       EL a.sym_base.as_pc p <> AsmOp "MLOAD" /\
       EL a.sym_base.as_pc p <> AsmOp "MCOPY" /\
       EL a.sym_base.as_pc p <> AsmOp "SHA3") /\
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
          drule_all own_rename_redirect_window >>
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

Theorem asm_own_protected_rename_chunks:
  p = pre ++ AsmLabel x :: next :: third :: more /\ asm_static_wf p /\
  (next = AsmLabel y /\ y <> x \/ next = AsmPushLabel y /\ third = AsmOp "JUMP") /\
  q = MAP (rename_push_label x y) p ==>
  !u v. rn_rel x y u v ==>
    ?d. 0 < d /\
      (!k a. k < d /\ sym_steps_own p env own k u = SymOK a /\
           a.sym_base.as_pc < LENGTH p /\
           (EL a.sym_base.as_pc p = AsmOp "MLOAD" \/
            EL a.sym_base.as_pc p = AsmOp "MCOPY" \/
            EL a.sym_base.as_pc p = AsmOp "SHA3") ==>
         ?m b. sym_steps_own q env own m v = SymOK b /\
               b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p /\
               rn_rel x y a b) /\
      (!a. sym_steps_own p env own d u = SymOK a ==>
         ?m b. sym_steps_own q env own m v = SymOK b /\ rn_rel x y a b) /\
      (sym_terminal (sym_steps_own p env own d u) ==>
        ?m. sym_result_rel (sym_steps_own p env own d u) (sym_steps_own q env own m v))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >> strip_tac >>
  drule_all own_rename_chunk_diagram >>
  disch_then (qspecl_then [`own`, `env`] (qx_choose_then `d` strip_assume_tac)) >>
  qexists_tac `d` >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `k = 0` by (spose_not_then assume_tac >> `0 < k` by decide_tac >> metis_tac[]) >>
      `a = u` by fs[sym_steps_own_def] >>
      qpat_x_assum `a = u` SUBST_ALL_TAC >>
      drule_all own_rename_fetch >> strip_tac >>
      qexistsl_tac [`0`, `v`] >>
      qpat_assum `q = MAP _ p` (PURE_ONCE_REWRITE_TAC o single) >>
      simp_tac bool_ss [sym_steps_own_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >>
      qexistsl_tac [`1`, `b`] >> simp[]) >>
  strip_tac >> qexists_tac `1` >> metis_tac[]
QED
