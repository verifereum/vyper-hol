Theory asmOwnProtectedRename
Ancestors
  asmOwnProtectedRenameSite asmOwnProtectedWindow asmOwnMergeRename asmSpliceOwn
  asmSymSem asmWf asmSem asmIR list arithmetic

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
  disch_then (mp_tac o MATCH_MP own_rename_redirect_window_marked) >>
  disch_then (qx_choose_then `d` strip_assume_tac) >>
  qexists_tac `d` >> simp[] >> rpt strip_tac >>
  qpat_assum `!k a. k < d /\ _ ==> _` drule_all >>
  simp[asm_own_protected_mark_def]
QED

Theorem own_rename_fetch:
  rn_rel x y a b /\ a.sym_base.as_pc < LENGTH p /\
  (EL a.sym_base.as_pc p = AsmOp "MLOAD" \/
   EL a.sym_base.as_pc p = AsmOp "MCOPY" \/
   EL a.sym_base.as_pc p = AsmOp "SHA3") ==>
  b.sym_base.as_pc < LENGTH (MAP (rename_push_label x y) p) /\
  EL b.sym_base.as_pc (MAP (rename_push_label x y) p) = EL a.sym_base.as_pc p
Proof
  strip_tac >> irule own_rename_fetch_marked >>
  simp[asm_own_protected_mark_def] >> metis_tac[]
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
  disch_then (mp_tac o MATCH_MP own_rename_chunk_diagram_marked) >>
  disch_then (qx_choose_then `d` strip_assume_tac) >>
  qexists_tac `d` >> simp[] >> rpt strip_tac >>
  qpat_assum `!k a. 0 < k /\ _ ==> _` drule_all >>
  simp[asm_own_protected_mark_def]
QED

Theorem asm_own_protected_rename_chunks:
  p = pre ++ AsmLabel x :: next :: third :: more /\ asm_static_wf p /\
  (next = AsmLabel y /\ y <> x \/ next = AsmPushLabel y /\ third = AsmOp "JUMP") /\
  q = MAP (rename_push_label x y) p ==>
  !u v. rn_rel x y u v ==>
    ?d. 0 < d /\
      (!k a. k < d /\ sym_steps_own p env own k u = SymOK a /\
           a.sym_base.as_pc < LENGTH p /\
           asm_own_protected_mark (EL a.sym_base.as_pc p) ==>
         ?m b. sym_steps_own q env own m v = SymOK b /\
               b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p /\
               rn_rel x y a b) /\
      (!a. sym_steps_own p env own d u = SymOK a ==>
         ?m b. sym_steps_own q env own m v = SymOK b /\ rn_rel x y a b) /\
      (sym_terminal (sym_steps_own p env own d u) ==>
        ?m. sym_result_rel (sym_steps_own p env own d u) (sym_steps_own q env own m v))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >> strip_tac >>
  drule_all own_rename_chunk_diagram_marked >>
  disch_then (qspecl_then [`own`, `env`] (qx_choose_then `d` strip_assume_tac)) >>
  qexists_tac `d` >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `k = 0` by (spose_not_then assume_tac >> `0 < k` by decide_tac >> metis_tac[]) >>
      `a = u` by fs[sym_steps_own_def] >>
      qpat_x_assum `a = u` SUBST_ALL_TAC >>
      drule_all own_rename_fetch_marked >> strip_tac >>
      qexistsl_tac [`0`, `v`] >>
      qpat_assum `q = MAP _ p` (PURE_ONCE_REWRITE_TAC o single) >>
      simp_tac bool_ss [sym_steps_own_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >>
      qexistsl_tac [`1`, `b`] >> simp[]) >>
  strip_tac >> qexists_tac `1` >> metis_tac[]
QED
