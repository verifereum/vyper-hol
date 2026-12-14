(* A splice chunk may end at a selected memory fetch, but may not skip one. *)
Theory asmOwnProtectedWindow
Ancestors
  asmOptOwnPeephole asmSymOwnStraightPc asmSpliceOwn asmSplice asmSymPc
  asmSpliceWithinOwn asmSpliceWithin asmSymSemWithin asmSymSem asmSem asmWf asmOptimizer symbolResolve arithmetic list

Definition asm_own_protected_window_def:
  asm_own_protected_window pre pat repl post <=>
    let p = pre ++ pat ++ post in
    let q = pre ++ repl ++ post in
    let L = LENGTH pre in
    let shift = \u. sym_with_pc
      (splice_pc L (LENGTH pat) (LENGTH repl) u.sym_base.as_pc) u in
      asm_splice_ok pat repl /\ asm_static_wf p /\
      (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs p)) /\
      !env own u.
        u.sym_base.as_pc = L /\ u.sym_base.as_stack = [] /\
        sym_state_labels_in (asm_label_refs p) u ==>
        ?d. 0 < d /\
            (!i a. i < d /\ sym_steps_own p env own i u = SymOK a /\
                   a.sym_base.as_pc < LENGTH p ==>
                   EL a.sym_base.as_pc p <> AsmOp "MLOAD" /\
                   EL a.sym_base.as_pc p <> AsmOp "MCOPY" /\
                   EL a.sym_base.as_pc p <> AsmOp "SHA3") /\
            (!a. sym_steps_own p env own d u = SymOK a ==>
                 (a.sym_base.as_pc <= L \/ L + LENGTH pat <= a.sym_base.as_pc) /\
                 ?e. sym_steps_own q env own e (shift u) = SymOK (shift a)) /\
            (sym_terminal (sym_steps_own p env own d u) ==>
             ?e. sym_result_rel (sym_steps_own p env own d u)
                   (sym_steps_own q env own e (shift u)))
End

(* Existing exact window outcomes suffice once the common cut excludes reads. *)
Theorem asm_own_protected_window_from_results:
  asm_splice_ok pat repl /\ asm_static_wf (pre ++ pat ++ post) /\
  (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pre ++ pat ++ post))) /\
  0 < d /\
  (!env own u i a.
     u.sym_base.as_pc = LENGTH pre /\ u.sym_base.as_stack = [] /\
     sym_state_labels_in (asm_label_refs (pre ++ pat ++ post)) u /\ i < d /\
     sym_steps_own (pre ++ pat ++ post) env own i u = SymOK a /\
     a.sym_base.as_pc < LENGTH (pre ++ pat ++ post) ==>
     EL a.sym_base.as_pc (pre ++ pat ++ post) <> AsmOp "MLOAD" /\
     EL a.sym_base.as_pc (pre ++ pat ++ post) <> AsmOp "MCOPY" /\
     EL a.sym_base.as_pc (pre ++ pat ++ post) <> AsmOp "SHA3") /\
  (!env own u. u.sym_base.as_pc = LENGTH pre /\ u.sym_base.as_stack = [] /\
     sym_state_labels_in (asm_label_refs (pre ++ pat ++ post)) u ==>
     own_window_results pre pat repl post env own u d e) ==>
  asm_own_protected_window pre pat repl post
Proof
  BETA_TAC >> strip_tac >> simp[asm_own_protected_window_def] >>
  rpt gen_tac >> strip_tac >> qexists_tac `d` >> simp[] >>
  conj_tac
  >- (qpat_x_assum `!env own u i a. _`
        (qspecl_then [`env`, `own`, `u`] mp_tac) >> simp[]) >>
  `sym_with_pc (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl)
                 (LENGTH pre)) u = u` by
    (simp[splice_pc_def, sym_with_pc_def] >>
     qpat_x_assum `u.sym_base.as_pc = LENGTH pre` (fn th => simp[GSYM th])) >>
  simp[] >>
  qpat_assum `!env own u. _ ==> _` (qspecl_then [`env`,`own`,`u`] mp_tac) >>
  simp[] >> strip_tac >>
  conj_tac
  >- (gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
      simp[] >> qexists_tac `e` >> simp[]) >>
  strip_tac >> qexists_tac `e` >> simp[]
QED

(* A final branch is allowed: no proper prefix executes it. *)
Theorem own_straight_prefix_unmarked_until:
  u.sym_base.as_pc = LENGTH pre /\ d <= LENGTH chunk /\ i < d /\
  sym_steps_own (pre ++ chunk ++ post) env own i u = SymOK a /\
  (!k. k < d ==>
    ~Mark (EL k chunk) /\
    (SUC k < d ==>
      EL k chunk <> AsmOp "JUMP" /\ EL k chunk <> AsmOp "JUMPI")) ==>
  ~Mark (EL a.sym_base.as_pc (pre ++ chunk ++ post))
Proof
  strip_tac >>
  `a.sym_base.as_pc = u.sym_base.as_pc + i` by
    (irule own_straight_steps_pc >> goal_assum (drule_at Any) >>
     qx_gen_tac `j` >> strip_tac >>
     `SUC j < d /\ j < LENGTH chunk` by decide_tac >>
     first_x_assum (qspec_then `j` mp_tac) >> simp[EL_APPEND_EQN]) >>
  `i < LENGTH chunk` by decide_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[EL_APPEND_EQN]
QED

Theorem own_straight_prefix_unmarked:
  u.sym_base.as_pc = LENGTH pre /\ i < LENGTH chunk /\
  sym_steps_own (pre ++ chunk ++ post) env own i u = SymOK a /\
  (!k. k < LENGTH chunk ==>
    ~Mark (EL k chunk) /\
    (SUC k < LENGTH chunk ==>
      EL k chunk <> AsmOp "JUMP" /\ EL k chunk <> AsmOp "JUMPI")) ==>
  ~Mark (EL a.sym_base.as_pc (pre ++ chunk ++ post))
Proof
  strip_tac >>
  mp_tac (Q.INST [`d` |-> `LENGTH (chunk:asm_inst list)`]
    own_straight_prefix_unmarked_until) >> simp[]
QED

Theorem asm_own_protected_window_from_plain:
  asm_splice_ok pat repl /\ asm_static_wf (pre ++ pat ++ post) /\
  (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pre ++ pat ++ post))) /\
  (!env own u. u.sym_base.as_pc = LENGTH pre /\ u.sym_base.as_stack = [] ==>
     ?d e. 0 < d /\ own_window_results pre pat repl post env own u d e /\
       sym_prefix_all (sym_steps_own (pre ++ pat ++ post) env own)
         (\i stk. asm_plain_inst i) (\i. F) (pre ++ pat ++ post) d u) ==>
  asm_own_protected_window pre pat repl post
Proof
  strip_tac >> simp[asm_own_protected_window_def] >> rpt gen_tac >> strip_tac >>
  qpat_assum `!env own u. _ ==> _` (qspecl_then [`env`, `own`, `u`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choosel_then [`d`, `e`] (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `d` >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `sym_prefix_all _ _ _ _ _ _` (mp_tac o BETA_RULE) >>
      disch_then (qspecl_then [`i`, `a`] mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >>
      simp[asm_plain_inst_def] >> metis_tac[]) >>
  `sym_with_pc (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl)
                 (LENGTH pre)) u = u` by
    (simp[splice_pc_def, sym_with_pc_def] >>
     qpat_assum `u.sym_base.as_pc = LENGTH pre`
       (PURE_ONCE_REWRITE_TAC o single o SYM) >> simp[]) >>
  simp[] >> conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_assum `!a. sym_steps_own _ _ _ d u = SymOK a ==> _` drule >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      conj_tac >- simp[ADD_COMM] >>
      qexists_tac `e` >> first_assum ACCEPT_TAC) >>
  strip_tac >> qexists_tac `e` >> metis_tac[]
QED

Theorem asm_own_protected_plain_window:
  asm_splice_ok pat repl /\ asm_static_wf (pre ++ pat ++ post) /\
  (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pre ++ pat ++ post))) /\
  own_plain_window pre pat repl post ==>
  asm_own_protected_window pre pat repl post
Proof
  strip_tac >> match_mp_tac asm_own_protected_window_from_plain >> simp[] >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `own_plain_window _ _ _ _` (qspecl_then [`env`, `own`, `u`] mp_tac o BETA_RULE) >>
  simp[] >> disch_then (qx_choosel_then [`d`, `e`] strip_assume_tac) >>
  qexistsl_tac [`d`, `e`] >> simp[] >> first_assum ACCEPT_TAC
QED
