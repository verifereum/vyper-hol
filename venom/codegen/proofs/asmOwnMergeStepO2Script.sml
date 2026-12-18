Theory asmOwnMergeStepO2
Ancestors
  asmOwnMergeStep asmOwnSpliceStepO2 asmTableDest asmSymTable
  asmOptMergeJumpdests asmSymPcOwn asmSymOwnCode asmSymSem asmSem
  asmOptimizer asmIR list rich_list

Theorem rename_sym_table_dest[local]:
  sym_table_dest (MAP (rename_push_label x y) p) env w = sym_table_dest p env w
Proof
  mp_tac (Q.INST [`q` |-> `MAP (rename_push_label x y) p`]
    sym_table_dest_same_slot) >>
  simp[rename_filter_data] >> metis_tac[index_of_label_rename]
QED

Theorem rename_step_own_tbl_word_jump[local]:
  rn_rel x y ss ss' /\ ss.sym_stack = Val w :: stk ==>
  res_rel x y (sym_step_own_tbl p env own (AsmOp "JUMP") ss)
    (sym_step_own_tbl (MAP (rename_push_label x y) p) env own (AsmOp "JUMP") ss')
Proof
  strip_tac >> fs[rn_rel_def, LIST_REL_CONS1, sv_rel_val] >>
  simp[sym_step_own_tbl_def, sym_jump_tbl_def, rename_sym_table_dest] >>
  Cases_on `sym_table_dest p env w` >>
  simp[res_rel_def, rn_rel_def] >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem sym_step_own_tbl_base_stack:
  ss.sym_base.as_stack = [] /\ sym_step_own_tbl p env own inst ss = SymOK t ==>
  t.sym_base.as_stack = []
Proof
  strip_tac >>
  Cases_on `inst = AsmOp "JUMP" /\ ?w stk. ss.sym_stack = Val w :: stk`
  >- gvs[sym_step_own_tbl_def, sym_jump_tbl_def, AllCaseEqs()] >>
  metis_tac[sym_step_own_tbl_agrees, sym_step_own_base_stack]
QED

Theorem rename_step_own_tbl_under:
  (∀ss ss'. rn_rel x y ss ss' ∧ ¬sym_data_label p env x ⇒
     res_rel x y (sym_codecopy_own p env own ss)
                 (sym_codecopy_own p env own ss')) ⇒
  ∀ss ss' inst.
  rn_rel x y ss ss' ∧ ¬sym_data_label p env x ⇒
  case sym_step_own_tbl p env own inst ss of
    SymOK t =>
      (∃t'. sym_step_own_tbl (MAP (rename_push_label x y) p) env own
              (rename_push_label x y inst) ss' = SymOK t' ∧
            rn_rel x y t t') ∨
      (INDEX_OF (AsmLabel x) p = SOME t.sym_base.as_pc ∧
       ∀j. INDEX_OF (AsmLabel y) p = SOME j ⇒
         ∃t'. sym_step_own_tbl (MAP (rename_push_label x y) p) env own
                (rename_push_label x y inst) ss' = SymOK t' ∧
              rn_rel x y (t with sym_base := t.sym_base with as_pc := j) t')
  | r => res_rel x y r
           (sym_step_own_tbl (MAP (rename_push_label x y) p) env own
             (rename_push_label x y inst) ss')
Proof
  rpt strip_tac >>
  Cases_on `inst = AsmOp "JUMP" /\ ?w stk. ss.sym_stack = Val w :: stk`
  >- (gvs[rename_push_label_def] >>
      mp_tac (Q.INST [`p` |-> `p`, `env` |-> `env`, `own` |-> `own`]
        rename_step_own_tbl_word_jump) >>
      simp[] >>
      Cases_on `sym_step_own_tbl p env own (AsmOp "JUMP") ss` >>
      simp[res_rel_def]) >>
  `~(rename_push_label x y inst = AsmOp "JUMP" /\
      ?w stk. ss'.sym_stack = Val w :: stk)`
    by (strip_tac >> fs[rename_push_label_facts, rn_rel_def, LIST_REL_CONS2] >>
        gvs[sv_rel_def]) >>
  `sym_step_own_tbl p env own inst ss = sym_step_own p env own inst ss /\
   sym_step_own_tbl (MAP (rename_push_label x y) p) env own (rename_push_label x y inst) ss' =
   sym_step_own (MAP (rename_push_label x y) p) env own (rename_push_label x y inst) ss'`
    by (conj_tac >> irule sym_step_own_tbl_agrees >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[] >>
  mp_tac rename_step_own_under >> asm_rewrite_tac[] >>
  disch_then (qspecl_then [`ss`, `ss'`, `inst`] mp_tac) >> simp[]
QED
