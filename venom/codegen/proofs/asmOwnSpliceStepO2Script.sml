Theory asmOwnSpliceStepO2
Ancestors
  asmTableDest asmSymTable asmOwnSpliceStep asmOwnLabels asmSymPcOwn
  asmSplice asmSymPc asmSymSem asmSymOwnCode asmOptimizer asmSem asmIR list

Theorem asm_data_label_refs:
  MEM (AsmDataLabel l) p ==> MEM l (asm_label_refs p)
Proof
  simp[asm_label_refs_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  strip_tac >> first_assum (irule_at Any) >> simp[]
QED

Theorem sym_step_own_tbl_agrees:
  ~(inst = AsmOp "JUMP" /\ ?w stk. ss.sym_stack = Val w :: stk) ==>
  sym_step_own_tbl p env own inst ss = sym_step_own p env own inst ss
Proof
  Cases_on `inst = AsmOp "JUMP"` >>
  simp[sym_step_own_tbl_def] >> strip_tac >>
  simp[sym_step_own_eq, sym_step_def, sym_step_op_def] >>
  Cases_on `ss.sym_stack` >> simp[sym_jump_tbl_def] >>
  rename1 `ss.sym_stack = top :: stk` >>
  Cases_on `top` >> gvs[sym_jump_tbl_def]
QED

Theorem sym_step_own_tbl_invariant:
  MEM inst p /\ ss.sym_base.as_stack = [] /\
  sym_state_labels_in (asm_label_refs p) ss /\
  sym_step_own_tbl p env own inst ss = SymOK a ==>
  a.sym_base.as_stack = [] /\ sym_state_labels_in (asm_label_refs p) a
Proof
  strip_tac >>
  Cases_on `inst = AsmOp "JUMP" /\ ?w stk. ss.sym_stack = Val w :: stk`
  >- (gvs[sym_step_own_tbl_def, sym_jump_tbl_def, AllCaseEqs(),
          sym_state_labels_in_def, asm_state_component_equality] >>
      metis_tac[MEM]) >>
  `sym_step_own_tbl p env own inst ss = sym_step_own p env own inst ss`
    by (irule sym_step_own_tbl_agrees >> metis_tac[]) >>
  metis_tac[sym_step_own_base_stack, sym_step_own_labels_in]
QED

Theorem splice_table_dest[local]:
  asm_splice_ok pat repl /\
  (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pfx ++ pat ++ sfx))) /\
  sym_table_dest (pfx ++ pat ++ sfx) env w = SOME pc ==>
  (pc < LENGTH pfx \/ LENGTH pfx + LENGTH pat <= pc) /\
  sym_table_dest (pfx ++ repl ++ sfx) env w =
    SOME (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl) pc)
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `pfx ++ pat ++ sfx`, `q` |-> `pfx ++ repl ++ sfx`]
    sym_table_dest_same_slot) >>
  impl_tac >- metis_tac[splice_filter_data] >>
  strip_tac >- gvs[] >>
  rename1 `MEM (h,k,l) (data_label_slots _ _ _)` >>
  drule_then strip_assume_tac data_label_slots_mem_label >>
  `~MEM (AsmLabel l) pat` by
    (fs[MEM_FILTER] >> metis_tac[asm_data_label_refs, MEM_APPEND]) >>
  `pat <> [] /\ (!l. ~MEM (AsmLabel l) repl)` by fs[asm_splice_ok_def] >>
  `INDEX_OF (AsmLabel l) (pfx ++ pat ++ sfx) = SOME pc` by metis_tac[] >>
  mp_tac (Q.INST [`l` |-> `l`] splice_index_of_label) >> simp[]
QED

Theorem splice_inst_step_own_tbl_ok:
  asm_splice_ok pat repl /\
  (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pfx ++ pat ++ sfx))) /\
  sym_state_labels_in (asm_label_refs (pfx ++ pat ++ sfx)) ss /\
  (ss.sym_base.as_pc < LENGTH pfx \/
    LENGTH pfx + LENGTH pat <= ss.sym_base.as_pc) /\
  sym_step_own_tbl (pfx ++ pat ++ sfx) env own inst ss = SymOK a ==>
  (a.sym_base.as_pc <= LENGTH pfx \/
    LENGTH pfx + LENGTH pat <= a.sym_base.as_pc) /\
  sym_step_own_tbl (pfx ++ repl ++ sfx) env own inst
    (sym_with_pc (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl)
       ss.sym_base.as_pc) ss) =
    SymOK (sym_with_pc
      (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl) a.sym_base.as_pc) a)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `inst = AsmOp "JUMP" /\ ?w stk. ss.sym_stack = Val w :: stk`
  >- (gvs[sym_step_own_tbl_def, sym_jump_tbl_def, AllCaseEqs()] >>
      drule_all splice_table_dest >> strip_tac >>
      simp[sym_with_pc_def] >> decide_tac) >>
  `!q p. sym_step_own_tbl p env own inst (sym_with_pc q ss) =
          sym_step_own p env own inst (sym_with_pc q ss)`
    by (rpt gen_tac >> irule sym_step_own_tbl_agrees >>
        simp[sym_with_pc_def] >> metis_tac[]) >>
  `sym_step_own_tbl (pfx ++ pat ++ sfx) env own inst ss =
    sym_step_own (pfx ++ pat ++ sfx) env own inst ss`
    by (irule sym_step_own_tbl_agrees >> first_assum ACCEPT_TAC) >>
  fs[] >> mp_tac splice_inst_step_own_ok >> simp[]
QED

Theorem splice_inst_step_own_tbl_terminal:
  asm_splice_ok pat repl /\
  sym_terminal (sym_step_own_tbl (pfx ++ pat ++ sfx) env own inst ss) ==>
  sym_result_rel (sym_step_own_tbl (pfx ++ pat ++ sfx) env own inst ss)
    (sym_step_own_tbl (pfx ++ repl ++ sfx) env own inst (sym_with_pc q ss))
Proof
  strip_tac >>
  Cases_on `inst = AsmOp "JUMP" /\ ?w stk. ss.sym_stack = Val w :: stk`
  >- (gvs[sym_step_own_tbl_def, sym_jump_tbl_def] >>
      Cases_on `sym_table_dest (pfx ++ pat ++ sfx) env w` >> gvs[sym_terminal_def]) >>
  `sym_step_own_tbl (pfx ++ repl ++ sfx) env own inst (sym_with_pc q ss) =
     sym_step_own (pfx ++ repl ++ sfx) env own inst (sym_with_pc q ss)`
    by (irule sym_step_own_tbl_agrees >> simp[sym_with_pc_def] >> metis_tac[]) >>
  `sym_step_own_tbl (pfx ++ pat ++ sfx) env own inst ss =
    sym_step_own (pfx ++ pat ++ sfx) env own inst ss`
    by (irule sym_step_own_tbl_agrees >> first_assum ACCEPT_TAC) >>
  fs[] >> irule splice_inst_step_own_terminal >> simp[]
QED
