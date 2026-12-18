Theory asmSpliceOwnO2
Ancestors
  asmSymTable asmSplice asmSpliceSimulation asmOwnSpliceStepO2
  asmSymPc asmSymSem asmOptimizer asmIR asmWf asmSem finalizerContract list

Theorem asm_splice_static_wf_tbl:
  asm_splice_ok pat repl /\
  (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pfx ++ pat ++ sfx))) /\
  asm_static_wf_tbl (pfx ++ pat ++ sfx) ==>
  asm_static_wf_tbl (pfx ++ repl ++ sfx) /\
  FILTER is_data_inst (pfx ++ repl ++ sfx) =
    FILTER is_data_inst (pfx ++ pat ++ sfx)
Proof
  pure_rewrite_tac[asm_static_wf_tbl_def] >> strip_tac >>
  `!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pfx ++ repl ++ sfx))`
    by metis_tac[splice_label_refs_subset] >>
  `FILTER is_data_inst (pfx ++ repl ++ sfx) =
    FILTER is_data_inst (pfx ++ pat ++ sfx)` by metis_tac[splice_filter_data] >>
  `!l. MEM (AsmDataLabel l) (pfx ++ repl ++ sfx) ==>
    MEM (AsmDataLabel l) (pfx ++ pat ++ sfx)`
    by metis_tac[splice_data_label_mem] >>
  `asm_labels_unique (pfx ++ repl ++ sfx)`
    by (mp_tac labels_unique_splice >> fs[asm_splice_ok_def]) >>
  `asm_data_at_end (pfx ++ repl ++ sfx) /\
    (!i. i < LENGTH (pfx ++ repl ++ sfx) /\ is_data_inst (EL i (pfx ++ repl ++ sfx)) ==>
      ?j l. j <= i /\ EL j (pfx ++ repl ++ sfx) = AsmDataHeader l)`
    by (mp_tac data_discipline_splice >> fs[asm_splice_ok_def]) >>
  `asm_encoding_wf (pfx ++ repl ++ sfx)` by
    (mp_tac encoding_wf_splice >> asm_rewrite_tac[]) >>
  `(!l. MEM (AsmLabel l) (pfx ++ repl ++ sfx) ==>
       ~MEM (AsmDataHeader l) (pfx ++ repl ++ sfx)) /\
    (!l. MEM l (asm_label_refs (pfx ++ repl ++ sfx)) ==>
       MEM (AsmLabel l) (pfx ++ repl ++ sfx) \/
       MEM (AsmDataHeader l) (pfx ++ repl ++ sfx))` by
    (mp_tac splice_label_membership >> asm_rewrite_tac[]) >>
  simp[] >> simp[MEM_APPEND] >> metis_tac[asm_data_label_refs, MEM_APPEND]
QED

Theorem asm_splice_window_refines_own_tbl:
  asm_splice_ok pat repl /\
  (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pfx ++ pat ++ sfx))) /\
  (asm_static_wf_tbl (pfx ++ pat ++ sfx) ==>
   !env own ss. ss.sym_base.as_pc = LENGTH pfx /\ ss.sym_base.as_stack = [] ==>
    ?j j'. 0 < j /\
      (!a. sym_steps_own_tbl (pfx ++ pat ++ sfx) env own j ss = SymOK a ==>
        (a.sym_base.as_pc <= LENGTH pfx \/
         LENGTH pfx + LENGTH pat <= a.sym_base.as_pc) /\
        sym_steps_own_tbl (pfx ++ repl ++ sfx) env own j' ss = SymOK (sym_with_pc
          (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl) a.sym_base.as_pc) a)) /\
      (sym_terminal (sym_steps_own_tbl (pfx ++ pat ++ sfx) env own j ss) ==>
        sym_result_rel (sym_steps_own_tbl (pfx ++ pat ++ sfx) env own j ss)
          (sym_steps_own_tbl (pfx ++ repl ++ sfx) env own j' ss))) ==>
  asm_refines_own_tbl (pfx ++ pat ++ sfx) (pfx ++ repl ++ sfx)
Proof
  strip_tac >> simp[asm_refines_own_tbl_def] >> strip_tac >>
  mp_tac asm_splice_static_wf_tbl >> asm_rewrite_tac[] >> strip_tac >>
  asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST
    [`srcStep` |-> `sym_step_own_tbl (pfx ++ pat ++ sfx) env own`,
     `dstStep` |-> `sym_step_own_tbl (pfx ++ repl ++ sfx) env own`,
     `srcSteps` |-> `sym_steps_own_tbl (pfx ++ pat ++ sfx) env own`,
     `dstSteps` |-> `sym_steps_own_tbl (pfx ++ repl ++ sfx) env own`,
     `srcRun` |-> `sym_run_own_tbl (pfx ++ pat ++ sfx) env own`,
     `dstRun` |-> `sym_run_own_tbl (pfx ++ repl ++ sfx) env own`,
     `state_inv` |-> `\ss. ss.sym_base.as_stack = [] /\
       sym_state_labels_in (asm_label_refs (pfx ++ pat ++ sfx)) ss`]
    asm_splice_window_refines_by_steps)) >>
  impl_tac
  >- (asm_rewrite_tac[sym_steps_own_tbl_def] >> rpt conj_tac
      >- (rpt gen_tac >> strip_tac >>
          mp_tac (Q.INST [`p` |-> `pfx ++ pat ++ sfx`] sym_step_own_tbl_invariant) >>
          asm_rewrite_tac[])
      >- (rpt gen_tac >> strip_tac >> irule splice_inst_step_own_tbl_ok >>
          simp[] >> goal_assum (drule_at Any) >> simp[])
      >- (rpt strip_tac >> irule splice_inst_step_own_tbl_terminal >> simp[])
      >- (rpt strip_tac >>
          qpat_x_assum `asm_static_wf_tbl _ ==> _` mp_tac >>
          impl_tac >- asm_rewrite_tac[] >>
          disch_then irule >> asm_rewrite_tac[])
      >> (rpt gen_tac >> simp[Once sym_run_own_tbl_def, sym_init_def,
            sym_state_labels_in_def, MEM_MAP])) >>
  simp[]
QED

Theorem asm_refines_own_tbl_refl:
  asm_refines_own_tbl p p
Proof
  rw[asm_refines_own_tbl_def] >> metis_tac[sym_result_rel_refl]
QED

Theorem asm_refines_own_tbl_trans:
  asm_refines_own_tbl p1 p2 /\ asm_refines_own_tbl p2 p3 ==>
  asm_refines_own_tbl p1 p3
Proof
  rw[asm_refines_own_tbl_def] >> gvs[] >>
  first_x_assum drule >> strip_tac >>
  drule sym_result_rel_terminal >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  metis_tac[sym_result_rel_trans]
QED
