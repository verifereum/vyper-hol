(* Run simulation with fixed own-code bytes. *)
Theory asmOwnMergeRun
Ancestors
  asmOwnMergeSimulation asmOwnSpliceSimulation asmOptMergeJumpdests
  asmSymPcOwn asmSymOwnCode asmSymSem asmOptimizer asmWf asmSem list

Theorem rename_run_own_under:
  !p i x y env own.
  asm_static_wf p /\ INDEX_OF (AsmLabel x) p = SOME i /\
  (!ss ss' inst.
    rn_rel x y ss ss' /\ ~sym_data_label p env x ==>
    case sym_step_own p env own inst ss of
      SymOK t =>
        (?t'. sym_step_own (MAP (rename_push_label x y) p) env own
                (rename_push_label x y inst) ss' = SymOK t' /\
              rn_rel x y t t') \/
        (INDEX_OF (AsmLabel x) p = SOME t.sym_base.as_pc /\
         !j. INDEX_OF (AsmLabel y) p = SOME j ==>
           ?t'. sym_step_own (MAP (rename_push_label x y) p) env own
                  (rename_push_label x y inst) ss' = SymOK t' /\
                rn_rel x y (t with sym_base := t.sym_base with as_pc := j) t')
    | r => res_rel x y r
             (sym_step_own (MAP (rename_push_label x y) p) env own
               (rename_push_label x y inst) ss')) /\
  (!t fuel. t.sym_base.as_pc = i /\ t.sym_base.as_stack = [] /\
            sym_terminal (sym_run_own p env own fuel t) ==>
            ?j fuel2. INDEX_OF (AsmLabel y) p = SOME j /\ fuel2 < fuel /\
              sym_run_own p env own fuel t =
              sym_run_own p env own fuel2
                (t with sym_base := t.sym_base with as_pc := j)) ==>
  !fuel ss ss'.
    rn_rel x y ss ss' /\ sym_terminal (sym_run_own p env own fuel ss) ==>
    ?fuel'. sym_result_rel (sym_run_own p env own fuel ss)
              (sym_run_own (MAP (rename_push_label x y) p) env own fuel' ss')
Proof
  rpt gen_tac >> strip_tac >>
  `~sym_data_label p env x`
    by (fs[asm_static_wf_def, sym_data_label_def] >>
        metis_tac[INDEX_OF_eq_NONE, optionTheory.NOT_SOME_NONE]) >>
  mp_tac (Q.INST [`srcStep` |-> `sym_step_own p env own`,
    `srcRun` |-> `sym_run_own p env own`,
    `dstStep` |-> `sym_step_own (MAP (rename_push_label x y) p) env own`,
    `dstRun` |-> `sym_run_own (MAP (rename_push_label x y) p) env own`]
    rename_run_by_steps) >>
  simp[sym_run_own_splice_equations] >>
  impl_tac >- metis_tac[sym_step_own_base_stack] >> simp[]
QED
