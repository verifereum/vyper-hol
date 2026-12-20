(* Terminal fixed-step symbolic execution, uniformly in the own-code mode. *)
Theory codegenSymbolicTerminalOwn
Ancestors
  codegenSymRel codegenSymO2Mode o2UnitShapeDefs asmSymTable
  asmSymSem finalizerContract finalizerContractOwn arithmetic

Triviality terminal_table_steps_run:
  !n ss.
    sym_terminal (sym_steps_own_tbl p env own n ss) ==>
    sym_run_own_tbl p env own n ss = sym_steps_own_tbl p env own n ss
Proof
  Induct
  >- simp[sym_steps_own_tbl_def, sym_terminal_def] >>
  rpt gen_tac >> once_rewrite_tac[sym_steps_own_tbl_def, sym_run_own_tbl_def] >>
  simp[] >> IF_CASES_TAC >> simp[] >> BasicProvers.CASE_TAC >> simp[]
QED

Theorem sym_steps_mode_terminal_disciplined_at:
  !sh allow_own prog env own n as.
    (if sh = ShapeO2 then asm_static_wf_tbl prog else asm_static_wf prog) /\
    (sh = ShapeO2 ==> allow_own) /\
    sym_terminal (sym_steps_mode_at sh allow_own prog env own n (sym_init as)) ==>
    if sh = ShapeO2 then label_disciplined_own_tbl env own prog as
    else if allow_own then label_disciplined_own env own prog as
    else label_disciplined env prog as
Proof
  Cases_on `sh`
  >- (simp[] >> rpt gen_tac >> strip_tac >>
      drule sym_steps_mode_terminal_run >>
      disch_then (qspec_then `0` mp_tac) >>
      Cases_on `allow_own` >> simp[] >> strip_tac >>
      metis_tac[Q.INST [`tbl` |-> `F`] sym_terminal_own_disciplined_mode
                |> SIMP_RULE bool_ss [], sym_terminal_disciplined]) >>
  simp[sym_steps_mode_at_def] >> rpt strip_tac >>
  drule terminal_table_steps_run >> strip_tac >>
  irule (SIMP_RULE bool_ss []
    (Q.INST [`tbl` |-> `T`] sym_terminal_own_disciplined_mode)) >>
  simp[] >> qexists_tac `n` >> simp[]
QED

Theorem sym_steps_mode_terminal_disciplined:
  !allow_own prog env own n as.
    asm_static_wf prog /\
    sym_terminal (sym_steps_mode allow_own prog env own n (sym_init as)) ==>
    if allow_own then label_disciplined_own env own prog as
    else label_disciplined env prog as
Proof
  ACCEPT_TAC (SIMP_RULE (srw_ss ()) []
    (Q.SPEC `ShapeO1` sym_steps_mode_terminal_disciplined_at))
QED
