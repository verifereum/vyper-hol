(* Source-only redirect windows with fixed own-code bytes. *)
Theory asmOwnMergeSkip
Ancestors
  asmOwnMergeSimulation asmOwnSpliceSimulation asmSymPcOwn asmSymOwnCode
  asmSymSem asmSem asmIR list

Theorem rename_skip_own:
  p = pre ++ AsmLabel x :: next :: sfx /\ asm_labels_unique p /\
  (next = AsmLabel y /\ y <> x \/
   next = AsmPushLabel y /\ ?more. sfx = AsmOp "JUMP" :: more) /\
  t.sym_base.as_pc = LENGTH pre /\ t.sym_base.as_stack = [] /\
  sym_terminal (sym_run_own p env own fuel t) ==>
  ?j fuel2. INDEX_OF (AsmLabel y) p = SOME j /\ fuel2 < fuel /\
    sym_run_own p env own fuel t =
    sym_run_own p env own fuel2
      (t with sym_base := t.sym_base with as_pc := j)
Proof
  disch_tac >>
  mp_tac (Q.INST [`srcStep` |-> `sym_step_own p env own`,
    `srcRun` |-> `sym_run_own p env own`] rename_skip_by_steps) >>
  asm_rewrite_tac[sym_run_own_splice_equations] >>
  impl_tac >- simp[sym_step_own_eq] >> simp[]
QED
