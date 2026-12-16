Theory dftReadWindowFault
Ancestors readWindowTransport decodeAbortDefs venomInst venomState venomExecSemantics
  list rich_list arithmetic pred_set

Theorem read_window_anchored_assert_prefix:
  read_window_anchored bi k m /\ k < p /\ p <= m /\
  (EL p bi).inst_opcode = ASSERT ==>
  read_window_anchored bi k p
Proof
  simp[read_window_anchored_def] >>
  metis_tac[LESS_EQ_LESS_TRANS, LESS_EQ_TRANS]
QED

Theorem decode_read_step_ok:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  (!op. MEM op inst.inst_operands ==> eval_operand op ss = eval_operand op t) /\
  step_inst_base inst ss = OK ss' ==>
  ?t'. step_inst_base inst t = OK t'
Proof
  strip_tac >>
  irule (Q.INST [`inst'` |-> `inst`, `s` |-> `ss`, `s'` |-> `ss'`]
    read_window_paired_step_ok) >>
  simp[] >> conj_tac >- fs[] >>
  qexistsl_tac [`ss`, `ss'`] >>
  simp[] >> irule LIST_REL_refl >> simp[]
QED

Theorem read_window_uniform_faulting_prefix:
  (!v. ?p. read_window_anchored bi k p /\
           pure_decode_run (TAKE (p - k) (DROP (SUC k) bi)) (start v)) ==>
  ?m. read_window_anchored bi k m /\
      !v. pure_decode_run (TAKE (m - k) (DROP (SUC k) bi)) (start v)
Proof
  strip_tac >>
  qabbrev_tac `ends = {p | read_window_anchored bi k p}` >>
  `FINITE ends` by
    (irule SUBSET_FINITE >> qexists_tac `count (LENGTH bi)` >>
     simp[Abbr `ends`, SUBSET_DEF, read_window_anchored_def]) >>
  `ends <> {}` by
    (simp[Abbr `ends`, EXTENSION] >> metis_tac[]) >>
  `MAX_SET ends IN ends` by simp[MAX_SET_IN_SET] >>
  qexists_tac `MAX_SET ends` >> conj_tac >- fs[Abbr `ends`] >>
  gen_tac >> first_x_assum (qspec_then `v` strip_assume_tac) >>
  `p IN ends` by simp[Abbr `ends`] >>
  `p <= MAX_SET ends` by simp[MAX_SET_PROPERTY] >>
  `MAX_SET ends - k = (p - k) + (MAX_SET ends - p)` by
    (fs[read_window_anchored_def] >> decide_tac) >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  simp[TAKE_SUM, decodeAbortDefsTheory.pure_decode_run_append]
QED
