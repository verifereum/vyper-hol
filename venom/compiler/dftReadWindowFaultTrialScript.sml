Theory dftReadWindowFaultTrial
Ancestors decodeAbortDefs venomInst venomState venomExecSemantics
  list rich_list arithmetic pred_set

Theorem read_window_anchored_assert_prefix:
  read_window_anchored bi k m /\ k < p /\ p <= m /\
  (EL p bi).inst_opcode = ASSERT ==>
  read_window_anchored bi k p
Proof
  simp[read_window_anchored_def] >>
  metis_tac[LESS_EQ_LESS_TRANS, LESS_EQ_TRANS]
QED

Theorem pure_decode_run_assert_prefix:
  !is s. pure_decode_run is s ==>
  ?i. i < LENGTH is /\ (EL i is).inst_opcode = ASSERT /\
      pure_decode_run (TAKE (SUC i) is) s
Proof
  Induct >> simp[pure_decode_run_def] >>
  rpt gen_tac >> strip_tac
  >- (qexists_tac `0` >> simp[pure_decode_run_def] >>
      fs[decode_fault_at_def]) >>
  first_x_assum (drule_then strip_assume_tac) >>
  qexists_tac `SUC i` >> simp[pure_decode_run_def] >>
  metis_tac[]
QED

Theorem read_window_faulting_assert_prefix:
  read_window_anchored bi k m /\
  pure_decode_run (TAKE (m - k) (DROP (SUC k) bi)) s ==>
  ?p. k < p /\ p <= m /\ read_window_anchored bi k p /\
      pure_decode_run (TAKE (p - k) (DROP (SUC k) bi)) s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule pure_decode_run_assert_prefix >> strip_tac >>
  `i < m - k /\ i < LENGTH (DROP (SUC k) bi)` by
    gvs[LENGTH_TAKE_EQ, MIN_DEF, AllCaseEqs()] >>
  qabbrev_tac `p = SUC k + i` >>
  `k < p /\ p <= m /\ SUC i = p - k` by fs[Abbr `p`] >>
  `(EL p bi).inst_opcode = ASSERT` by
    fs[EL_TAKE, EL_DROP, Abbr `p`, ADD_COMM] >>
  `SUC i <= m - k` by decide_tac >>
  `pure_decode_run (TAKE (p - k) (DROP (SUC k) bi)) s` by
    metis_tac[TAKE_TAKE_T] >>
  qexists_tac `p` >> simp[] >>
  metis_tac[read_window_anchored_assert_prefix]
QED

Theorem decode_read_step_ok:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  (!op. MEM op inst.inst_operands ==> eval_operand op ss = eval_operand op t) /\
  step_inst_base inst ss = OK ss' ==>
  ?t'. step_inst_base inst t = OK t'
Proof
  simp[] >> strip_tac >>
  gvs[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >>
  metis_tac[]
QED

Triviality pure_decode_run_append:
  !xs s. pure_decode_run xs s ==> !ys. pure_decode_run (xs ++ ys) s
Proof
  Induct >> simp[pure_decode_run_def] >> metis_tac[]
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
  simp[TAKE_SUM, pure_decode_run_append]
QED
