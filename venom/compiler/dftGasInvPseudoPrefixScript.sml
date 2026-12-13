Theory dftGasInvPseudoPrefix
Ancestors
  dftGasInvSSAProbe dftGasInvPrefixRun dftIndexedExec
  dftGasOracleDefs venomExecSemantics venomInst list

Theorem inv_pseudo_step:
  is_pseudo x.inst_opcode ==>
  ev_step orc p d f ctx x s = step_inst fuel ctx x s
Proof
  Cases_on `x.inst_opcode` >> simp[is_pseudo_def] >>
  simp[Once ev_step_def, Once step_inst_def]
QED

Theorem inv_pseudo_prefix_fold:
  !xs before s t.
    bb.bb_instructions = before ++ xs ++ after /\
    EVERY (\i. is_pseudo i.inst_opcode) xs /\
    s.vs_inst_idx = LENGTH before /\
    inv_ev_prefix orc p d ctx bb (LENGTH xs) s t ==>
    FOLDR (dft_exec_cons fuel ctx) OK xs s = OK t
Proof
  Induct >> simp[] >>
  rpt strip_tac >> fs[inv_ev_prefix_suc] >>
  `inst = h` by
    (gvs[get_instruction_def] >>
     qpat_x_assum `_ = inst` mp_tac >>
     simp[EL_APPEND_EQN]) >>
  `step_inst fuel ctx h s = OK u` by metis_tac[inv_pseudo_step] >>
  gvs[] >> simp[dft_exec_cons_def] >>
  first_x_assum irule >> simp[]
QED

Theorem inv_pseudo_prefix_drop:
  bb.bb_instructions = pseudos ++ normal /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  k <= LENGTH pseudos /\
  inv_ev_prefix orc p d ctx bb (LENGTH pseudos - k)
    (u with vs_inst_idx := k) t ==>
  FOLDR (dft_exec_cons fuel ctx) OK (DROP k pseudos)
    (u with vs_inst_idx := k) = OK t
Proof
  strip_tac >> irule inv_pseudo_prefix_fold >>
  conj_tac >- metis_tac[TAKE_DROP, EVERY_APPEND] >>
  simp[LENGTH_DROP] >> goal_assum (drule_at Any) >>
  qexistsl_tac [`normal`, `TAKE k pseudos`] >>
  simp[LENGTH_TAKE] >> metis_tac[TAKE_DROP, APPEND_ASSOC]
QED
