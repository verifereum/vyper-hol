Theory o2ScfgOpcodeChain
Ancestors
  o2ScfgDjumpSccpRow o2ScfgDjumpAbsence o1FnScheduleDecomp
  venomPassSchedule venomInst venomExecProofs unitShapeDefs list rich_list arithmetic

Theorem o2_fn_chain_opcode_absence:
  !k j rp supply forms observations op.
    fn_chain rp o2_fn_passes supply forms observations /\
    j <= k /\ k <= LENGTH o2_fn_passes /\
    (op = ALLOCA ==> 37 <= j /\ k <= 55) /\ MEM op [MEMTOP; DJMP; ALLOCA] /\
    EVERY (\i. i.inst_opcode <> op) (fn_insts (EL j forms)) ==>
    EVERY (\i. i.inst_opcode <> op) (fn_insts (EL k forms))
Proof
  Induct >- simp[] >>
  rpt gen_tac >> strip_tac >> Cases_on `j = SUC k`
  >- fs[] >>
  `j <= k /\ k < LENGTH o2_fn_passes` by decide_tac >>
  `EVERY (\i. i.inst_opcode <> op) (fn_insts (EL k forms))` by
    (first_x_assum (qspecl_then [`j`, `rp`, `supply`, `forms`, `observations`, `op`] mp_tac) >>
     simp[] >> Cases_on `op = ALLOCA` >> fs[] >> decide_tac) >>
  `MEM (EL k o2_fn_passes) o2_fn_passes` by simp[EL_MEM] >>
  `op = ALLOCA ==> MEM (EL k o2_fn_passes) (TAKE 18 (DROP 37 o2_fn_passes))` by
    (strip_tac >> fs[] >> simp[MEM_EL] >> qexists_tac `k - 37` >>
     simp[LENGTH_TAKE_EQ,LENGTH_DROP,EL_TAKE,EL_DROP] >>
     `k - 37 + 37 = k` by decide_tac >> simp[] >> decide_tac) >>
  drule fn_chain_step >> disch_then (qspec_then `k` mp_tac) >> simp[] >>
  strip_tac >> drule_all o2_fn_pass_preserves_opcode_absence >> simp[]
QED

Theorem o2_fn_chain_linear_djmp_inv:
  fn_chain rp o2_fn_passes supply forms observations /\
  EVERY (\i. i.inst_opcode <> DJMP) (fn_insts (EL 0 forms)) ==>
  scfg_djmp_inv flag (EL 40 forms)
Proof
  strip_tac >>
  `40 <= LENGTH o2_fn_passes` by EVAL_TAC >>
  `EVERY (\i. i.inst_opcode <> DJMP) (fn_insts (EL 40 forms))` by
    (drule o2_fn_chain_opcode_absence >>
     disch_then (qspecl_then [`40`, `0`, `DJMP`] mp_tac) >> simp[]) >>
  irule scfg_djmp_inv_of_no_djmp >>
  fs[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  metis_tac[LAST_MEM]
QED
