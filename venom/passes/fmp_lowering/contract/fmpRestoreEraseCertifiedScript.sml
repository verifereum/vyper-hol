Theory fmpRestoreEraseCertified
Ancestors
  fmpRestoreErase fmpRestoreEraseProps fmpReclaimDefs fmpAliasDefs
  venomInst livenessDefs indexedLists list

Theorem fmp_erased_restore_certified:
  erase_dalloca_restores infos fn = strip_dalloca_restores fn /\
  block_idx < LENGTH fn.fn_blocks /\
  ins_idx < LENGTH (EL block_idx fn.fn_blocks).bb_instructions /\
  (EL ins_idx (EL block_idx fn.fn_blocks).bb_instructions).inst_opcode = SETFMP ==>
  MEM (block_idx,ins_idx) (certified_dalloca_restores infos fn)
Proof
  rpt strip_tac >>
  qabbrev_tac `bb = EL block_idx fn.fn_blocks` >>
  qabbrev_tac `i = EL ins_idx bb.bb_instructions` >>
  CCONTR_TAC >>
  `!b. MEM b (strip_dalloca_restores fn).fn_blocks ==>
       ~MEM i b.bb_instructions` by
    (simp[strip_dalloca_restores_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
     metis_tac[]) >>
  `?b. MEM b (erase_dalloca_restores infos fn).fn_blocks /\
       MEM i b.bb_instructions` suffices_by metis_tac[] >>
  qpat_x_assum `erase_dalloca_restores _ _ = _` kall_tac >>
  simp[erase_dalloca_restores_def] >>
  Cases_on `certified_dalloca_restores infos fn = []`
  >- (simp[] >> qexists_tac `bb` >> simp[Abbr `bb`, Abbr `i`, EL_MEM]) >>
  simp[MEM_MAPi, MEM_FLAT, PULL_EXISTS] >>
  map_every qexists_tac [`block_idx`, `ins_idx`] >>
  simp[Abbr `bb`, Abbr `i`]
QED

Theorem fmp_certified_restore_point:
  MEM (block_idx,ins_idx) (certified_dalloca_restores infos fn) ==>
  ?bb inst v env states.
    block_idx < LENGTH fn.fn_blocks /\
    bb = EL block_idx fn.fn_blocks /\
    ins_idx < LENGTH bb.bb_instructions /\
    inst = EL ins_idx bb.bb_instructions /\
    inst.inst_opcode = SETFMP /\ inst.inst_outputs = [] /\
    inst.inst_operands = [Var v] /\
    fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
    fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
    fmp_restore_point_ok infos (strip_dalloca_restores fn)
      (liveness_analyze (strip_dalloca_restores fn)) env states bb.bb_label
      (fmp_erased_index bb.bb_instructions ins_idx)
      (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) v
Proof
  Cases_on `EVERY ($~ o (\i. i.inst_opcode = SETFMP)) (fn_insts fn)`
  >- simp[certified_dalloca_restores_def] >>
  Cases_on `fmp_base_analyze (fn_insts (strip_dalloca_restores fn))` >>
  Cases_on `fmp_reclaim_states infos (strip_dalloca_restores fn)` >>
  simp[certified_dalloca_restores_def, LET_THM, MEM_FLAT, MEM_MAPi, PULL_EXISTS] >>
  rpt strip_tac >>
  qmatch_asmsub_abbrev_tac `if i.inst_opcode = SETFMP /\ i.inst_outputs = [] then _ else _` >>
  Cases_on `i.inst_opcode = SETFMP /\ i.inst_outputs = []` >> fs[] >>
  Cases_on `i.inst_operands` >> fs[] >>
  Cases_on `t` >> Cases_on `h` >> gvs[] >>
  gvs[COND_RAND, COND_RATOR] >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  gvs[markerTheory.Abbrev_def] >> metis_tac[]
QED
