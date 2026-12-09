Theory ptrDisciplineUnstopped
Ancestors
  decodeReachabilityTrial decodeAbortDefs ptrDiscipline frameAllocationOwnership
  unitShapeDefs venomInst venomExecProofs rich_list list

Theorem ptr_discipline_unstopped_fn_ptr_ok:
  ptr_discipline_unstopped lo ctx vs ==> ?P. EVERY (fn_ptr_ok P) ctx.ctx_functions
Proof
  rw[ptr_discipline_unstopped_def] >> qexists_tac `P` >>
  fs[EVERY_MEM]
QED

Theorem ptr_discipline_unstopped_of_no_prefix:
  ptr_discipline lo ctx vs /\
  (!stk PG G tn fn inst s. frame_reachable vs ctx stk PG G tn fn inst s ==>
     ~unique_decode_prefix fn s) ==>
  ptr_discipline_unstopped lo ctx vs
Proof
  strip_tac >>
  qpat_assum `ptr_discipline _ _ _`
    (strip_assume_tac o REWRITE_RULE [ptr_discipline_def]) >>
  simp[ptr_discipline_unstopped_def] >>
  qexists_tac `P` >> simp[] >>
  metis_tac[ptr_discipline_outside_prefix]
QED

Theorem pure_decode_run_has_assert[local]:
  !insts s. pure_decode_run insts s ==>
    EXISTS (\i. i.inst_opcode = ASSERT) insts
Proof
  Induct >> simp[Once pure_decode_run_def, decode_fault_at_def] >>
  metis_tac[]
QED

Theorem unique_decode_prefix_has_assert:
  unique_decode_prefix fn s ==> EXISTS (\i. i.inst_opcode = ASSERT) (fn_insts fn)
Proof
  simp[unique_decode_prefix_def, in_decode_abort_prefix_def] >>
  rpt strip_tac >>
  drule lookup_block_MEM >> strip_tac >>
  `EXISTS (\i. i.inst_opcode = ASSERT) bb.bb_instructions` suffices_by
    (simp[EXISTS_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  qpat_x_assum `decode_abort_prefix_at _ _` mp_tac >>
  simp[decode_abort_prefix_at_def] >> IF_CASES_TAC >> simp[]
  >- (strip_tac >>
      qpat_x_assum `read_window_anchored _ _ _` mp_tac >>
      simp[read_window_anchored_def, EXISTS_MEM] >> strip_tac >>
      rename1 `(EL m bb.bb_instructions).inst_opcode = ASSERT` >>
      qexists_tac `EL m bb.bb_instructions` >> simp[EL_MEM]) >>
  strip_tac >> drule pure_decode_run_has_assert >>
  simp[EXISTS_MEM] >> metis_tac[MEM_DROP_IMP]
QED

Theorem no_assert_no_decode_stop:
  EVERY (\i. i.inst_opcode <> ASSERT) (fn_insts fn) ==>
  !G tn s. ~decode_stop G tn fn s
Proof
  rpt strip_tac >>
  drule decode_stop_unique_prefix >>
  disch_then (mp_tac o MATCH_MP unique_decode_prefix_has_assert) >>
  fs[EVERY_MEM, EXISTS_MEM] >> metis_tac[]
QED

Theorem ptr_discipline_unstopped_no_assert:
  ptr_discipline lo ctx vs /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> ASSERT) (fn_insts fn))
    ctx.ctx_functions ==>
  ptr_discipline_unstopped lo ctx vs
Proof
  strip_tac >> irule ptr_discipline_unstopped_of_no_prefix >>
  simp[] >> rpt strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  drule unique_decode_prefix_has_assert >>
  fs[EVERY_MEM, EXISTS_MEM] >> metis_tac[]
QED
