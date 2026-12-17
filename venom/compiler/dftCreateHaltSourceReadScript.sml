Theory dftCreateHaltSourceRead
Ancestors
  dftGasInvFlexibleTrace dftGasOracleDefs decodeAbortDefs
  venomExecSemantics venomInst venomState finite_map list arithmetic rich_list[qualified]

Triviality ev_decode_step:
  pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT] ==>
  ev_step orc p d fuel ctx i s = step_inst_base i s
Proof
  disch_tac >> drule decode_window_opcode_facts >> simp[Once ev_step_def]
QED

Triviality ev_decode_fault:
  decode_fault_at i s ==>
  ev_step orc p d fuel ctx i s = Abort Revert_abort (revert_state (set_returndata [] s))
Proof
  simp[decode_fault_at_def] >> strip_tac >>
  `ev_step orc p d fuel ctx i s = step_inst_base i s` by
    (irule ev_decode_step >> simp[]) >>
  simp[step_inst_base_opcode_eqs]
QED

Triviality ftrace_not_pure_decode:
  !xs s t. inv_ev_ftrace orc p d ctx xs s t ==> ~pure_decode_run xs s
Proof
  Induct >- simp[pure_decode_run_def] >>
  rpt gen_tac >> simp[Once inv_ev_ftrace_def, Once pure_decode_run_def] >>
  strip_tac >> conj_tac
  >- (strip_tac >> drule ev_decode_fault >> metis_tac[exec_result_distinct]) >>
  Cases_on `pure_decode_opcode h.inst_opcode \/ h.inst_opcode = ASSERT` >> gvs[] >>
  rpt strip_tac >>
  `ev_step orc p d fuel ctx h s = step_inst_base h s` by
    (irule ev_decode_step >> fs[]) >>
  gvs[] >> metis_tac[]
QED

Triviality ftrace_take:
  !xs s t. inv_ev_ftrace orc p d ctx xs s t ==>
    !n. ?v. inv_ev_ftrace orc p d ctx (TAKE n xs) s v
Proof
  metis_tac[TAKE_DROP, inv_ev_ftrace_append]
QED

Triviality ftrace_read_not_decode:
  MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
  step_inst_base i s = OK u /\
  inv_ev_ftrace orc p d ctx (i::xs) s t ==>
  !n. ~pure_decode_run (TAKE n xs) (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ (i::_) _ _`
    (strip_assume_tac o PURE_ONCE_REWRITE_RULE [inv_ev_ftrace_def]) >>
  rename1 `ev_step orc p d fuel ctx i s = OK v` >>
  `ev_step orc p d fuel ctx i s = step_inst_base i s` by
    (irule ev_decode_step >> fs[]) >>
  `v = u` by metis_tac[exec_result_11] >>
  gen_tac >> drule ftrace_take >> disch_then (qspec_then `n` strip_assume_tac) >>
  metis_tac[ftrace_not_pure_decode]
QED

Triviality anchored_slice_before_create:
  read_window_anchored (front ++ i::(between ++ c::back)) (LENGTH front) m /\
  MEM c.inst_opcode [CREATE; CREATE2] ==>
  TAKE (m - LENGTH front) (DROP (SUC (LENGTH front)) (front ++ i::(between ++ c::back))) =
  TAKE (m - LENGTH front) between
Proof
  strip_tac >>
  qabbrev_tac `j = SUC (LENGTH front) + LENGTH between` >>
  `EL j (front ++ i::(between ++ c::back)) = c` by
    (`j - LENGTH front = SUC (LENGTH between) /\ ~(j < LENGTH front)` by
       simp[Abbr `j`] >> simp[EL_APPEND_EQN, rich_listTheory.EL_CONS]) >>
  `m < j` by
    (CCONTR_TAC >>
     qpat_x_assum `read_window_anchored _ _ _`
       (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
     first_x_assum (qspec_then `j` mp_tac) >>
     `LENGTH front < j /\ j <= m` by simp[Abbr `j`] >>
     simp[pure_decode_opcode_def, operand_only_opcode_def] >> fs[]) >>
  `m - LENGTH front <= LENGTH between` by (fs[Abbr `j`] >> decide_tac) >>
  pure_rewrite_tac[rich_listTheory.DROP_SUC, rich_listTheory.DROP_LENGTH_APPEND] >>
  simp[TAKE_APPEND1]
QED

Theorem create_halt_source_read_not_decode:
  lookup_block sr.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = front ++ i::(between ++ c::back) /\
  sr.vs_inst_idx = LENGTH front /\
  MEM c.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d ctx (i::between) sr sc ==>
  ~decode_read_at fn i sr
Proof
  strip_tac >> strip_tac >>
  `get_instruction bb sr.vs_inst_idx = SOME i` by
    simp[get_instruction_def, EL_APPEND_EQN] >>
  drule_all decode_read_at_window >> disch_then (fn window =>
    qpat_x_assum `decode_read_at fn i sr`
      (strip_assume_tac o PURE_REWRITE_RULE [window])) >>
  drule_all decode_read_step_result >> strip_tac >>
  `update_var out w u = u` by simp[update_var_def] >>
  qpat_x_assum `!v. pure_decode_run _ _` (qspec_then `w` assume_tac) >>
  qpat_x_assum `bb.bb_instructions = _` SUBST_ALL_TAC >>
  drule_all ftrace_read_not_decode >>
  disch_then (qspec_then `m - LENGTH front` assume_tac) >>
  qpat_x_assum `sr.vs_inst_idx = _` SUBST_ALL_TAC >>
  qpat_x_assum `update_var out w u = u` SUBST_ALL_TAC >>
  drule_all anchored_slice_before_create >> disch_then SUBST_ALL_TAC >>
  metis_tac[]
QED
