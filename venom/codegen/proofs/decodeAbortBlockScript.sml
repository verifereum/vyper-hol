Theory decodeAbortBlock
Ancestors
  decodeAbortDefs venomInstructionLookup venomExecSemantics venomState venomInst
  list rich_list
  gasEvents[qualified]
Libs
  stepInstBaseLib

Theorem pure_decode_run_exec_block:
  !suffix st.
    pure_decode_run suffix st /\
    (!i. i < LENGTH suffix /\
         (pure_decode_opcode (EL i suffix).inst_opcode \/
          (EL i suffix).inst_opcode = ASSERT) ==>
         get_instruction bb (st.vs_inst_idx + i) = SOME (EL i suffix)) ==>
    ?post. exec_block fuel ctx bb st = Abort Revert_abort post /\
           post = revert_state (set_returndata []
             (st with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>))
Proof
  Induct >- simp[pure_decode_run_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `pure_decode_run (h::suffix) st`
    (DISJ_CASES_TAC o ONCE_REWRITE_RULE [pure_decode_run_def])
  >- (fs[decode_fault_at_def] >>
      `get_instruction bb st.vs_inst_idx = SOME h` by
        (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
      once_rewrite_tac[exec_block_def] >>
      simp[step_inst_non_invoke] >> with_opcode_clause simp >>
      simp[revert_state_def, set_returndata_def, venom_state_fupdcanon,
           venom_state_component_equality]) >>
  pop_assum (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  `h.inst_opcode <> INVOKE /\ ~is_terminator h.inst_opcode` by
    gvs[pure_decode_opcode_def, operand_only_opcode_def, is_terminator_def] >>
  `get_instruction bb st.vs_inst_idx = SOME h` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `s' = st with vs_vars := s'.vs_vars` by metis_tac[decode_window_step_vars] >>
  once_rewrite_tac[exec_block_def] >> simp[step_inst_non_invoke] >>
  first_x_assum (qspec_then `s' with vs_inst_idx := SUC st.vs_inst_idx` mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >>
      first_x_assum (qspec_then `SUC i` mp_tac) >>
      simp[arithmeticTheory.ADD_CLAUSES]) >>
  disch_then (qx_choose_then `post` strip_assume_tac) >>
  qexists_tac `post` >> simp[] >>
  qpat_assum `post = revert_state _` mp_tac >>
  qpat_assum `s' = _` (pure_once_rewrite_tac o single) >>
  simp[venom_state_fupdcanon]
QED

Theorem pure_decode_run_exec_block_empty:
  !suffix st.
    pure_decode_run suffix st /\
    (!i. i < LENGTH suffix /\
         (pure_decode_opcode (EL i suffix).inst_opcode \/
          (EL i suffix).inst_opcode = ASSERT) ==>
         get_instruction bb (st.vs_inst_idx + i) = SOME (EL i suffix)) ==>
    ?post. exec_block fuel ctx bb st = Abort Revert_abort post /\
           post.vs_returndata = []
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`suffix`, `st`] pure_decode_run_exec_block) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    metis_tac[arithmeticTheory.ADD_COMM])) >>
  disch_then (qx_choose_then `post` strip_assume_tac) >>
  qexists_tac `post` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `post = _` (once_rewrite_tac o single) >>
  simp[revert_state_def, set_returndata_def]
QED

Theorem decode_abort_suffix_exec_block:
  !suffix st.
    DROP st.vs_inst_idx bb.bb_instructions = suffix /\
    pure_decode_run suffix st ==>
    ?post. exec_block fuel ctx bb st = Abort Revert_abort post /\
           post = revert_state (set_returndata []
             (st with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>))
Proof
  rpt strip_tac >>
  irule pure_decode_run_exec_block >>
  qexists_tac `suffix` >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `DROP _ _ = suffix` (SUBST_ALL_TAC o SYM) >>
  fs[LENGTH_DROP, EL_DROP, get_instruction_def]
QED

Theorem decode_read_step_result:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  inst.inst_outputs = [out] /\ step_inst_base inst s = OK t ==>
  ?w. t = update_var out w s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> gvs[] >>
  with_opcode_clause gvs >> gvs[exec_read1_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality decode_read_suffix_at:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ decode_abort_prefix_at bb s ==>
  ?out w.
    inst.inst_outputs = [out] /\
    step_inst fuel ctx inst s = OK (update_var out w s) /\
    !v. pure_decode_run (DROP (SUC s.vs_inst_idx) bb.bb_instructions)
      (update_var out v s with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  rw[get_instruction_def, decode_abort_prefix_at_def] >> gvs[] >>
  rename1 `step_inst_base (EL s.vs_inst_idx bb.bb_instructions) s = OK post` >>
  mp_tac (Q.INST [`inst` |-> `EL s.vs_inst_idx bb.bb_instructions`,
    `t` |-> `post`] decode_read_step_result) >> simp[] >>
  disch_then (qx_choose_then `w` assume_tac) >> qexists_tac `w` >>
  gvs[step_inst_non_invoke] >> qx_gen_tac `v` >>
  `pure_decode_run (TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
     (update_var out v s with vs_inst_idx := SUC s.vs_inst_idx)` by
      gvs[update_var_def, finite_mapTheory.FUPDATE_EQ] >>
  metis_tac[pure_decode_take_prefix]
QED

Theorem decode_read_suffix:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_read_at fn inst s ==>
  ?out w.
    inst.inst_outputs = [out] /\
    step_inst fuel ctx inst s = OK (update_var out w s) /\
    !v. pure_decode_run (DROP (SUC s.vs_inst_idx) bb.bb_instructions)
      (update_var out v s with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  pure_rewrite_tac[decode_read_at_def] >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME inst /\ decode_abort_prefix_at bb s` by
    metis_tac[optionTheory.SOME_11] >>
  pop_assum strip_assume_tac >>
  drule_all decode_read_suffix_at >>
  disch_then (qspecl_then [`fuel`, `ctx`] ACCEPT_TAC)
QED

Theorem nonok_step_not_decode_read:
  (!t. step_inst fuel ctx inst s <> OK t) ==> ~decode_read_at fn inst s
Proof
  rpt strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[decode_read_at_def] >>
  drule_all decode_read_suffix >>
  disch_then (qspecl_then [`fuel`, `ctx`] strip_assume_tac) >>
  metis_tac[]
QED

Triviality exec_block_after_decode_read:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  ~is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst s = OK (update_var out value s) /\
  pure_decode_run (DROP (SUC s.vs_inst_idx) bb.bb_instructions)
    (update_var out value s with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?post. exec_block fuel ctx bb s = Abort Revert_abort post /\
         post = revert_state (set_returndata []
           (s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>))
Proof
  strip_tac >>
  qpat_x_assum `pure_decode_run _ _` mp_tac >>
  disch_then (mp_tac o MATCH_MP
    (SIMP_RULE (srw_ss()) [] (Q.SPECL [`DROP (SUC s.vs_inst_idx) bb.bb_instructions`,
      `update_var out value s with vs_inst_idx := SUC s.vs_inst_idx`]
      decode_abort_suffix_exec_block))) >>
  disch_then (qx_choose_then `post` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `post` >> conj_tac
  >- (once_rewrite_tac[exec_block_def] >> simp[]) >>
  `update_var out value s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|> =
   s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>` by
    simp[update_var_def, venom_state_component_equality] >>
  metis_tac[]
QED

Theorem decode_read_exec_block:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_read_at fn inst s ==>
  ?post. exec_block fuel ctx bb s = Abort Revert_abort post /\
         post = revert_state (set_returndata []
           (s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>))
Proof
  strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by gvs[decode_read_at_def] >>
  `~is_terminator inst.inst_opcode` by fs[decode_read_at_def, is_terminator_def] >>
  drule_all decode_read_suffix >>
  disch_then (qspecl_then [`fuel`, `ctx`] strip_assume_tac) >>
  metis_tac[exec_block_after_decode_read]
QED

Triviality decode_abort_prefix_exec_block_at:
  decode_abort_prefix_at bb s ==>
  ?post. exec_block fuel ctx bb s = Abort Revert_abort post /\
         post = revert_state (set_returndata []
           (s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>))
Proof
  strip_tac >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions /\
            MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (qabbrev_tac `inst = EL s.vs_inst_idx bb.bb_instructions` >>
      `get_instruction bb s.vs_inst_idx = SOME inst` by simp[get_instruction_def, Abbr `inst`] >>
      `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by fs[Abbr `inst`] >>
      `~is_terminator inst.inst_opcode` by gvs[is_terminator_def] >>
      drule_all decode_read_suffix_at >>
      disch_then (qspecl_then [`fuel`, `ctx`] strip_assume_tac) >>
      metis_tac[exec_block_after_decode_read]) >>
  fs[decode_abort_prefix_at_def] >>
  metis_tac[decode_abort_suffix_exec_block]
QED

Theorem decode_abort_prefix_exec_block:
  decode_abort_prefix_at bb s ==>
  ?t. exec_block fuel ctx bb s = Abort Revert_abort t
Proof
  metis_tac[decode_abort_prefix_exec_block_at]
QED

Theorem decode_abort_prefix_exec_block_empty:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_abort_prefix_at bb s ==>
  ?post. exec_block fuel ctx bb s = Abort Revert_abort post /\
         post.vs_returndata = []
Proof
  strip_tac >> drule decode_abort_prefix_exec_block_at >>
  disch_then (qspecl_then [`fuel`, `ctx`] (qx_choose_then `post` strip_assume_tac)) >>
  qexists_tac `post` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `post = _` (once_rewrite_tac o single) >>
  simp[revert_state_def, set_returndata_def]
QED

Theorem pure_decode_suffix_no_gas_events:
  !suffix s. DROP s.vs_inst_idx bb.bb_instructions = suffix /\
    pure_decode_run suffix s ==> gas_events_block fuel C owner bb s = []
Proof
  Induct >- simp[decodeAbortDefsTheory.pure_decode_run_def] >>
  rpt strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (CCONTR_TAC >> fs[listTheory.DROP_LENGTH_TOO_LONG, arithmeticTheory.NOT_LESS]) >>
  `get_instruction bb s.vs_inst_idx = SOME h /\
    DROP (SUC s.vs_inst_idx) bb.bb_instructions = suffix` by
    gvs[get_instruction_def, rich_listTheory.DROP_CONS_EL] >>
  CONV_TAC (LHS_CONV (REWR_CONV gasEventsTheory.gas_events_block_def)) >> simp[] >>
  qpat_x_assum `pure_decode_run _ _` mp_tac >>
  simp[Once decodeAbortDefsTheory.pure_decode_run_def] >> strip_tac
  >- gvs[decodeAbortDefsTheory.decode_fault_at_def, gasEventsTheory.gas_events_step_def, step_inst_non_invoke,
         step_inst_base_opcode_eqs] >>
  `h.inst_opcode <> INVOKE /\ h.inst_opcode <> GAS` by
    fs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def] >>
  simp[gasEventsTheory.gas_events_step_def, step_inst_non_invoke] >> metis_tac[]
QED

Theorem decode_abort_block_observations:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_abort_prefix_at bb s ==>
  ?post. exec_block fuel C bb s = Abort Revert_abort post /\
    post.vs_returndata = [] /\ post.vs_requests = s.vs_requests /\
    !owner. gas_events_block fuel C owner bb s = []
Proof
  strip_tac >> drule decode_abort_prefix_exec_block_at >>
  disch_then (qspecl_then [`fuel`, `C`] (qx_choose_then `post` strip_assume_tac)) >>
  qexists_tac `post` >>
  `post.vs_returndata = [] /\ post.vs_requests = s.vs_requests` by
    (qpat_assum `post = revert_state _` (once_rewrite_tac o single) >>
     simp[revert_state_def, set_returndata_def]) >>
  simp[] >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions /\
            MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (qabbrev_tac `inst = EL s.vs_inst_idx bb.bb_instructions` >>
      `get_instruction bb s.vs_inst_idx = SOME inst` by
        simp[get_instruction_def, Abbr `inst`] >>
      `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by fs[Abbr `inst`] >>
      drule_all decode_read_suffix_at >>
      disch_then (qspecl_then [`fuel`, `C`] strip_assume_tac) >>
      `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE`
        by gvs[is_terminator_def] >>
      gen_tac >> drule_all gasEventsTheory.gas_events_block_nonterminator >>
      disch_then (qspec_then `owner` SUBST1_TAC) >>
      simp[gasEventsTheory.gas_events_step_def] >>
      irule pure_decode_suffix_no_gas_events >> simp[] >>
      first_x_assum (qspec_then `w` mp_tac) >> simp[]) >>
  `pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s` by
    gvs[decode_abort_prefix_at_def] >>
  metis_tac[pure_decode_suffix_no_gas_events]
QED
