Theory decodeAbortBlock
Ancestors
  decodeAbortDefs venomInstructionLookup venomExecSemantics venomState venomInst
  list rich_list
  gasEvents[qualified]
Libs
  stepInstBaseLib

Triviality decode_window_step_block_observations:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  (pure_decode_opcode inst.inst_opcode \/ MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) /\
  step_inst_base inst s = OK u /\
  exec_block fuel ctx bb (u with vs_inst_idx := SUC s.vs_inst_idx) = Abort Revert_abort post /\
  post = revert_state (set_returndata []
    ((u with vs_inst_idx := SUC s.vs_inst_idx) with
       <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>)) /\
  (!owner. gas_events_block fuel ctx owner bb (u with vs_inst_idx := SUC s.vs_inst_idx) = []) ==>
  exec_block fuel ctx bb s = Abort Revert_abort post /\
  post = revert_state (set_returndata []
    (s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>)) /\
  !owner. gas_events_block fuel ctx owner bb s = []
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule read_window_opcode_facts >> strip_tac >>
  `step_inst fuel ctx inst s = OK u` by simp[step_inst_non_invoke] >>
  `u = s with vs_vars := u.vs_vars` by
    (mp_tac (Q.INST [`t` |-> `u`] decode_window_step_vars) >>
     qpat_assum `pure_decode_opcode _ \/ MEM _ _`
       (strip_assume_tac o REWRITE_RULE [MEM]) >> simp[]) >>
  conj_tac >- (once_rewrite_tac[exec_block_def] >> simp[]) >>
  conj_tac
  >- (qpat_assum `post = revert_state _` mp_tac >>
      qpat_assum `u = _` (pure_once_rewrite_tac o single) >>
      simp[venom_state_fupdcanon]) >>
  gen_tac >> drule_all gasEventsTheory.gas_events_block_nonterminator >>
  disch_then (qspec_then `owner` SUBST1_TAC) >>
  simp[gasEventsTheory.gas_events_step_def]
QED

Theorem pure_decode_run_block_observations:
  !suffix st.
    pure_decode_run suffix st /\
    (!i. i < LENGTH suffix /\
         (pure_decode_opcode (EL i suffix).inst_opcode \/
          (EL i suffix).inst_opcode = ASSERT \/
          ((EL i suffix).inst_opcode = NOP /\
           (EL i suffix).inst_operands = [] /\ (EL i suffix).inst_outputs = [])) ==>
         get_instruction bb (st.vs_inst_idx + i) = SOME (EL i suffix)) ==>
    ?post. exec_block fuel ctx bb st = Abort Revert_abort post /\
           post = revert_state (set_returndata []
             (st with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>)) /\
           !owner. gas_events_block fuel ctx owner bb st = []
Proof
  Induct >- simp[pure_decode_run_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `pure_decode_run (h::suffix) st`
    (DISJ_CASES_TAC o ONCE_REWRITE_RULE [pure_decode_run_def])
  >- (fs[decode_fault_at_def] >>
      `get_instruction bb st.vs_inst_idx = SOME h` by
        (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
      `step_inst fuel ctx h st = Abort Revert_abort (revert_state (set_returndata [] st))` by
        (simp[step_inst_non_invoke] >> with_opcode_clause simp) >>
      qexists_tac `revert_state (set_returndata [] st)` >>
      conj_tac >- (once_rewrite_tac[exec_block_def] >> simp[is_terminator_def]) >>
      conj_tac >- simp[revert_state_def, set_returndata_def, venom_state_fupdcanon,
                       venom_state_component_equality] >>
      gen_tac >> once_rewrite_tac[gasEventsTheory.gas_events_block_def] >>
      simp[gasEventsTheory.gas_events_step_def]) >>
  pop_assum (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  `get_instruction bb st.vs_inst_idx = SOME h` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  first_x_assum (qspec_then `s' with vs_inst_idx := SUC st.vs_inst_idx` mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >>
      first_x_assum (qspec_then `SUC i` mp_tac) >>
      simp[arithmeticTheory.ADD_CLAUSES]) >>
  disch_then (qx_choose_then `post` strip_assume_tac) >>
  qexists_tac `post` >>
  mp_tac (Q.INST [`s` |-> `st`, `u` |-> `s'`, `inst` |-> `h`]
    decode_window_step_block_observations) >> simp[] >>
  impl_tac >- (qpat_assum `pure_decode_opcode _ \/ _` strip_assume_tac >> simp[]) >>
  simp[]
QED

Theorem pure_decode_run_exec_block:
  !suffix st.
    pure_decode_run suffix st /\
    (!i. i < LENGTH suffix /\
         (pure_decode_opcode (EL i suffix).inst_opcode \/
          (EL i suffix).inst_opcode = ASSERT \/
          ((EL i suffix).inst_opcode = NOP /\
           (EL i suffix).inst_operands = [] /\ (EL i suffix).inst_outputs = [])) ==>
         get_instruction bb (st.vs_inst_idx + i) = SOME (EL i suffix)) ==>
    ?post. exec_block fuel ctx bb st = Abort Revert_abort post /\
           post = revert_state (set_returndata []
             (st with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>))
Proof
  metis_tac[pure_decode_run_block_observations]
QED

Theorem pure_decode_run_exec_block_empty:
  !suffix st.
    pure_decode_run suffix st /\
    (!i. i < LENGTH suffix /\
         (pure_decode_opcode (EL i suffix).inst_opcode \/
          (EL i suffix).inst_opcode = ASSERT \/
          ((EL i suffix).inst_opcode = NOP /\
           (EL i suffix).inst_operands = [] /\ (EL i suffix).inst_outputs = [])) ==>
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

Triviality decode_abort_suffix_block_observations:
  !suffix st.
    DROP st.vs_inst_idx bb.bb_instructions = suffix /\
    pure_decode_run suffix st ==>
    ?post. exec_block fuel ctx bb st = Abort Revert_abort post /\
           post = revert_state (set_returndata []
             (st with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>)) /\
           !owner. gas_events_block fuel ctx owner bb st = []
Proof
  rpt strip_tac >>
  irule pure_decode_run_block_observations >>
  qexists_tac `suffix` >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `DROP _ _ = suffix` (SUBST_ALL_TAC o SYM) >>
  fs[LENGTH_DROP, EL_DROP, get_instruction_def]
QED

Theorem decode_abort_suffix_exec_block:
  !suffix st.
    DROP st.vs_inst_idx bb.bb_instructions = suffix /\
    pure_decode_run suffix st ==>
    ?post. exec_block fuel ctx bb st = Abort Revert_abort post /\
           post = revert_state (set_returndata []
             (st with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>))
Proof
  metis_tac[decode_abort_suffix_block_observations]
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

Theorem decode_read_block_observations:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  step_inst_base inst s = OK u /\
  pure_decode_run suffix (u with vs_inst_idx := SUC s.vs_inst_idx) /\
  (!i. i < LENGTH suffix /\
       (pure_decode_opcode (EL i suffix).inst_opcode \/
        (EL i suffix).inst_opcode = ASSERT \/
        ((EL i suffix).inst_opcode = NOP /\
         (EL i suffix).inst_operands = [] /\ (EL i suffix).inst_outputs = [])) ==>
       get_instruction bb (SUC s.vs_inst_idx + i) = SOME (EL i suffix)) ==>
  ?post. exec_block fuel ctx bb s = Abort Revert_abort post /\
         post = revert_state (set_returndata []
           (s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>)) /\
         !owner. gas_events_block fuel ctx owner bb s = []
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`suffix`, `u with vs_inst_idx := SUC s.vs_inst_idx`]
    pure_decode_run_block_observations) >>
  impl_tac >- (simp[] >> rpt strip_tac >>
    once_rewrite_tac[arithmeticTheory.ADD_COMM] >>
    qpat_assum `!i. i < LENGTH suffix /\ _ ==> _` (irule o Q.SPEC `i`) >>
    simp[]) >>
  disch_then (qx_choose_then `post` strip_assume_tac) >>
  qexists_tac `post` >>
  mp_tac decode_window_step_block_observations >>
  qpat_assum `MEM inst.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >> simp[]
QED

Triviality replay_suffix_lookups:
  (!i inst. get_instruction bb i = SOME inst /\
     (pure_decode_opcode inst.inst_opcode \/
      MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
     get_instruction tb i = SOME inst) ==>
  !i. i < LENGTH (DROP k bb.bb_instructions) /\
      (pure_decode_opcode (EL i (DROP k bb.bb_instructions)).inst_opcode \/
       (EL i (DROP k bb.bb_instructions)).inst_opcode = ASSERT \/
       ((EL i (DROP k bb.bb_instructions)).inst_opcode = NOP /\
        (EL i (DROP k bb.bb_instructions)).inst_operands = [] /\ (EL i (DROP k bb.bb_instructions)).inst_outputs = [])) ==>
      get_instruction tb (k + i) = SOME (EL i (DROP k bb.bb_instructions))
Proof
  disch_tac >> gen_tac >> disch_tac >>
  `k + i < LENGTH bb.bb_instructions` by fs[LENGTH_DROP] >>
  `get_instruction bb (k + i) = SOME (EL i (DROP k bb.bb_instructions))` by
    (simp[get_instruction_def] >> once_rewrite_tac[arithmeticTheory.ADD_COMM] >>
     simp[EL_DROP, arithmeticTheory.ADD_COMM]) >>
  metis_tac[MEM]
QED

Theorem decode_abort_prefix_block_replay:
  decode_abort_prefix_at bb s /\
  (!i inst. get_instruction bb i = SOME inst /\
     (pure_decode_opcode inst.inst_opcode \/
      MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
     get_instruction tb i = SOME inst) ==>
  ?post. exec_block fuel ctx tb s = Abort Revert_abort post /\
         post = revert_state (set_returndata []
           (s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>)) /\
         !owner. gas_events_block fuel ctx owner tb s = []
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (qabbrev_tac `inst = EL s.vs_inst_idx bb.bb_instructions` >>
      `get_instruction bb s.vs_inst_idx = SOME inst` by simp[get_instruction_def, Abbr `inst`] >>
      `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by fs[Abbr `inst`] >>
      drule_all decode_read_suffix_at >>
      disch_then (qspecl_then [`fuel`, `ctx`] strip_assume_tac) >>
      `inst.inst_opcode <> INVOKE` by fs[MEM] >>
      `step_inst_base inst s = OK (update_var out w s)` by fs[step_inst_non_invoke] >>
      `get_instruction tb s.vs_inst_idx = SOME inst` by metis_tac[MEM] >>
      drule replay_suffix_lookups >> disch_then (qspec_then `SUC s.vs_inst_idx` assume_tac) >>
      qpat_assum `!v. pure_decode_run _ _` (qspec_then `w` assume_tac) >>
      irule decode_read_block_observations >>
      qexistsl_tac [`inst`, `DROP (SUC s.vs_inst_idx) bb.bb_instructions`,
        `update_var out w s`] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s` by
    (qpat_assum `decode_abort_prefix_at bb s`
       (mp_tac o REWRITE_RULE [decode_abort_prefix_at_def]) >>
     qpat_assum `~(s.vs_inst_idx < LENGTH bb.bb_instructions /\ _)`
       (fn th => REWRITE_TAC [th])) >>
  irule pure_decode_run_block_observations >>
  qexists_tac `DROP s.vs_inst_idx bb.bb_instructions` >>
  conj_tac >- (drule replay_suffix_lookups >> disch_then (qspec_then `s.vs_inst_idx` mp_tac) >>
    metis_tac[arithmeticTheory.ADD_COMM]) >>
  first_assum ACCEPT_TAC
QED

Theorem decode_read_exec_block:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_read_at fn inst s ==>
  ?post. exec_block fuel ctx bb s = Abort Revert_abort post /\
         post = revert_state (set_returndata []
           (s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>))
Proof
  strip_tac >>
  `decode_abort_prefix_at bb s` by metis_tac[decode_read_at_def, optionTheory.SOME_11] >>
  mp_tac (Q.INST [`tb` |-> `bb`] decode_abort_prefix_block_replay) >>
  simp[] >> metis_tac[]
QED

Theorem decode_abort_prefix_exec_block:
  decode_abort_prefix_at bb s ==>
  ?t. exec_block fuel ctx bb s = Abort Revert_abort t
Proof
  mp_tac (Q.INST [`tb` |-> `bb`] decode_abort_prefix_block_replay) >>
  simp[] >> metis_tac[]
QED

Theorem decode_abort_prefix_exec_block_empty:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_abort_prefix_at bb s ==>
  ?post. exec_block fuel ctx bb s = Abort Revert_abort post /\
         post.vs_returndata = []
Proof
  strip_tac >>
  mp_tac (Q.INST [`tb` |-> `bb`] decode_abort_prefix_block_replay) >>
  simp[] >> disch_then (qx_choose_then `post` strip_assume_tac) >>
  qexists_tac `post` >> simp[] >>
  qpat_x_assum `post = _` (once_rewrite_tac o single) >>
  simp[revert_state_def, set_returndata_def]
QED

Theorem decode_abort_block_observations:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_abort_prefix_at bb s ==>
  ?post. exec_block fuel C bb s = Abort Revert_abort post /\
    post.vs_returndata = [] /\ post.vs_requests = s.vs_requests /\
    !owner. gas_events_block fuel C owner bb s = []
Proof
  strip_tac >>
  mp_tac (Q.INST [`tb` |-> `bb`, `ctx` |-> `C`] decode_abort_prefix_block_replay) >>
  simp[] >> disch_then (qx_choose_then `post` strip_assume_tac) >>
  qexists_tac `post` >> simp[] >>
  qpat_x_assum `post = _` (once_rewrite_tac o single) >>
  simp[revert_state_def, set_returndata_def]
QED
