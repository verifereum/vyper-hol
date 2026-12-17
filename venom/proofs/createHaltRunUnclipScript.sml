Theory createHaltRunUnclip
Ancestors
  createHaltRun createHaltRunPin createHaltDefs requestCutOracleReplay instIdxIndep
  o1PassContract unitMemInv contextCodegenRel dftGasInvCreateCrossing dftGasOracleDefs
  loweringBudgetFrameOracleTransport loweringBudgetNonconsumingOracleTransport
  venomExecSemantics venomExecProofs venomInstProofs1 venomInst venomState
  venomWf venomEffects oracleExecProps vfmConstants extCallOracle venomCallOracleDefs
  arithmetic finite_map list rich_list pred_set words

Overload unclip_state[local] = ``\n s. s with vs_outcomes := TAKE n s.vs_outcomes``
Overload pinned[local] =
  ``\M j RQ SZ fn i st. M fn i st /\
    (st.vs_inst_idx = j ==>
       st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ)``

Triviality eval_operand_outcomes_only[simp]:
  eval_operand op (s with vs_outcomes := os) = eval_operand op s
Proof
  simp[operand_outcomes_update]
QED

Triviality clip_ok_full:
  step_inst_base i (unclip_state n s) = OK v ==>
  step_inst_base i s = OK (v with vs_outcomes := v.vs_outcomes ++ DROP n s.vs_outcomes)
Proof
  strip_tac >>
  `s with vs_outcomes := s.vs_outcomes = s` by simp[venom_state_component_equality] >>
  mp_tac (Q.INST [`inst` |-> `i`, `s` |-> `unclip_state n s`, `r` |-> `OK v`,
                  `tail` |-> `DROP n s.vs_outcomes`] step_inst_base_success_outcome_suffix) >>
  simp[venom_state_fupdcanon, exec_result_map_def, TAKE_DROP]
QED

Theorem clip_create_ok_back:
  (i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2) /\
  step_inst_base i (s with vs_outcomes := TAKE n s.vs_outcomes) = OK v ==>
  ?m u. n = SUC m /\ step_inst_base i s = OK u /\
        v = u with vs_outcomes := TAKE m u.vs_outcomes
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> drule clip_ok_full >> strip_tac >>
  namedCases_on `n` ["", "m"]
  >- gvs[step_inst_base_opcode_eqs, AllCaseEqs(), exec_create_def] >>
  drule_all halt_create_clip_ok >> disch_then (qspec_then `m` mp_tac) >>
  simp[]
QED

Theorem clip_plain_ok_back:
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2 /\
  step_inst_base i (s with vs_outcomes := TAKE n s.vs_outcomes) = OK v ==>
  ?u. step_inst_base i s = OK u /\ v = u with vs_outcomes := TAKE n u.vs_outcomes
Proof
  strip_tac >> drule clip_ok_full >> strip_tac >>
  drule_all halt_plain_clip_ok >> disch_then (qspec_then `n` mp_tac) >> simp[]
QED

Theorem clip_assert_back:
  MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  (!e. step_inst_base i (s with vs_outcomes := TAKE n s.vs_outcomes) <> Error e) ==>
  !e. step_inst_base i s <> Error e
Proof
  simp[MEM] >> rpt strip_tac >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs()]
QED

Theorem lowered_mem_fact_outcomes:
  lowered_mem_fact eom C fn i (st with vs_outcomes := os) = lowered_mem_fact eom C fn i st
Proof
  simp[lowered_mem_fact_def, lowered_mem_ok_def, in_revert_forward_def,
       inst_mem_ranges_def, decode_read_at_outcomes_update,
       read_ranges_outcomes_update, write_ranges_outcomes_update]
QED

Triviality clip_terminal_abort_back:
  MEM i.inst_opcode [CREATE; CREATE2] /\
  step_inst_base i (unclip_state n s) = Abort ExHalt_abort u /\
  eval_operand (EL 2 i.inst_operands) s = SOME SZ /\
  (w2n SZ > 2 * max_code_size \/ s.vs_call_ctx.cc_static \/ s.vs_outcomes = []) ==>
  ?v. step_inst_base i s = Abort ExHalt_abort v
Proof
  simp[MEM] >> rpt strip_tac >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs(), exec_create_abort_iff,
      eval_operands_outcomes_update, eval_operands_def] >>
  simp[exec_create_abort_iff] >> metis_tac[]
QED

Overload full_stop_possible[local] =
  ``\SZ RQ s. w2n SZ > 2 * max_code_size \/ s.vs_call_ctx.cc_static \/
          LENGTH s.vs_outcomes <= LENGTH RQ - LENGTH s.vs_requests``

Overload create_at[local] = ``\i. MEM i.inst_opcode [CREATE; CREATE2]``

Triviality clip_success_budget:
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\ ~is_terminator i.inst_opcode /\
  step_inst_base i s = OK u /\ full_stop_possible SZ RQ s ==>
  full_stop_possible SZ RQ (next_inst u)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all step_inst_base_preserves_all >> strip_tac >>
  Cases_on `create_at i`
  >- (`ev_step orc p d 0 C i s = OK u` by fs[ev_step_def, MEM] >>
      drule_all inv_ev_create_request_step >> strip_tac >>
      qpat_x_assum `full_stop_possible SZ RQ s` (mp_tac o BETA_RULE) >>
      simp[next_inst_def, LENGTH_DROP] >> decide_tac) >>
  `i.inst_opcode <> CALL /\ i.inst_opcode <> DELEGATECALL /\
    i.inst_opcode <> STATICCALL` by
    (rpt strip_tac >> gvs[write_effects_def, all_effects_def]) >>
  fs[MEM] >> drule_all step_inst_base_oracle >> strip_tac >>
  simp[next_inst_def]
QED

Triviality clip_next[simp]:
  next_inst (unclip_state n s) = unclip_state n (next_inst s)
Proof
  simp[next_inst_def, venom_state_fupdcanon]
QED

Triviality clip_update[simp]:
  update_var v w (unclip_state n s) = unclip_state n (update_var v w s)
Proof
  simp[update_var_def, venom_state_fupdcanon]
QED

Triviality block_step_no_error:
  get_instruction bb s.vs_inst_idx = SOME i ==>
  (~(?e b. block_step bb s = (Error e,b)) <=>
   !e. step_inst_base i s <> Error e)
Proof
  strip_tac >> Cases_on `step_inst_base i s` >> simp[block_step_def, AllCaseEqs()]
QED

Triviality assert_run_no_error:
  get_instruction bb s.vs_inst_idx = SOME i /\ s.vs_inst_idx <> j /\
  MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] ==>
  (create_halt_run M (fn:ir_function) bb j tv s <=>
   (!e. step_inst_base i s <> Error e) /\
   create_halt_run M fn bb j tv (next_inst s))
Proof
  simp[MEM] >> disch_then (fn th =>
    REWRITE_TAC [MATCH_MP halt_assert_run th, MATCH_MP block_step_no_error (CONJUNCT1 th)])
QED

Theorem walk_clip_real:
  (!(fn:ir_function) i st os. M fn i (st with vs_outcomes := os) = M fn i st) /\
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run
    (\fn i st. M fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn bb j tv (s with vs_outcomes := TAKE n s.vs_outcomes) /\
  (w2n SZ > 2 * max_code_size \/ s.vs_call_ctx.cc_static \/
   LENGTH s.vs_outcomes <= LENGTH RQ - LENGTH s.vs_requests) ==>
  create_halt_run
    (\fn i st. M fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn bb j tv s
Proof
  map_every qid_spec_tac [`tv`, `n`] >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule pin_run_fetch >> simp[NoAsms] >> strip_tac >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  `!post m ts.
     post.vs_inst_idx = SUC s.vs_inst_idx /\ full_stop_possible SZ RQ post /\
     create_halt_run (pinned M j RQ SZ) fn bb j ts (unclip_state m post) ==>
     create_halt_run (pinned M j RQ SZ) fn bb j ts post` by
    (qx_gen_tac `post` >> rpt gen_tac >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_x_assum `!y:num. _ < _ ==> _` (qspec_then `post.vs_inst_idx` mp_tac) >>
     impl_tac >- (simp[] >> decide_tac) >>
     disch_then (qspec_then `post` mp_tac) >> simp[] >>
     disch_then (qspecl_then [`m`, `ts`] mp_tac) >>
     asm_simp_tac bool_ss [] >> simp[]) >>
  qpat_x_assum `!y:num. _ < _ ==> _` kall_tac >>
  `M fn i (unclip_state n s) = M fn i s` by metis_tac[] >>
  qpat_x_assum `!fn i st os. M fn i (st with vs_outcomes := os) = M fn i st` kall_tac >>
  `(unclip_state n s).vs_inst_idx = s.vs_inst_idx /\
   (unclip_state n s).vs_requests = s.vs_requests` by simp[NoAsms] >>
  Cases_on `s.vs_inst_idx = j` >- suspend "terminal" >>
  Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >- suspend "assert" >>
  `i.inst_opcode <> ASSERT /\ i.inst_opcode <> ASSERT_UNREACHABLE` by fs[MEM] >>
  `get_instruction bb (unclip_state n s).vs_inst_idx = SOME i` by simp[] >>
  qpat_x_assum `!post m ts. _` (fn ih =>
    ONCE_REWRITE_TAC [create_halt_run_def] >>
    qpat_x_assum `create_halt_run _ fn bb j tv _`
      (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
    Cases_on `block_step bb (unclip_state n s)` >>
    rename1 `block_step bb (unclip_state n s) = (res,done)` >>
    Cases_on `res` >> Cases_on `done` >>
    simp[LET_THM] >> assume_tac ih) >>
  rename1 `block_step bb (unclip_state n s) = (OK vc,F)` >>
  drule_all halt_step_ok >> strip_tac >>
  rename1 `step_inst_base i (unclip_state n s) = OK v0` >>
  Cases_on `i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2` >- suspend "create" >>
  suspend "plain"
QED

Resume walk_clip_real[terminal]:
  qpat_x_assum `!post m ts. _` kall_tac >>
  ONCE_REWRITE_TAC [create_halt_run_def] >>
  qpat_x_assum `create_halt_run _ fn bb j tv _`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  gvs[LET_THM] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?u. block_step _ _ = (Abort _ _,T)` (qx_choose_then `u` assume_tac) >>
  `step_inst_base i (unclip_state n s) = Abort ExHalt_abort u` by
    gvs[block_step_def, AllCaseEqs()] >>
  `?v. step_inst_base i s = Abort ExHalt_abort v` by
    (mp_tac (Q.INST [`i` |-> `i`, `s` |-> `s`, `n` |-> `n`,
                     `SZ` |-> `SZ`, `u` |-> `u`] clip_terminal_abort_back) >>
     simp[] >> fs[] >> metis_tac[]) >>
  gvs[block_step_def]
QED

Resume walk_clip_real[assert]:
  `!st. get_instruction bb st.vs_inst_idx = SOME i /\ st.vs_inst_idx <> j ==>
     (create_halt_run (\f i st. pinned M j RQ SZ f i st) (fn:ir_function) bb j tv st <=>
      (!e. step_inst_base i st <> Error e) /\
      create_halt_run (\f i st. pinned M j RQ SZ f i st) fn bb j tv (next_inst st))` by
    (gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     MATCH_MP_TAC assert_run_no_error >> asm_rewrite_tac[]) >>
  qpat_x_assum `!st. get_instruction _ _ = _ /\ _ ==> _`
    (fn rule =>
      qpat_x_assum `!post m ts. _` (qspecl_then [`next_inst s`, `n`, `tv`] mp_tac) >>
      qpat_x_assum `create_halt_run _ fn bb j tv _` mp_tac >>
      mp_tac (Q.SPEC `unclip_state n s` rule) >>
      impl_tac >- simp[] >> disch_then SUBST1_TAC >>
      mp_tac (Q.SPEC `s` rule) >>
      impl_tac >- simp[] >> disch_then SUBST1_TAC) >>
  simp[next_inst_def, venom_state_fupdcanon] >> metis_tac[clip_assert_back, MEM]
QED

Resume walk_clip_real[create]:
  qpat_x_assum `!post m ts. _` (fn ih =>
    simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
    drule_all clip_create_ok_back >> strip_tac >>
    rename1 `step_inst_base i s = OK u` >>
    `Eff_MEMORY NOTIN write_effects i.inst_opcode` by
      fs[write_effects_def, all_effects_def] >>
    drule_all clip_success_budget >> disch_then assume_tac >>
    `u.vs_inst_idx = s.vs_inst_idx` by metis_tac[step_inst_base_preserves_inst_idx] >>
    simp[block_step_def] >>
    mp_tac (Q.SPECL [`next_inst u`, `m`, `tv`] ih) >>
    fs[next_inst_def, GSYM ADD1, venom_state_fupdcanon])
QED

Resume walk_clip_real[plain]:
  qpat_x_assum `!post m ts. _` (fn ih =>
    simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
    `i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2` by fs[MEM] >>
    drule_all clip_plain_ok_back >> strip_tac >>
    rename1 `step_inst_base i s = OK u` >>
    drule_all clip_success_budget >> disch_then assume_tac >>
    `u.vs_inst_idx = s.vs_inst_idx` by metis_tac[step_inst_base_preserves_inst_idx] >>
    simp[block_step_def] >>
    Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s`
    >- (fs[] >> Cases_on `i.inst_outputs` >> fs[] >>
        rename1 `i.inst_outputs = out::rest` >> Cases_on `rest` >> fs[] >>
        qx_gen_tac `w` >>
        mp_tac (Q.SPECL [`update_var out w (next_inst u)`, `n`, `out INSERT tv`] ih) >>
        fs[next_inst_def, GSYM ADD1, update_var_def, venom_state_fupdcanon]) >>
    mp_tac (Q.SPECL [`next_inst u`, `n`,
      `if ?x. MEM (Var x) i.inst_operands /\ x IN tv then tv UNION set i.inst_outputs else tv`] ih) >>
    fs[next_inst_def, GSYM ADD1, venom_state_fupdcanon] >> fs[])
QED

Finalise walk_clip_real
