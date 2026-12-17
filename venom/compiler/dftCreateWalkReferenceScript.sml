Theory dftCreateWalkReference
Ancestors
  createHaltRunPin createHaltRun createHaltDefs dftGasAheadDefs dftCreateHaltPrefix
  dftGasInvFlexibleTrace dftGasInvCreateCrossing dftGasOracleDefs
  gasOracleReplay stateEquiv requestCutOracleReplay instIdxIndep oracleExecProps
  venomExecSemantics venomExecProofs venomInstProofs1 venomState venomInst venomWf
  venomEffects venomCallOracleDefs extCallOracle vfmConstants words arithmetic list rich_list pred_set

Overload ref_state[local] =
  ``\s tail gs idx.
        s with <| vs_outcomes := s.vs_outcomes ++ tail;
                  vs_gas_readings := gs; vs_inst_idx := idx |>``

Overload create_at[local] = ``\i. MEM i.inst_opcode [CREATE; CREATE2]``
Overload assert_at[local] = ``\i. MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]``

Triviality walk_take_cons:
  !m k xs. m < k /\ m < LENGTH xs ==>
  TAKE (k - m) (DROP m xs) = EL m xs :: TAKE (k - SUC m) (DROP (SUC m) xs)
Proof
  rpt strip_tac >>
  `k - m = SUC (k - SUC m)` by decide_tac >>
  `m + 1 = SUC m` by decide_tac >>
  simp[Once DROP_EL_CONS, TAKE_def]
QED

Triviality walk_no_external_memory_writes:
  Eff_MEMORY NOTIN write_effects i.inst_opcode ==>
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> CALL /\
  i.inst_opcode <> DELEGATECALL /\ i.inst_opcode <> STATICCALL
Proof
  Cases_on `i.inst_opcode` >> simp[write_effects_def, all_effects_def]
QED

Triviality walk_gas_here:
  gas_ahead_agree_upto orc p d fn s n /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\ i.inst_opcode = GAS ==>
  orc (p,d,i.inst_id) = case s.vs_gas_readings of [] => 0w | r::_ => r
Proof
  strip_tac >>
  qpat_x_assum `gas_ahead_agree_upto _ _ _ _ _ _`
    (mp_tac o Q.SPECL [`bb`, `s.vs_inst_idx`] o
      REWRITE_RULE [gas_ahead_agree_upto_def]) >>
  gvs[get_instruction_def, AllCaseEqs()]
QED

Triviality walk_gas_next:
  gas_ahead_agree_upto orc p d fn s n /\
  s'.vs_current_bb = s.vs_current_bb /\ s'.vs_inst_idx = SUC s.vs_inst_idx /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  (if create_at i then SUC n' = n else n' = n) /\
  s'.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings ==>
  gas_ahead_agree_upto orc p d fn s' n'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule walk_no_external_memory_writes >> strip_tac >>
  qpat_x_assum `gas_ahead_agree_upto _ _ _ _ _ _` (assume_tac o REWRITE_RULE [gas_ahead_agree_upto_def]) >>
  rw[gas_ahead_agree_upto_def] >>
  `s.vs_inst_idx < m /\ s.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  `EL s.vs_inst_idx bb.bb_instructions = i` by gvs[get_instruction_def] >>
  `TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions) =
    i :: TAKE (m - SUC s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` by
    (mp_tac (Q.ISPECL [`s.vs_inst_idx`, `m:num`, `(bb:basic_block).bb_instructions`] walk_take_cons) >> simp[]) >>
  qpat_x_assum `!bb m. _` (qspecl_then [`bb`, `m`] mp_tac) >>
  Cases_on `create_at i` >> Cases_on `i.inst_opcode = GAS` >>
  full_simp_tac (srw_ss()) [DROP_DROP_T, MEM, GSYM SUC_ONE_ADD] >>
  impl_tac >- decide_tac >> simp[GSYM ADD1]
QED

Triviality walk_rebase_base:
  i.inst_opcode <> GAS /\ ~is_terminator i.inst_opcode /\
  step_inst_base i s = OK u ==>
  step_inst_base i (ref_state s tail gs idx) = OK (ref_state u tail gs idx)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`inst` |-> `i`, `r` |-> `OK u`, `tail` |-> `tail`]
    step_inst_base_success_outcome_suffix) >> simp[exec_result_map_def] >>
  strip_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `s` |-> `s with vs_outcomes := s.vs_outcomes ++ tail`] gas_base_non_gas) >>
  simp[gas_replay_at_def, gas_prefix_def] >>
  disch_then (qspec_then `gs` mp_tac) >>
  simp[lift_result_def] >>
  Cases_on `step_inst_base i (s with <|vs_outcomes := s.vs_outcomes ++ tail;
                                      vs_gas_readings := gs|>)` >>
  simp[lift_result_def] >> strip_tac >>
  mp_tac (Q.SPECL [`i`, `s with <|vs_outcomes := s.vs_outcomes ++ tail;
                                   vs_gas_readings := gs|>`, `idx`]
    step_inst_inst_idx_indep) >>
  simp[exec_result_map_def, venom_state_fupdcanon]
QED

Triviality walk_rebase_event:
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  step_inst_base i s = OK u /\
  (i.inst_opcode = GAS ==>
    orc (p,d,i.inst_id) = case s.vs_gas_readings of [] => 0w | r::_ => r) ==>
  ev_step orc p d fuel C i (ref_state s tail gs idx) = OK (ref_state u tail gs idx) /\
  u.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `i.inst_opcode = GAS`
  >- (Cases_on `s.vs_gas_readings` >>
      gvs[ev_step_def, ev_gas_def, step_inst_base_opcode_eqs, exec_gas_def, AllCaseEqs(),
          update_var_def, venom_state_fupdcanon]) >>
  simp[ev_step_def] >> conj_tac
  >- (irule (SIMP_RULE (srw_ss()) [venom_state_fupdcanon] walk_rebase_base) >> simp[]) >>
  irule step_inst_base_gas_readings >> metis_tac[]
QED

Triviality walk_success_requests:
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  step_inst_base i s = OK u /\ LENGTH s.vs_outcomes <= n ==>
  ?e. LENGTH e = (if create_at i then 1 else 0) /\
      u.vs_requests = s.vs_requests ++ e /\
      u.vs_outcomes = DROP (LENGTH e) s.vs_outcomes /\
      LENGTH e <= n /\ LENGTH u.vs_outcomes <= n - LENGTH e
Proof
  strip_tac >> drule walk_no_external_memory_writes >> strip_tac >>
  Cases_on `create_at i`
  >- (`ev_step orc p d 0 C i s = OK u` by fs[ev_step_def, MEM] >>
      drule_all inv_ev_create_request_step >> strip_tac >>
      `s.vs_outcomes <> []` by
        (spose_not_then assume_tac >>
         qpat_x_assum `step_inst_base i s = OK u` mp_tac >>
         fs[MEM] >> simp[step_inst_base_opcode_eqs, exec_create_def, AllCaseEqs(),
                         consume_create_outcome_eq, take_outcome_def]) >>
      qexists_tac `[rq]` >> Cases_on `s.vs_outcomes` >> fs[LENGTH_DROP]) >>
  fs[MEM] >> drule_all step_inst_base_oracle >> strip_tac >>
  simp[]
QED

Triviality walk_reference_prefix:
  EVERY inst_wf bb.bb_instructions /\
  lookup_block a.vs_current_bb fn.fn_blocks = SOME bb /\
  gas_ahead_agree_upto orc p d fn a n /\ LENGTH a.vs_outcomes <= n /\
  create_halt_run M fn bb j tv a /\ a.vs_inst_idx <= jy /\ jy <= j ==>
  ?ry v ts e. inv_ev_ftrace orc p d C
    (FILTER (\i. ~assert_at i)
      (TAKE (jy - a.vs_inst_idx) (DROP a.vs_inst_idx bb.bb_instructions)))
    (ref_state a tail gs idx) ry /\
    create_halt_run M fn bb j ts v /\ v.vs_inst_idx = jy /\
    v.vs_requests = a.vs_requests ++ e /\ LENGTH e <= n /\
    v.vs_outcomes = DROP (LENGTH e) a.vs_outcomes /\
    ry = ref_state v tail gs ry.vs_inst_idx
Proof
  map_every qid_spec_tac [`idx`, `n`, `tv`] >>
  measureInduct_on `jy - a.vs_inst_idx` >>
  rpt strip_tac >>
  Cases_on `a.vs_inst_idx = jy`
  >- (qexistsl_tac [`ref_state a tail gs idx`, `a`, `tv`, `[]`] >>
      gvs[inv_ev_ftrace_def, venom_state_fupdcanon]) >>
  drule pin_run_fetch >> strip_tac >>
  rename1 `get_instruction bb a.vs_inst_idx = SOME i` >>
  `a.vs_inst_idx < jy /\ a.vs_inst_idx <> j` by decide_tac >>
  `a.vs_inst_idx < LENGTH bb.bb_instructions /\ EL a.vs_inst_idx bb.bb_instructions = i` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  `TAKE (jy - a.vs_inst_idx) (DROP a.vs_inst_idx bb.bb_instructions) =
    i :: TAKE (jy - SUC a.vs_inst_idx) (DROP (SUC a.vs_inst_idx) bb.bb_instructions)` by
    (mp_tac (Q.ISPECL [`a.vs_inst_idx`, `jy:num`, `(bb:basic_block).bb_instructions`] walk_take_cons) >> simp[]) >>
  Cases_on `assert_at i` >- suspend "assert" >>
  drule_all pin_run_plain >> strip_tac >>
  drule_all halt_step_ok >> strip_tac >>
  rename1 `step_inst_base i a = OK post` >>
  `(next_inst post).vs_inst_idx = SUC a.vs_inst_idx` by
    (drule_all step_inst_base_preserves_inst_idx >> simp[next_inst_def, ADD1]) >>
  `(next_inst post).vs_current_bb = a.vs_current_bb` by
    (drule_all step_inst_base_preserves_all >> simp[next_inst_def]) >>
  suspend "step"
QED

Resume walk_reference_prefix[assert]:
  drule_all pin_run_assert >> strip_tac >>
  `(next_inst a).vs_inst_idx = SUC a.vs_inst_idx` by simp[next_inst_def, ADD1] >>
  `gas_ahead_agree_upto orc p d fn (next_inst a) n` by
    (irule walk_gas_next >> qexistsl_tac [`bb`, `i`, `n`, `a`] >>
     fs[MEM, next_inst_def, write_effects_def, empty_effects_def]) >>
  qpat_x_assum `!y:num. _ < _ ==> _` (qspec_then `SUC a.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `next_inst a` mp_tac) >>
  simp[] >> disch_then (qspecl_then [`tv`, `n`, `idx`] mp_tac) >>
  gvs[next_inst_def, GSYM ADD1, venom_state_fupdcanon]
QED

Resume walk_reference_prefix[step]:
  drule_all walk_no_external_memory_writes >> strip_tac >>
  `i.inst_opcode = GAS ==> orc (p,d,i.inst_id) =
      case a.vs_gas_readings of [] => 0w | r::_ => r` by
    (strip_tac >>
     drule_all walk_gas_here >> simp[]) >>
  `!fuel. ev_step orc p d fuel C i (ref_state a tail gs idx) =
              OK (ref_state post tail gs idx)` by
    (gen_tac >>
     mp_tac (Q.INST [`s` |-> `a`, `u` |-> `post`] walk_rebase_event) >> simp[]) >>
  `post.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) a.vs_gas_readings` by
    (mp_tac (Q.INST [`s` |-> `a`, `u` |-> `post`] walk_rebase_event) >> simp[]) >>
  drule_all walk_success_requests >> strip_tac >>
  rename1 `post.vs_requests = a.vs_requests ++ e` >>
  `gas_ahead_agree_upto orc p d fn (next_inst post) (n - LENGTH e)` by
    (irule walk_gas_next >> qexistsl_tac [`bb`, `i`, `n`, `a`] >>
     simp[next_inst_def] >>
     Cases_on `create_at i` >> fs[] >> decide_tac) >>
  qpat_x_assum `!y:num. _ < _ ==> _` (qspec_then `SUC a.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `next_inst post` mp_tac) >>
  simp[] >> rename1 `create_halt_run M fn bb j us u` >>
  disch_then (qspecl_then [`us`, `n - LENGTH e`, `SUC idx`] mp_tac) >>
  impl_tac >- (gvs[next_inst_def, venom_state_fupdcanon] >> COND_CASES_TAC >> fs[] >> decide_tac) >>
  disch_then (qx_choosel_then [`ry`, `z`, `zs`, `es`] (map_every assume_tac o CONJUNCTS)) >>
  `LENGTH es + LENGTH e <= n` by decide_tac >>
  qexistsl_tac [`ry`, `z`, `zs`, `e ++ es`] >>
  fs[next_inst_def, DROP_DROP_T, APPEND_ASSOC, ADD_COMM, MEM, Once inv_ev_ftrace_def] >>
  Cases_on `i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2` >> fs[] >> decide_tac
QED

Finalise walk_reference_prefix[local]

Triviality walk_outcome_suffix:
  m <= n ==> DROP m (TAKE n xs) ++ DROP n xs = DROP m xs
Proof
  strip_tac >> Cases_on `n <= LENGTH xs`
  >- (`m <= LENGTH (TAKE n xs)` by simp[LENGTH_TAKE_EQ] >>
      qspecl_then [`m`, `TAKE n xs`] mp_tac DROP_APPEND1 >>
      simp[] >> disch_then (qspec_then `DROP n xs` mp_tac) >>
      simp[TAKE_DROP]) >>
  `LENGTH xs <= n` by decide_tac >>
  simp[TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG]
QED

Triviality walk_in_range_abort:
  create_at i /\ ~s.vs_call_ctx.cc_static /\
  eval_operand (EL 2 i.inst_operands) s = SOME SZ /\
  w2n SZ <= 2 * max_code_size /\
  step_inst_base i s = Abort ExHalt_abort u ==>
  s.vs_outcomes = []
Proof
  simp[MEM] >> rpt strip_tac >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs(), exec_create_abort_iff] >>
  decide_tac
QED

Theorem walk_reference_create_prefix:
  EVERY inst_wf bb'.bb_instructions /\
  tOracle = t with vs_gas_readings := s.vs_gas_readings /\
  ev_reachable orc s C' p d fn' inst tOracle /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  s0.vs_current_bb = tOracle.vs_current_bb /\
  (!bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
     t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
       LENGTH t.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
               t.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  LENGTH t.vs_requests <= k /\
  create_halt_run
    (\fn i st. M fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb' j {}
    (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb' t;
              vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) /\
  tOracle.vs_inst_idx <= jy /\ jy <= j /\
  MEM (EL jy bb'.bb_instructions).inst_opcode [CREATE; CREATE2] ==>
  ?ry. inv_ev_ftrace orc p d C
    (FILTER (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE])
       (TAKE (jy - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb'.bb_instructions)))
    tOracle ry /\
  LENGTH ry.vs_requests <= k /\
  ry.vs_outcomes = DROP (LENGTH ry.vs_requests - LENGTH t.vs_requests) t.vs_outcomes /\
  (jy < j ==> ?u. step_inst_base (EL jy bb'.bb_instructions) ry = OK u) /\
  (jy = j ==>
     ry.vs_requests = RQ /\
     eval_operand (EL 2 (EL jy bb'.bb_instructions).inst_operands) ry = SOME SZ) /\
  (jy = j /\ w2n SZ <= 2 * max_code_size /\ ~ry.vs_call_ctx.cc_static ==>
     LENGTH ry.vs_requests = k \/ ry.vs_outcomes = [])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `tOracle = _` SUBST_ALL_TAC >>
  qabbrev_tac `n = k - LENGTH t.vs_requests` >>
  qabbrev_tac `a = t with
    <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb' t;
      vs_outcomes := TAKE n t.vs_outcomes|>` >>
  `a.vs_inst_idx = t.vs_inst_idx /\ a.vs_current_bb = t.vs_current_bb /\
   a.vs_requests = t.vs_requests /\ a.vs_outcomes = TAKE n t.vs_outcomes` by
    simp[Abbr`a`] >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by fs[] >>
  `gas_ahead_agree_upto orc p d fn' a n` by
    (irule gas_ahead_agree_upto_bridge >>
     qunabbrev_tac `a` >>
     MATCH_MP_TAC (Q.INST [`bb` |-> `bb'`, `os` |-> `TAKE n t.vs_outcomes`] gas_pad_agree) >>
     asm_rewrite_tac[]) >>
  `LENGTH a.vs_outcomes <= n` by simp[LENGTH_TAKE_EQ] >>
  `ref_state a (DROP n t.vs_outcomes) s.vs_gas_readings t.vs_inst_idx =
     (t with vs_gas_readings := s.vs_gas_readings)` by
    simp[Abbr`a`, venom_state_fupdcanon, TAKE_DROP, venom_state_component_equality] >>
  mp_tac (Q.INST [`a` |-> `a`, `tail` |-> `DROP n t.vs_outcomes`,
                  `gs` |-> `s.vs_gas_readings`, `idx` |-> `t.vs_inst_idx`,
                  `fn` |-> `fn'`, `bb` |-> `bb'`, `tv` |-> `{}`,
                  `M` |-> `\fn i st. M fn i st /\
                    (st.vs_inst_idx = j ==>
                      st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ)`]
    walk_reference_prefix) >>
  impl_tac >-
    (BETA_TAC >>
     qpat_assum `ref_state a _ _ _ = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     fs[]) >>
  disch_then (qx_choosel_then [`ry`, `v`, `ts`, `e`] (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `ry` >> conj_tac >-
    (qpat_assum `inv_ev_ftrace _ _ _ _ _ _ ry` mp_tac >>
     qpat_assum `ref_state a _ _ _ = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[]) >>
  drule pin_run_fetch >> strip_tac >>
  rename1 `get_instruction bb' v.vs_inst_idx = SOME i` >>
  `EL jy bb'.bb_instructions = i /\ create_at i` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  `ry.vs_requests = v.vs_requests /\
    ry.vs_outcomes = v.vs_outcomes ++ DROP n t.vs_outcomes` by
    (qpat_assum `ry = ref_state _ _ _ _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[]) >>
  `LENGTH ry.vs_requests = LENGTH t.vs_requests + LENGTH e` by simp[] >>
  `LENGTH ry.vs_requests <= k` by fs[Abbr`n`] >>
  `ry.vs_outcomes = DROP (LENGTH ry.vs_requests - LENGTH t.vs_requests) t.vs_outcomes` by
    (asm_simp_tac (srw_ss()) [] >> irule walk_outcome_suffix >> simp[]) >>
  asm_simp_tac bool_ss [] >>
  conj_tac
  >- (strip_tac >>
      `v.vs_inst_idx <> j /\ ~assert_at i /\ i.inst_opcode <> GAS` by
        (fs[MEM] >> decide_tac) >>
      drule_all pin_run_plain >> strip_tac >>
      drule_all halt_step_ok >> strip_tac >>
      qpat_assum `ry = ref_state _ _ _ _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
      drule_all walk_rebase_base >> metis_tac[]) >>
  Cases_on `jy = j` >> asm_simp_tac bool_ss [] >>
  `v.vs_inst_idx = j` by simp[] >>
  drule_all pin_run_terminal >> strip_tac >>
  conj_tac
  >- (qpat_assum `ry = ref_state _ _ _ _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
      Cases_on `EL 2 i.inst_operands` >> fs[eval_operand_def, lookup_var_def]) >>
  strip_tac >>
  `~v.vs_call_ctx.cc_static` by
    (qpat_assum `ry = ref_state _ _ _ _` mp_tac >>
     disch_then (mp_tac o Q.AP_TERM `\r. r.vs_call_ctx`) >> simp[] >>
     disch_then (SUBST1_TAC o SYM) >> simp[]) >>
  `step_inst_base i v = Abort ExHalt_abort u` by gvs[block_step_def, AllCaseEqs()] >>
  `eval_operand (EL 2 i.inst_operands) v = SOME SZ` by fs[] >>
  drule_all walk_in_range_abort >> strip_tac >>
  `TAKE (k - LENGTH ry.vs_requests) ry.vs_outcomes = []` by
    (qpat_x_assum `v.vs_outcomes = DROP _ a.vs_outcomes` mp_tac >>
     `k - LENGTH ry.vs_requests = n - LENGTH e` by fs[Abbr`n`] >>
     simp[DROP_TAKE]) >>
  pop_assum mp_tac >> PURE_REWRITE_TAC [TAKE_EQ_NIL] >>
  disch_then (DISJ_CASES_THEN assume_tac)
  >- (DISJ1_TAC >> decide_tac) >>
  DISJ2_TAC >> gvs[]
QED

Theorem walk_reference_at_create:
  EVERY inst_wf bb'.bb_instructions /\
  tOracle = t with vs_gas_readings := s.vs_gas_readings /\
  ev_reachable orc s C' p d fn' inst tOracle /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  s0.vs_current_bb = tOracle.vs_current_bb /\
  (!bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
     t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
       LENGTH t.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
               t.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  LENGTH t.vs_requests <= k /\
  create_halt_run
    (\fn i st. M fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb' j {}
    (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb' t;
              vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) /\
  tOracle.vs_inst_idx <= jy /\ jy <= j /\
  MEM (EL jy bb'.bb_instructions).inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C
    (FILTER (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE])
       (TAKE (jy - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb'.bb_instructions)))
    tOracle ry ==>
  LENGTH ry.vs_requests <= k /\
  ry.vs_outcomes = DROP (LENGTH ry.vs_requests - LENGTH t.vs_requests) t.vs_outcomes /\
  (jy < j ==> ?u. step_inst_base (EL jy bb'.bb_instructions) ry = OK u) /\
  (jy = j ==>
     ry.vs_requests = RQ /\
     eval_operand (EL 2 (EL jy bb'.bb_instructions).inst_operands) ry = SOME SZ)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_reference_create_prefix >>
  disch_then (qspec_then `C` (qx_choose_then `r` strip_assume_tac)) >>
  `r = ry` by metis_tac[create_halt_ftrace_unique] >>
  gvs[]
QED

Theorem walk_reference_stop_cause:
  EVERY inst_wf bb'.bb_instructions /\
  tOracle = t with vs_gas_readings := s.vs_gas_readings /\
  ev_reachable orc s C' p d fn' inst tOracle /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  s0.vs_current_bb = tOracle.vs_current_bb /\
  (!bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
     t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
       LENGTH t.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
               t.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  LENGTH t.vs_requests <= k /\
  create_halt_run
    (\fn i st. M fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb' j {}
    (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb' t;
              vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) /\
  tOracle.vs_inst_idx <= jy /\ jy <= j /\
  MEM (EL jy bb'.bb_instructions).inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C
    (FILTER (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE])
       (TAKE (jy - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb'.bb_instructions)))
    tOracle ry /\
  jy = j /\ w2n SZ <= 2 * max_code_size /\ ~ry.vs_call_ctx.cc_static ==>
  LENGTH ry.vs_requests = k \/ ry.vs_outcomes = []
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_reference_create_prefix >>
  disch_then (qspec_then `C` (qx_choose_then `r` strip_assume_tac)) >>
  `r = ry` by metis_tac[create_halt_ftrace_unique] >>
  gvs[]
QED
