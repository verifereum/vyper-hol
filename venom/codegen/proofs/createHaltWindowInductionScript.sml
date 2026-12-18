Theory createHaltWindowInduction
Ancestors
  jointRequestCut frameJointTrace extCallOracle list rich_list arithmetic
  asmOwnReadTrace decodeReadSelectedOwn decodeAbortDefs createHaltDefs createHaltRun
  fnFrameSymbolicPrefix fnFramePrefix fnBlockBodySteps fnBlockBody
  codegenSymRel asmSpliceOwn asmSem asmSymSem
  venomExecSemantics venomEffects venomState venomInst finite_map pred_set
  decodeReadProtected asmOwnProtectedTrace asmSymBridge frameRel
  fnBlockBodyClasses contextCodegenRel gasFrameSim memSafeRun
  venomInstProofs venomExecProofs gasOracleReplay stateEquiv createHaltRunUnclip oracleExecProps
  createHaltRunPin venomWf venomInstProofs1 fnFramePrefixEntry
  decodeAbortProps loweringBudgetNonconsumingOracleTransport dftCreateHaltGasPredicates
  loweringBudgetFrameOracleTransport fnBlockBodyHelpers stackPlanGen
  requestCutOrdinaryAbort staticAbortProtectedActualPrefix
  symControlTerminalPrepareOwn asmSymModeOwn unitShapeDefs
  symControlAbortRegularOwn regularMemorySim generatedPrefixSim sorting stackPlanTypes planExec
  venomCallOracleDefs words stackOpSim memoryReadRel codegenRel asmSymOwnCode asmIR

Theorem create_window_outcome_left:
  !vs0 C q0 evs qs stk PG G tn fn' inst' t oms om hs h fuel' t' k
   j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
    inst'.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
    step_inst fuel' C inst' t = OK t' /\ k < LENGTH t'.vs_requests /\
    joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn' inst' t oms om hs h) /\
    j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 ==>
    k - LENGTH s0.vs_requests < LENGTH s0.vs_outcomes
Proof
  rpt gen_tac >> strip_tac >>
  `t.vs_outcomes <> []` by
    metis_tac[SIMP_RULE (srw_ss()) [record_request_def]
      recording_step_has_outcome] >>
  fs[joint_trace_def] >>
  drule_all joint_chain_split >> strip_tac >>
  `EL j0 (q0::qs) = u` by
    (qpat_assum `joint_chain C q0 (TAKE j0 evs) _ u`
       (mp_tac o MATCH_MP joint_chain_endpoint) >>
     simp[] >> Cases_on `j0` >> gvs[EL_TAKE]) >>
  `u = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0` by
    metis_tac[] >>
  qpat_assum `joint_chain C u (DROP j0 evs) _ _`
    (mp_tac o MATCH_MP (SIMP_RULE (srw_ss()) [record_request_def]
      joint_chain_recorded_oracle_drop)) >>
  simp[] >> strip_tac >> fs[DROP_EQ_NIL]
QED

Overload window_state[local] =
  ``\n pad s. s with <| vs_gas_readings := s.vs_gas_readings ++ pad;
                          vs_outcomes := TAKE n s.vs_outcomes |>``

Triviality window_read_walk:
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx < j /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst.inst_outputs = [out] /\
  ~M fn inst (window_state n pad s) /\
  create_halt_run M fn bb j tv (window_state n pad s) ==>
  !w. create_halt_run M fn bb j (out INSERT tv)
    (window_state n pad (update_var out w s with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >>
  `Eff_MEMORY IN read_effects inst.inst_opcode /\
   ~MEM inst.inst_opcode [CREATE; CREATE2] /\
   ~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` by fs[MEM, read_effects_def] >>
  qabbrev_tac `clipped = window_state n pad s` >>
  `clipped.vs_inst_idx = s.vs_inst_idx` by simp[Abbr `clipped`] >>
  `get_instruction bb clipped.vs_inst_idx = SOME inst` by simp[] >>
  qpat_assum `create_halt_run _ _ _ _ _ _`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  Cases_on `block_step bb clipped` >>
  rename1 `block_step bb clipped = (res, done)` >>
  Cases_on `res` >> Cases_on `done` >> fs[MEM, LET_THM] >> strip_tac >>
  drule_all halt_step_ok >> strip_tac >>
  drule_at (Pat `step_inst_base _ _ = _`) decode_read_step_result >>
  simp[MEM] >> strip_tac >> qx_gen_tac `word` >>
  qpat_x_assum `!w. create_halt_run _ _ _ _ _ _` (qspec_then `word` mp_tac) >>
  simp[Abbr `clipped`, next_inst_def, update_var_def, venom_state_fupdcanon, ADD1]
QED

Theorem create_window_uncovered_read:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  focus_s7_symbolic_context_own T unit p /\ code_labels_agree p lo /\
  active_inst fn inst s /\ get_instruction bb s.vs_inst_idx = SOME inst /\
  s.vs_inst_idx < j /\ MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  ~M fn inst (window_state n pad s) /\
  create_halt_run M fn bb j tv (window_state n pad s) ==>
  ((!out w a' ss'.
       inst.inst_outputs = [out] /\
       create_halt_run M fn bb j (out INSERT tv)
         (window_state n pad (update_var out w s with vs_inst_idx := SUC s.vs_inst_idx)) /\
       active_frame_symbolic_plan_own lo env own rp unit cpl p fn
         (update_var out w s with vs_inst_idx := SUC s.vs_inst_idx) a'
         ra rest mem0 ret srest labs ss' ==>
       asm_own_read_trace Exit (\a. T) p env own h ss') ==>
    asm_own_read_trace Exit (\a. T) p env own (SUC h) ss)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> disch_tac >>
  qpat_x_assum `focus_s7_symbolic_context_own _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [focus_s7_symbolic_context_own_def]) >>
  qpat_x_assum `active_frame_symbolic_plan_own _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [active_frame_symbolic_plan_own_def]) >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`allow_own` |-> `T`]
    (SPEC_ALL read_selected_numeric_own))) >>
  disch_then (qx_choosel_then [`out`, `pre`, `mid`, `off`, `sz`, `stk`] strip_assume_tac) >>
  drule_all window_read_walk >> strip_tac >>
  `s.vs_inst_idx = k` by fs[body_plan_inv_reloc_def] >>
  simp[Once asm_own_read_trace_def] >> disj2_tac >>
  qexistsl_tac [`pre`, `mid`, `off`, `sz`, `stk`] >>
  asm_simp_tac (srw_ss()) [] >> conj_tac
  >- metis_tac[sym_steps_mode_ok, sym_steps_mode_def] >>
  qx_gen_tac `w` >>
  qpat_assum `!w. ?m b bs. _` (qspec_then `w`
    (qx_choosel_then [`post`, `a'`, `ss'`] strip_assume_tac)) >>
  irule asm_own_read_trace_prepend >> qexistsl_tac [`post`, `ss'`] >>
  conj_tac >- metis_tac[sym_steps_mode_ok, sym_steps_mode_def] >>
  qpat_assum `!out w a' ss'. _ ==> asm_own_read_trace _ _ _ _ _ _ _`
    (qspecl_then [`out`, `w`, `a'`, `ss'`] mp_tac) >>
  impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- metis_tac[] >>
     simp[active_frame_symbolic_plan_own_def] >>
     qexistsl_tac [`i`, `r`, `liveness`, `dfg`, `cfg`, `ch`, `growth`,
       `spill_base`, `lbl_ctr`, `fn_ops`, `ps_end`, `bb'`, `ps_l`, `h'`,
       `promised`, `ps_dfs`, `block_ops`, `ps_dfs_after`, `ps_after`,
       `prefix_ops ++ ops'`, `remaining_ops`, `SUC k`, `final`, `pc0`, `pc_ret`] >>
     asm_rewrite_tac[]) >>
  disch_then ACCEPT_TAC
QED

Theorem create_window_decode_read:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  focus_s7_symbolic_context_own T unit p /\ code_labels_agree p lo /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  decode_read_at fn inst s /\ s.vs_requests <<= RQ /\
  (!out. out.sym_base.as_requests <<= RQ ==> Exit p (SymRevert out)) ==>
  asm_own_read_trace Exit (\a. T) p env own 1 ss
Proof
  strip_tac >>
  fs[focus_s7_symbolic_context_own_def, active_frame_symbolic_plan_own_def] >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`allow_own` |-> `T`,
    `target_code` |-> `own`] (SPEC_ALL decode_active_protected_suffix))) >>
  strip_tac >>
  qpat_x_assum `asm_own_protected_trace _ _ _ _ _ _` mp_tac >>
  PURE_ONCE_REWRITE_TAC [ONE] >>
  PURE_REWRITE_TAC [asm_own_protected_trace_def,
    asm_own_protected_exit_def, asm_own_read_trace_def] >>
  simp[] >>
  strip_tac
  >- (disj1_tac >> metis_tac[]) >>
  rename1 `sym_steps_own p env own steps ss = SymOK mid` >>
  rename1 `EL mid.sym_base.as_pc p = own_decode_read_opcode sz` >>
  rename1 `mid.sym_stack = MAP Val (own_decode_read_args off sz) ++ stk` >>
  disj2_tac >> qexistsl_tac [`steps`, `mid`, `off`, `sz`, `stk`] >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem create_window_gas_stop:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  active_inst fn inst s /\ inst.inst_opcode = GAS /\ s.vs_gas_readings = [] ==>
  ss.sym_base.as_pc < LENGTH p /\ EL ss.sym_base.as_pc p = AsmOp "GAS" /\
  ss.sym_base.as_gas_readings = []
Proof
  rw[active_frame_symbolic_plan_own_def] >>
  drule_all body_plan_active_inst_reloc >> strip_tac >>
  drule_all body_plan_gas_ready_reloc >>
  fs[sym_frame_inv_own_def, asm_sym_rel_own_def]
QED

Triviality window_symbolic_ordinary_step:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
  ~is_terminator inst.inst_opcode /\ ~in_revert_forward fn s /\
  focus_s7_symbolic_guard_own lo cpl fn inst s /\
  step_inst fuel unit.cu_context inst s = OK post ==>
  ?steps a' ss'. sym_steps_own p env own steps ss = SymOK ss' /\
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn
      (post with vs_inst_idx := SUC s.vs_inst_idx) a'
      ra rest mem0 ret srest labs ss'
Proof
  strip_tac >> fs[active_frame_symbolic_plan_own_def] >>
  drule_all body_plan_active_inst_reloc >> strip_tac >>
  drule_all sym_body_plan_ordinary_ok_own >> strip_tac >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ s.vs_inst_idx = k` by
    fs[body_plan_inv_reloc_def] >>
  `!j. ~revert_forward_pair bb k j` by
    fs[in_revert_forward_def, revert_forward_at_def] >>
  drule_all body_plan_advance_reloc >> strip_tac >>
  qexistsl_tac [`n`, `ast1`, `ss1`] >>
  conj_tac >- fs[sym_steps_mode_def] >> simp[active_frame_symbolic_plan_own_def] >>
  qexistsl_tac [`i`, `r`, `liveness`, `dfg`, `cfg`, `ch`, `growth`,
    `spill_base`, `lbl_ctr`, `fn_ops`, `ps_end`, `bb`, `ps_l`, `h`, `promised`,
    `ps_dfs`, `block_ops`, `ps_dfs_after`, `ps_after`, `prefix_ops ++ ops`, `rest'`,
    `SUC k`, `ps'`, `pc0`, `pc_ret`] >>
  asm_rewrite_tac[]
QED

Theorem create_window_gas_step:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  active_inst fn inst s /\ inst.inst_opcode = GAS /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_outputs = [out] /\ s.vs_gas_readings = value::readings ==>
  ?steps a' ss'.
    block_step bb (window_state n pad s) =
      (OK (window_state n pad (next_inst
          (update_var out value (s with vs_gas_readings := readings)))), F) /\
    sym_steps_own p env own steps ss = SymOK ss' /\
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn
      (next_inst (update_var out value (s with vs_gas_readings := readings))) a'
      ra rest mem0 ret srest labs ss'
Proof
  strip_tac >>
  `~in_revert_forward fn s` by
    (simp[in_revert_forward_def] >> strip_tac >>
     drule_all revert_forward_at_opcode >> simp[]) >>
  `focus_s7_symbolic_guard_own lo cpl fn inst s` by
    simp[focus_s7_symbolic_guard_own_def, source_memory_reads_disjoint_def,
      context_source_memory_writes_disjoint_def,
      source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def] >>
  `step_inst 0 unit.cu_context inst s =
    OK (update_var out value (s with vs_gas_readings := readings))` by
    simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_gas_def] >>
  `inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode` by
    simp[is_terminator_def] >>
  drule_all window_symbolic_ordinary_step >> strip_tac >>
  qexistsl_tac [`steps`, `a'`, `ss'`] >>
  fs[block_step_def, step_inst_base_opcode_eqs, exec_gas_def, next_inst_def,
     update_var_def, venom_state_fupdcanon, ADD1]
QED

Triviality window_plain_step_back:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  block_step bb (window_state n pad s) = (OK u,F) /\
  inst.inst_opcode <> GAS /\ inst.inst_opcode <> CREATE /\ inst.inst_opcode <> CREATE2 /\
  Eff_MEMORY NOTIN write_effects inst.inst_opcode ==>
  ?post. step_inst_base inst s = OK post /\
    u = window_state n pad (next_inst post)
Proof
  strip_tac >>
  `get_instruction bb (window_state n pad s).vs_inst_idx = SOME inst` by simp[] >>
  drule_all halt_step_ok >> strip_tac >>
  qabbrev_tac `clipped = s with vs_outcomes := TAKE n s.vs_outcomes` >>
  drule (Q.INST [`s` |-> `clipped`] gas_base_non_gas) >>
  simp[gas_replay_at_def] >>
  disch_then (qspecl_then [`clipped`, `s.vs_gas_readings ++ pad`] mp_tac) >>
  `clipped with vs_gas_readings := s.vs_gas_readings ++ pad = window_state n pad s` by
    simp[Abbr `clipped`, venom_state_fupdcanon] >>
  asm_rewrite_tac[] >>
  Cases_on `step_inst_base inst clipped` >> simp[lift_result_def] >> strip_tac >>
  fs[Abbr `clipped`] >>
  drule_all clip_plain_ok_back >> strip_tac >>
  gvs[next_inst_def, venom_state_fupdcanon]
QED

Theorem create_window_covered_read:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  active_inst fn inst s /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx < j /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ source_memory_reads_disjoint cpl inst s /\
  M fn inst (window_state n pad s) /\
  create_halt_run M fn bb j tv (window_state n pad s) ==>
  ?steps a' ss' s'.
    s'.vs_inst_idx = SUC s.vs_inst_idx /\
    s'.vs_current_bb = s.vs_current_bb /\
    s'.vs_requests = s.vs_requests /\ s'.vs_outcomes = s.vs_outcomes /\
    s'.vs_gas_readings = s.vs_gas_readings /\
    create_halt_run M fn bb j
      (if ?x. MEM (Var x) inst.inst_operands /\ x IN tv
       then tv UNION set inst.inst_outputs else tv) (window_state n pad s') /\
    sym_steps_own p env own steps ss = SymOK ss' /\
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn s' a'
      ra rest mem0 ret srest labs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~in_revert_forward fn s` by
    (simp[in_revert_forward_def] >> strip_tac >>
     drule_all revert_forward_at_opcode >> fs[MEM]) >>
  `focus_s7_symbolic_guard_own lo cpl fn inst s` by
    fs[MEM, focus_s7_symbolic_guard_own_def,
      context_source_memory_writes_disjoint_def, codegenRelTheory.source_memory_write_ranges_def] >>
  `inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
    inst.inst_opcode <> GAS /\ inst.inst_opcode <> CREATE /\ inst.inst_opcode <> CREATE2 /\
    Eff_MEMORY NOTIN write_effects inst.inst_opcode` by
    fs[MEM, is_terminator_def, write_effects_def, empty_effects_def] >>
  qabbrev_tac `clipped = window_state n pad s` >>
  `clipped.vs_inst_idx = s.vs_inst_idx` by simp[Abbr `clipped`] >>
  qpat_assum `create_halt_run _ _ _ _ _ _`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  Cases_on `block_step bb clipped` >>
  rename1 `block_step bb clipped = (result, done)` >>
  Cases_on `result` >> Cases_on `done` >> fs[MEM, LET_THM] >> strip_tac >>
  qunabbrev_tac `clipped` >>
  drule_all (SIMP_RULE (srw_ss()) [] window_plain_step_back) >> strip_tac >>
  rename1 `step_inst_base inst s = OK post` >>
  `step_inst 0 unit.cu_context inst s = OK post` by simp[step_inst_non_invoke] >>
  drule_all window_symbolic_ordinary_step >> strip_tac >>
  `inst.inst_opcode <> CALL /\ inst.inst_opcode <> STATICCALL /\
    inst.inst_opcode <> DELEGATECALL` by simp[] >>
  drule_all step_inst_base_oracle >> strip_tac >>
  drule_all step_inst_base_gas_readings >> strip_tac >>
  drule_all step_preserves_control_flow >> strip_tac >>
  qexistsl_tac [`steps`, `a'`, `ss'`, `next_inst post`] >>
  gvs[next_inst_def, ADD1]
QED

Overload window_gas_count[local] =
  ``\bb j s. LENGTH (FILTER (\i. i.inst_opcode = GAS)
              (TAKE (j - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions)))``

Overload window_pin[local] =
  ``\M j RQ SZ rq RD fn inst s.
    M fn inst s /\
    (s.vs_inst_idx = j ==>
       s.vs_requests = RQ /\ eval_operand (EL 2 inst.inst_operands) s = SOME SZ /\
       s.vs_gas_readings = RD /\
       ?value off. eval_operand (EL 0 inst.inst_operands) s = SOME value /\
         eval_operand (EL 1 inst.inst_operands) s = SOME off /\
         venom_create_request s value off SZ
           (if inst.inst_opcode = CREATE then NONE
            else eval_operand (EL 3 inst.inst_operands) s) = rq)``

Triviality window_gas_count_step:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  s.vs_inst_idx < j /\ t.vs_inst_idx = SUC s.vs_inst_idx ==>
  window_gas_count bb j s = window_gas_count bb j t + (if inst.inst_opcode = GAS then 1 else 0)
Proof
  strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `j - s.vs_inst_idx = SUC (j - SUC s.vs_inst_idx)` by decide_tac >>
  asm_simp_tac (srw_ss()) [Once DROP_CONS_EL] >>
  Cases_on `inst.inst_opcode = GAS` >> simp[]
QED

Triviality window_block_step_budget:
  get_instruction bb s.vs_inst_idx = SOME inst /\ block_step bb s = (OK t,F) /\
  inst.inst_opcode <> INVOKE ==>
  s.vs_requests <<= t.vs_requests /\
  LENGTH t.vs_requests + LENGTH t.vs_outcomes = LENGTH s.vs_requests + LENGTH s.vs_outcomes /\
  t.vs_gas_readings = DROP (if inst.inst_opcode = GAS then 1 else 0) s.vs_gas_readings
Proof
  strip_tac >> drule_all halt_step_ok >> strip_tac >>
  Cases_on `inst.inst_opcode = GAS`
  >- gvs[next_inst_def, step_inst_base_opcode_eqs, exec_gas_def, AllCaseEqs(), update_var_def] >>
  drule_all step_inst_base_gas_readings >> strip_tac >>
  `step_inst 0 C inst s = OK v` by simp[step_inst_non_invoke] >>
  drule_all (SIMP_RULE (srw_ss()) [record_request_def] noninvoke_recorded_oracle_effect) >>
  strip_tac >- simp[next_inst_def] >>
  Cases_on `s.vs_outcomes` >> gvs[next_inst_def, IS_PREFIX_APPEND]
QED

Triviality window_pin_observations:
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run (window_pin M j RQ SZ rq RD) (fn:ir_function) bb j tv s ==>
  s.vs_requests <<= RQ /\
  LENGTH RQ <= LENGTH s.vs_requests + LENGTH s.vs_outcomes /\
  RD = DROP (window_gas_count bb j s) s.vs_gas_readings
Proof
  qid_spec_tac `tv` >>
  measureInduct_on `j - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule create_halt_run_index_le >> strip_tac >>
  drule pin_run_fetch >> disch_then (qx_choose_then `inst` assume_tac) >>
  Cases_on `s.vs_inst_idx = j`
  >- (drule_all pin_run_terminal >> simp[] >> strip_tac >> fs[]) >>
  `s.vs_inst_idx < j` by decide_tac >>
  `!t ts. t.vs_inst_idx = SUC s.vs_inst_idx /\
     create_halt_run (window_pin M j RQ SZ rq RD) fn bb j ts t ==>
     t.vs_requests <<= RQ /\
     LENGTH RQ <= LENGTH t.vs_requests + LENGTH t.vs_outcomes /\
     RD = DROP (window_gas_count bb j t) t.vs_gas_readings` by
    (rpt gen_tac >> strip_tac >>
     first_x_assum (qspec_then `t.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `t` mp_tac) >> asm_rewrite_tac[] >>
     disch_then (qspec_then `ts` mp_tac) >> asm_rewrite_tac[]) >>
  Cases_on `MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
  >- (drule_all pin_run_assert >> strip_tac >>
      qpat_assum `!t ts. t.vs_inst_idx = _ /\ _ ==> _`
        (qspecl_then [`next_inst s`, `tv`] mp_tac) >>
      simp[next_inst_def, ADD1] >> strip_tac >>
      `window_gas_count bb j s = window_gas_count bb j (next_inst s)` by
        (drule_at (Pat `get_instruction _ _ = _`)
           (Q.INST [`t` |-> `next_inst s`] window_gas_count_step) >>
         fs[MEM, next_inst_def, ADD1]) >>
      fs[next_inst_def]) >>
  drule_all pin_run_plain >> strip_tac >>
  `inst.inst_opcode <> INVOKE` by
    (strip_tac >> fs[write_effects_def, all_effects_def]) >>
  drule_all window_block_step_budget >> strip_tac >>
  drule block_step_increments_idx >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  drule_all window_gas_count_step >> strip_tac >>
  simp[GSYM DROP_DROP_T] >> metis_tac[IS_PREFIX_TRANS]
QED

Triviality window_lookup_active:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst ==>
  active_inst fn inst s
Proof
  strip_tac >>
  drule lookup_block_MEM >> strip_tac >>
  drule lookup_block_label >> strip_tac >>
  gvs[active_inst_def, get_instruction_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality window_entry_next:
  entry_frame_symbolic_plan_own lo env own rp unit cpl p fn entry s a
    ra pc_ret rest mem0 ret srest labs ss /\
  s.vs_inst_idx < LENGTH (get_params (HD fn.fn_blocks).bb_instructions) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run M fn bb j tv (window_state n pad s) ==>
  ?s' tv'.
    s'.vs_inst_idx = SUC s.vs_inst_idx /\ s.vs_inst_idx < j /\
    lookup_block s'.vs_current_bb fn.fn_blocks = SOME bb /\
    s'.vs_outcomes = s.vs_outcomes /\ s'.vs_gas_readings = s.vs_gas_readings /\
    window_gas_count bb j s' = window_gas_count bb j s /\
    create_halt_run M fn bb j tv' (window_state n pad s') /\
    entry_frame_symbolic_plan_own lo env own rp unit cpl p fn entry s' a
      ra pc_ret rest mem0 ret srest labs ss
Proof
  strip_tac >>
  drule pin_run_fetch >> simp[NoAsms] >> disch_then (qx_choose_then `inst` assume_tac) >>
  drule_all window_lookup_active >> strip_tac >>
  `entry_frame_plan_reloc lo rp unit cpl p fn entry s a ra pc_ret rest mem0` by
    fs[entry_frame_symbolic_plan_own_def] >>
  drule_all entry_frame_active_param_reloc >> strip_tac >>
  `s.vs_inst_idx < j` by
    (drule create_halt_run_index_le >> simp[NoAsms] >> strip_tac >>
     Cases_on `s.vs_inst_idx = j`
     >- (`(window_state n pad s).vs_inst_idx = j /\
           get_instruction bb (window_state n pad s).vs_inst_idx = SOME inst` by fs[] >>
         drule_all pin_run_terminal >> fs[MEM,is_param_opcode_iff]) >>
     decide_tac) >>
  suspend "step"
QED

Resume window_entry_next[step]:
  `inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE /\
    inst.inst_opcode <> CREATE /\ inst.inst_opcode <> CREATE2 /\
    inst.inst_opcode <> CALL /\ inst.inst_opcode <> STATICCALL /\
    inst.inst_opcode <> DELEGATECALL /\ ~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` by
    (fs[is_param_opcode_iff]) >>
  `get_instruction bb (window_state n pad s).vs_inst_idx = SOME inst /\
    (window_state n pad s).vs_inst_idx <> j` by simp[] >>
  drule_all pin_run_plain >> strip_tac >>
  drule_all window_plain_step_back >> strip_tac >>
  rename1 `step_inst_base inst s = OK post` >>
  drule_all entry_frame_symbolic_plan_next_own >>
  disch_then (qspec_then `0` strip_assume_tac) >>
  `step_inst 0 unit.cu_context inst s = OK post` by simp[step_inst_non_invoke] >>
  `~is_terminator inst.inst_opcode` by (fs[is_param_opcode_iff,is_terminator_def]) >>
  drule_all step_preserves_control_flow >> strip_tac >>
  drule_all step_inst_base_oracle >> strip_tac >>
  drule_all step_inst_base_gas_readings >> strip_tac >>
  `window_gas_count bb j (next_inst post) = window_gas_count bb j s` by
    (`j - s.vs_inst_idx <> 0` by decide_tac >>
     `(next_inst post).vs_inst_idx = SUC s.vs_inst_idx` by fs[next_inst_def, ADD1] >>
     drule_all window_gas_count_step >> simp[]) >>
  qexistsl_tac [`next_inst post`, `ts`] >>
  gvs[next_inst_def, ADD1]
QED
Finalise window_entry_next

Overload window_pred[local] =
  ``\cpl fn inst s. decode_read_at fn inst s \/ source_memory_reads_disjoint cpl inst s``

Overload window_exit[local] =
  ``\env own RQ SZ rq RD p r.
    ((?out. r = SymRevert out /\ out.sym_base.as_requests <<= RQ) \/
     (?out. r = SymFault out /\ out.sym_base.as_requests <<= RQ) \/
     (?c c' v off stk. r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
       MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
       c.sym_stack = Val v::Val off::Val SZ::stk /\
       LENGTH c.sym_base.as_requests = LENGTH RQ /\
       c.sym_base.as_gas_readings = RD /\
       sym_steps_own p env own 1 c = SymOK c' /\
       c'.sym_base.as_requests = RQ ++ [rq])) \/
    (?a. r = SymOK a /\ a.sym_base.as_pc < LENGTH p /\
       EL a.sym_base.as_pc p = AsmOp "GAS" /\ a.sym_base.as_gas_readings = [])``

Triviality window_pred_transport:
  decode_read_at fn inst (window_state n pad s) = decode_read_at fn inst s /\
  source_memory_reads_disjoint cpl inst (window_state n pad s) =
  source_memory_reads_disjoint cpl inst s
Proof
  simp[venom_state_fupdcanon, decode_read_at_gas_readings, decode_read_at_outcomes_update,
    source_memory_reads_disjoint_gas_readings,
    source_memory_reads_disjoint_def, read_ranges_outcomes_update]
QED

Triviality window_step_fetch:
  EVERY inst_wf bb.bb_instructions /\ get_instruction bb s.vs_inst_idx = SOME inst ==>
  inst_wf inst
Proof
  gvs[get_instruction_def, AllCaseEqs(), EVERY_EL] >> metis_tac[]
QED

Triviality window_nonreading_guard:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  ~is_terminator inst.inst_opcode /\
  Eff_MEMORY NOTIN write_effects inst.inst_opcode /\
  source_memory_reads_disjoint cpl inst s ==>
  inst.inst_opcode <> INVOKE /\ ~in_revert_forward fn s /\
  focus_s7_symbolic_guard_own lo cpl fn inst s
Proof
  strip_tac >>
  `~in_revert_forward fn s` by
    (simp[in_revert_forward_def] >> strip_tac >>
     drule_all revert_forward_at_opcode >> strip_tac >> gvs[write_effects_def, is_terminator_def]) >>
  Cases_on `inst.inst_opcode` >>
  fs[write_effects_def, all_effects_def, context_source_memory_writes_disjoint_def,
    codegenRelTheory.source_memory_write_ranges_def, focus_s7_symbolic_guard_own_def]
QED

Triviality window_other_read_disjoint:
  create_halt_run (window_pin (window_pred cpl) j RQ SZ rq RD)
    fn bb j tv (window_state n pad s) /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx < j /\
  inst_wf inst /\ inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; ASSERT_UNREACHABLE] /\
  Eff_MEMORY NOTIN write_effects inst.inst_opcode ==>
  source_memory_reads_disjoint cpl inst s
Proof
  strip_tac >>
  `~decode_read_at fn inst (window_state n pad s)` by
    (strip_tac >> drule decode_read_at_opcode >> fs[MEM]) >>
  Cases_on `source_memory_reads_disjoint cpl inst s` >- simp[] >>
  `~source_memory_reads_disjoint cpl inst (window_state n pad s)` by
    (simp[] >> metis_tac[SIMP_RULE (srw_ss()) [] window_pred_transport]) >>
  `MEM inst.inst_opcode [CREATE; CREATE2; LOG]` by
    (`source_memory_read_ranges inst s <> []` by
       (strip_tac >> fs[source_memory_reads_disjoint_def]) >>
     qpat_x_assum `source_memory_read_ranges inst s <> []` mp_tac >>
     qpat_x_assum `Eff_MEMORY NOTIN write_effects _` mp_tac >>
     qpat_x_assum `~is_terminator _` mp_tac >>
     qpat_x_assum `~MEM inst.inst_opcode _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     rewrite_tac[MEM, source_memory_read_ranges_def] >>
     Cases_on `inst.inst_opcode` >>
     simp_tac (srw_ss()) [] >>
     simp_tac (srw_ss()) [is_terminator_def, write_effects_def, all_effects_def]) >>
  qabbrev_tac `w = window_state n pad s` >>
  `w.vs_inst_idx = s.vs_inst_idx` by simp[Abbr `w`] >>
  `Eff_MEMORY IN read_effects inst.inst_opcode` by fs[MEM, read_effects_def, all_effects_def] >>
  qpat_x_assum `create_halt_run _ _ _ _ _ _`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  Cases_on `block_step bb w` >> rename1 `block_step bb w = (res, done)` >>
  Cases_on `res` >> Cases_on `done` >>
  gvs[LET_THM, MEM, inst_wf_def] >>
  Cases_on `inst.inst_outputs` >> gvs[]
QED

Triviality window_create_step_back:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  block_step bb (window_state n pad s) = (OK u,F) /\
  (inst.inst_opcode = CREATE \/ inst.inst_opcode = CREATE2) /\
  n < LENGTH s.vs_outcomes ==>
  ?m post. n = SUC m /\ step_inst_base inst s = OK post /\
     u = window_state m pad (next_inst post) /\ m < LENGTH post.vs_outcomes
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `get_instruction bb (window_state n pad s).vs_inst_idx = SOME inst` by simp[] >>
  drule_all halt_step_ok >> strip_tac >>
  qabbrev_tac `clipped = s with vs_outcomes := TAKE n s.vs_outcomes` >>
  `inst.inst_opcode <> GAS` by fs[] >>
  drule (Q.INST [`s` |-> `clipped`] gas_base_non_gas) >>
  simp[gas_replay_at_def] >>
  disch_then (qspecl_then [`clipped`, `s.vs_gas_readings ++ pad`] mp_tac) >>
  `clipped with vs_gas_readings := s.vs_gas_readings ++ pad = window_state n pad s` by
    simp[Abbr `clipped`, venom_state_fupdcanon] >>
  asm_rewrite_tac[] >>
  Cases_on `step_inst_base inst clipped` >> simp[lift_result_def] >> strip_tac >>
  fs[Abbr `clipped`] >>
  rename1 `step_inst_base inst (s with vs_outcomes := TAKE n s.vs_outcomes) = OK clipped_post` >>
  `?m post. n = SUC m /\ step_inst_base inst s = OK post /\
      clipped_post = post with vs_outcomes := TAKE m post.vs_outcomes` by
    (irule clip_create_ok_back >> simp[] >> metis_tac[]) >>
  `post.vs_gas_readings = s.vs_gas_readings` by metis_tac[step_inst_base_gas_readings] >>
  qexistsl_tac [`m`, `post`] >> fs[next_inst_def, venom_state_fupdcanon] >>
  `step_inst 0 C inst s = OK post` by fs[step_inst_non_invoke] >>
  `inst.inst_opcode <> INVOKE` by fs[] >>
  drule_all (SIMP_RULE (srw_ss()) [record_request_def] noninvoke_recorded_oracle_effect) >>
  strip_tac >>
  fs[] >> Cases_on `s.vs_outcomes` >> gs[]
QED

Triviality window_other_step:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx < j /\
  EVERY inst_wf bb.bb_instructions /\
  ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; GAS; ASSERT; ASSERT_UNREACHABLE] /\
  n < LENGTH s.vs_outcomes /\
  create_halt_run (window_pin (window_pred cpl) j RQ SZ rq RD)
    fn bb j tv (window_state n pad s) ==>
  ?steps a' ss' s' m ts.
    s'.vs_inst_idx = SUC s.vs_inst_idx /\
    lookup_block s'.vs_current_bb fn.fn_blocks = SOME bb /\
    s'.vs_gas_readings = s.vs_gas_readings /\
    window_gas_count bb j s' = window_gas_count bb j s /\
    m < LENGTH s'.vs_outcomes /\
    create_halt_run (window_pin (window_pred cpl) j RQ SZ rq RD)
      fn bb j ts (window_state m pad s') /\
    sym_steps_own p env own steps ss = SymOK ss' /\
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn s' a'
      ra rest mem0 ret srest labs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `get_instruction bb (window_state n pad s).vs_inst_idx = SOME inst /\
    (window_state n pad s).vs_inst_idx <> j /\
    ~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` by fs[MEM] >>
  drule_all pin_run_plain >> strip_tac >>
  drule_all window_step_fetch >> strip_tac >>
  drule_all window_lookup_active >> strip_tac >>
  drule_all halt_step_ok >> strip_tac >>
  `inst.inst_opcode <> INVOKE` by (strip_tac >> fs[write_effects_def, all_effects_def]) >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; ASSERT_UNREACHABLE]` by fs[MEM] >>
  drule_all window_other_read_disjoint >> strip_tac >>
  drule_all window_nonreading_guard >> disch_then (qspec_then `lo` strip_assume_tac) >>
  `?m post. step_inst_base inst s = OK post /\
      u = window_state m pad (next_inst post) /\ m < LENGTH post.vs_outcomes` by
    (Cases_on `inst.inst_opcode = CREATE \/ inst.inst_opcode = CREATE2`
     >- (drule_all window_create_step_back >> metis_tac[]) >>
     `inst.inst_opcode <> GAS /\ inst.inst_opcode <> CREATE /\ inst.inst_opcode <> CREATE2` by
       fs[MEM] >>
     drule_all window_plain_step_back >> strip_tac >>
     `inst.inst_opcode <> CALL /\ inst.inst_opcode <> STATICCALL /\
       inst.inst_opcode <> DELEGATECALL` by
       (rpt strip_tac >> fs[write_effects_def, all_effects_def]) >>
     drule_all step_inst_base_oracle >> strip_tac >> metis_tac[]) >>
  `step_inst 0 unit.cu_context inst s = OK post` by simp[step_inst_non_invoke] >>
  drule_all window_symbolic_ordinary_step >> strip_tac >>
  drule_all step_preserves_control_flow >> strip_tac >>
  `inst.inst_opcode <> GAS` by fs[MEM] >>
  drule_all step_inst_base_gas_readings >> strip_tac >>
  `(next_inst post).vs_inst_idx = SUC s.vs_inst_idx` by fs[next_inst_def, ADD1] >>
  drule_all window_gas_count_step >> strip_tac >>
  qexistsl_tac [`steps`, `a'`, `ss'`, `next_inst post`, `m`, `ts`] >>
  fs[next_inst_def, ADD1]
QED

Triviality window_assert_abort:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  active_inst fn inst s /\ MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  step_inst 0 unit.cu_context inst s = Abort ab post /\ s.vs_requests <<= RQ ==>
  ?steps. window_exit env own RQ SZ rq RD p (sym_steps_own p env own steps ss)
Proof
  strip_tac >>
  `inst.inst_opcode <> INVOKE /\ source_memory_reads_disjoint cpl inst s /\
    context_source_memory_writes_disjoint cpl inst s` by
    fs[MEM, source_memory_reads_disjoint_def, source_memory_read_ranges_def,
       context_source_memory_writes_disjoint_def, codegenRelTheory.source_memory_write_ranges_def] >>
  drule_all (SIMP_RULE bool_ss [sym_steps_mode_def]
    (Q.INST [`allow_own` |-> `T`] (SPEC_ALL request_cut_symbolic_active_abort_terminal_own))) >>
  disch_then (qx_choosel_then [`steps`, `out`] strip_assume_tac) >>
  fs[active_frame_symbolic_plan_own_def, sym_frame_inv_own_def, focus_s7_symbolic_context_own_def] >>
  drule_all installed_symbolic_terminal >> strip_tac >>
  qexists_tac `steps` >>
  Cases_on `sym_steps_own p env own steps ss` >>
  gvs[sym_terminal_def, sym_result_rel_def, asm_result_sym_def] >>
  imp_res_tac sym_obs_requests_returndata >> fs[sym_init_def]
QED

Triviality window_assert_step:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx < j /\
  inst_wf inst /\ MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  create_halt_run M fn bb j tv (window_state n pad s) /\ s.vs_requests <<= RQ ==>
  (?steps. window_exit env own RQ SZ rq RD p (sym_steps_own p env own steps ss)) \/
  (?steps a' ss'.
    create_halt_run M fn bb j tv (window_state n pad (next_inst s)) /\
    sym_steps_own p env own steps ss = SymOK ss' /\
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn (next_inst s) a'
      ra rest mem0 ret srest labs ss')
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all window_lookup_active >> strip_tac >>
  `get_instruction bb (window_state n pad s).vs_inst_idx = SOME inst /\
    (window_state n pad s).vs_inst_idx <> j` by simp[] >>
  drule_all pin_run_assert >> strip_tac >>
  `!e. step_inst_base inst (window_state n pad s) <> Error e` by
    (rpt strip_tac >>
     qpat_x_assum `create_halt_run M fn bb j tv (window_state n pad s)`
       (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
     fs[block_step_def, LET_THM]) >>
  `?assert_arg. inst.inst_operands = [assert_arg]` by
    (fs[MEM, inst_wf_def] >> Cases_on `inst.inst_operands` >> fs[]) >>
  rename1 `inst.inst_operands = [assert_arg]` >>
  `?v. eval_operand assert_arg s = SOME v` by
    (Cases_on `eval_operand assert_arg s` >> simp[] >>
     qpat_x_assum `!e. step_inst_base inst _ <> Error e`
       (qspec_then `"undefined operand"` mp_tac) >>
     fs[MEM, step_inst_base_opcode_eqs, operand_outcomes_update, gas_eval_operand,
        venom_state_fupdcanon]) >>
  `inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
    Eff_MEMORY NOTIN write_effects inst.inst_opcode /\
    source_memory_reads_disjoint cpl inst s` by
    fs[MEM, is_terminator_def, write_effects_def, empty_effects_def,
       source_memory_reads_disjoint_def, source_memory_read_ranges_def] >>
  Cases_on `v = 0w`
  >- (disj1_tac >>
      `?ab post. step_inst 0 unit.cu_context inst s = Abort ab post` by
        fs[MEM, step_inst_base_opcode_eqs, step_inst_non_invoke] >>
      drule_all window_assert_abort >> simp[]) >>
  disj2_tac >>
  `step_inst 0 unit.cu_context inst s = OK s` by
    fs[MEM, step_inst_base_opcode_eqs, step_inst_non_invoke] >>
  drule_all window_nonreading_guard >> disch_then (qspec_then `lo` strip_assume_tac) >>
  drule_all window_symbolic_ordinary_step >> strip_tac >>
  qexistsl_tac [`steps`, `a'`, `ss'`] >>
  fs[next_inst_def, venom_state_fupdcanon, ADD1]
QED

Triviality window_create_request_from_prefix:
  asm_sym_rel_own lo p env own mid c /\
  venom_asm_terminal_rel s mid /\
  context_memory_rel cpl s.vs_memory mid.as_memory /\
  (!b. b IN FDOM c.sym_mem_labels ==> context_spill_byte cpl b) /\
  (!b. w2n off <= b /\ b < w2n off + w2n SZ ==> ~context_spill_byte cpl b) ==>
  asm_create_request (c.sym_base with as_stack := args) value
    (w2n off) (w2n SZ) salt =
  venom_create_request (window_state n pad s) value off SZ salt
Proof
  strip_tac >>
  `~mem_labels_hit c.sym_mem_labels (in_mem_range (w2n off) (w2n SZ))` by
    (simp[mem_labels_hit_def, in_mem_range_def] >> metis_tac[ADD_COMM]) >>
  `asm_create_request (c.sym_base with as_stack := args) value
      (w2n off) (w2n SZ) salt =
    asm_create_request mid value (w2n off) (w2n SZ) salt` by
    (irule (SIMP_RULE bool_ss [asm_sym_rel_core_own]
       (Q.SPEC `lo` related_create_request_core
        |> Q.SPEC `\code. asm_data_env_lo_ok lo p env own /\ code = own`)) >>
     simp[] >> metis_tac[]) >>
  simp[] >>
  `read_memory (w2n off) (w2n SZ) (window_state n pad s) =
    TAKE (w2n SZ) (DROP (w2n off)
      (asm_expand_memory (w2n off + w2n SZ) mid.as_memory))` by
    (simp[read_memory_def, venom_returndata_read_byte, expanded_slice_padded_range] >>
     irule GENLIST_CONG >> simp[] >> fs[context_memory_rel_def] >>
     rpt strip_tac >> first_x_assum irule >> first_x_assum irule >> decide_tac) >>
  fs[asm_create_request_def, venom_create_request_def, venom_asm_terminal_rel_def,
    read_memory_def, venom_returndata_read_byte, expanded_slice_padded_range]
QED

Triviality window_create_record_at:
  asm_sym_rel_own lo p env own mid c /\
  venom_asm_terminal_rel s mid /\
  context_memory_rel cpl s.vs_memory mid.as_memory /\
  (!b. b IN FDOM c.sym_mem_labels ==> context_spill_byte cpl b) /\
  (!b. w2n off <= b /\ b < w2n off + w2n SZ ==> ~context_spill_byte cpl b) /\
  mid.as_outcomes = s.vs_outcomes /\ n < LENGTH s.vs_outcomes /\
  asm_block_at p mid.as_pc [AsmOp (if salt = NONE then "CREATE" else "CREATE2")] /\
  c.sym_stack = Val value :: Val off :: Val SZ :: ((case salt of NONE => tail | SOME x => Val x::tail)) ==>
  window_exit env own s.vs_requests SZ
    (venom_create_request (window_state n pad s) value off SZ salt)
    s.vs_gas_readings p (SymOK c) \/
  (?out. sym_steps_own p env own 1 c = SymFault out /\
    out.sym_base.as_requests = s.vs_requests)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all window_create_request_from_prefix >>
  disch_then (qspecl_then [`value`, `salt`, `pad`, `n`] assume_tac) >>
  `c.sym_base.as_pc = mid.as_pc /\ c.sym_base.as_call_ctx = mid.as_call_ctx /\
    c.sym_base.as_outcomes = s.vs_outcomes /\
    c.sym_base.as_requests = s.vs_requests /\ c.sym_base.as_gas_readings = s.vs_gas_readings` by
    fs[asm_sym_rel_own_def, venom_asm_terminal_rel_def] >>
  Cases_on `salt` >>
  fs[asm_block_at_cons] >>
  `s.vs_outcomes <> []` by (strip_tac >> fs[]) >>
  `~mem_labels_hit c.sym_mem_labels (in_mem_range (w2n off) (w2n SZ))` by
    (simp[mem_labels_hit_def, in_mem_range_def] >> metis_tac[ADD_COMM]) >>
  Cases_on `mid.as_call_ctx.cc_static \/ w2n SZ > 2 * max_code_size` >>
  PURE_REWRITE_TAC [numLib.num_CONV ``1:num``] >>
  simp[sym_steps_own_def, sym_step_own_def, sym_step_op_own_def, sym_step_op_def,
       asmSemTheory.dup_table_def, asmSemTheory.swap_table_def] >>
  simp[sym_step_concrete_def, asm_op_arity_def, asm_op_arity_table_def,
       OPT_MMAP_def, sval_val_def] >>
  simp[asm_op_mem_reads_def, asmSemTheory.log_table_def] >>
  simp[asm_step_op_def, asm_step_arith_def, asm_step_compare_def, asm_step_bitwise_def] >>
  simp[asm_step_memory_def, asm_step_control_def, asm_step_extcall_def] >>
  simp[asm_exec_create_def, asm_exec_create2_def, asm_consume_create_outcome_def,
       sym_lift_def, asm_next_def, record_request_def] >>
  pairarg_tac >> simp[] >>
  pairarg_tac >> simp[]
QED

Triviality window_create_args:
  MEM inst.inst_opcode [CREATE; CREATE2] /\ inst_wf inst /\
  source_memory_reads_disjoint cpl inst s /\
  eval_operand (EL 0 inst.inst_operands) s = SOME value /\
  eval_operand (EL 1 inst.inst_operands) s = SOME off /\
  eval_operand (EL 2 inst.inst_operands) s = SOME SZ /\
  step_inst 0 ctx inst (window_state n pad s) = Abort ab u ==>
  ?salt.
    eval_operands (REVERSE (compute_operands inst)) s =
      SOME (value :: off :: SZ :: (case salt of NONE => [] | SOME x => [x])) /\
    (if inst.inst_opcode = CREATE then NONE else eval_operand (EL 3 inst.inst_operands) s) = salt /\
    venom_to_evm_name inst.inst_opcode = SOME (if salt = NONE then "CREATE" else "CREATE2") /\
    !b. w2n off <= b /\ b < w2n off + w2n SZ ==> ~context_spill_byte cpl b
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM inst.inst_opcode [REVERT; INVALID; CREATE; CREATE2; RETURNDATACOPY;
    CALL; STATICCALL; DELEGATECALL] /\ inst.inst_opcode <> INVALID` by fs[MEM] >>
  drule_all regular_abort_operand_order >> strip_tac >>
  drule_all regular_abort_source_arguments >> strip_tac >>
  qpat_x_assum `MEM inst.inst_opcode [REVERT; INVALID; CREATE; CREATE2; RETURNDATACOPY;
    CALL; STATICCALL; DELEGATECALL]` kall_tac >>
  gvs[MEM, gas_eval_operands, eval_operands_outcomes_update] >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  gvs[eval_operands_def, AllCaseEqs()] >>
  simp[venom_to_evm_name_def] >>
  gvs[source_memory_reads_disjoint_def, source_memory_read_ranges_def,
     memory_range_of_operands_def] >>
  simp[context_spill_byte_def] >>
  rpt strip_tac >>
  Cases_on `MEM r cpl.cp_regions` >> simp[] >>
  qpat_x_assum `!r. MEM r _ ==> _` (qspec_then `r` mp_tac) >>
  asm_rewrite_tac[] >> decide_tac
QED

Triviality window_create_exit:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\ code_labels_agree p lo /\
  focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx = j /\
  create_halt_run (window_pin (window_pred cpl) j RQ SZ rq RD0)
    fn bb j tv (window_state n pad s) /\ n < LENGTH s.vs_outcomes ==>
  ?steps. window_exit env own RQ SZ rq s.vs_gas_readings p
    (sym_steps_own p env own steps ss)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `w = window_state n pad s` >>
  `w.vs_inst_idx = j /\ get_instruction bb w.vs_inst_idx = SOME inst` by
    fs[Abbr `w`] >>
  drule_all pin_run_terminal >>
  disch_then (fn th =>
    let val [opcode, clean, pred, stop] = CONJUNCTS th in
      map_every assume_tac [opcode, clean, pred] >>
      qx_choose_then `u` assume_tac stop
    end) >>
  `~decode_read_at fn inst w` by
    (strip_tac >> drule decode_read_at_opcode >> fs[MEM]) >>
  `source_memory_reads_disjoint cpl inst s /\ s.vs_requests = RQ /\
    eval_operand (EL 2 inst.inst_operands) s = SOME SZ /\
    ?value off. eval_operand (EL 0 inst.inst_operands) s = SOME value /\
      eval_operand (EL 1 inst.inst_operands) s = SOME off /\
      venom_create_request w value off SZ
        (if inst.inst_opcode = CREATE then NONE else eval_operand (EL 3 inst.inst_operands) s) = rq` by
    (qpat_x_assum `(\fn inst s. _) fn inst w` (mp_tac o BETA_RULE) >>
     fs[Abbr `w`, operand_outcomes_update, venom_create_request_def, read_memory_def,
        SIMP_RULE (srw_ss()) [] window_pred_transport]) >>
  `inst.inst_opcode <> INVOKE /\ ~is_commutative inst.inst_opcode` by
    fs[MEM, is_commutative_def] >>
  `step_inst 0 unit.cu_context inst (window_state n pad s) = Abort ExHalt_abort u` by
    (qpat_x_assum `block_step bb w = _` mp_tac >>
     simp[block_step_def, AllCaseEqs(), step_inst_non_invoke, Abbr `w`]) >>
  drule_all window_lookup_active >> strip_tac >>
  qpat_x_assum `focus_s7_symbolic_context_own _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [focus_s7_symbolic_context_own_def]) >>
  qpat_x_assum `active_frame_symbolic_plan_own _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [active_frame_symbolic_plan_own_def]) >>
  drule_all body_plan_active_inst_reloc >> strip_tac >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule body_plan_inv_facts_reloc >> strip_tac >>
  drule_all body_plan_inv_static_reloc >> strip_tac >>
  drule_all body_plan_inv_step_reloc >> strip_tac >>
  drule_all body_operands_le_16 >> strip_tac >>
  drule body_plan_inv_equiv_reloc >> disch_then drule >> disch_then drule >> strip_tac >>
  qhdtm_assum `body_plan_inv_reloc` (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_def]) >>
  `fn_shape_ok fn /\ label_positions_ok inst` by
    (fs[unit_shape_ok_def, fn_shape_ok_def, inst_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  `ssa_form fn` by fs[codegen_ready_fn_def] >>
  drule_all window_create_args >> strip_tac >>
  qabbrev_tac `name = if salt = NONE then "CREATE" else "CREATE2"` >>
  `~is_pre_codegen_opcode inst.inst_opcode /\ ~is_param_opcode inst.inst_opcode /\
   inst.inst_opcode <> OFFSET /\ inst.inst_opcode <> NOP /\ inst.inst_opcode <> JMP` by
    fs[MEM, is_pre_codegen_opcode_def, is_param_opcode_def, is_unlowered_fmp_opcode_def,
       is_raw_fmp_opcode_def, is_unlowered_internal_call_opcode_def] >>
  rename1 `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = SOME (ops,final)` >>
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_inst_plan_def] >> disch_then assume_tac >>
  drule_all regular_plan_selected_prefix >> strip_tac >>
  `selected = compute_operands inst` by metis_tac[] >>
  `emitted.ps_alloc = arranged.ps_alloc` by simp[emit_output_fold_alloc] >>
  `emitted.ps_alloc.sa_spill_base = final.ps_alloc.sa_spill_base /\
    emitted.ps_alloc.sa_next_offset <= final.ps_alloc.sa_next_offset` by
    (drule_all regular_postfix_alloc_frame >> simp[]) >>
  `arranged.ps_alloc.sa_spill_base = final.ps_alloc.sa_spill_base /\
   arranged.ps_alloc.sa_next_offset <= final.ps_alloc.sa_next_offset /\
   PERM (compute_operands inst) selected /\
   LENGTH (compute_operands inst) <= LENGTH prepared.ps_stack` by gvs[] >>
  `(!n a sa sa'. asm_sym_rel_own lo p env own a sa /\
    sym_steps_own p env own n sa = SymOK sa' ==>
    ?a'. asm_steps lo (build_offset_to_pc p) p n a = AsmOK a' /\
      asm_sym_rel_own lo p env own a' sa')` by
    metis_tac[SIMP_RULE bool_ss [sym_steps_mode_def]
      (Q.INST [`allow_own` |-> `T`] asm_sym_steps_mode_sim)] >>
  `!l. ~MEM (Label l) (compute_operands inst)` by
    (`~MEM inst.inst_opcode [JMP; JNZ; PHI; INVOKE; ADD; CODECOPY]` by fs[MEM] >>
     drule_all label_positions_ok_other >>
     simp[EVERY_MEM] >> metis_tac[compute_operands_labels, is_label_operand_def]) >>
  fs[sym_frame_inv_own_def] >>
  mp_tac (SIMP_RULE bool_ss [asm_sym_rel_core_own, sym_steps_mode_def]
    (Q.INST [`allow_own` |-> `T`,
      `code_ok` |-> `\code. asm_data_env_lo_ok lo p env own /\ code = own`,
      `prog` |-> `p`, `cplan` |-> `cpl`, `vs` |-> `s`, `st` |-> `a`,
      `ctx` |-> `unit.cu_context`, `opc` |-> `inst.inst_opcode`,
      `operands` |-> `compute_operands inst`,
      `suffix` |-> `[SOEmit name] ++ popops ++ optops`,
      `spillbase` |-> `spill_base`, `o2pc` |-> `build_offset_to_pc p`,
      `labs0` |-> `labs`,
      `nl` |-> `live_vars_at liveness bb'.bb_label (k + 1)`]
       (SPEC_ALL sym_frame_entry_selected_prefix_sim_marked_mode_conditional))) >>
  (impl_tac >-
    (gvs[] >> rpt conj_tac
     >- (qpat_assum `!n a sa sa'. _` (mp_tac o BETA_RULE) >> BETA_TAC >> simp[])
     >> qpat_assum `!op at. _ ==> operand_val _ _ _ = _` (mp_tac o BETA_RULE) >>
     BETA_TAC >> simp[]) >>
   disch_then strip_assume_tac) >>
  `asm_block_at p mid.as_pc [AsmOp name]` by
    (qpat_assum `asm_block_at p (pc0 + _) _` mp_tac >>
     PURE_REWRITE_TAC [execute_plan_append, execute_plan_singleton, exec_stack_op_def] >>
     PURE_REWRITE_TAC [asm_block_at_append] >>
     qpat_assum `mid.as_pc = _` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `a.as_pc = _` (fn th => PURE_REWRITE_TAC [th, execute_plan_append]) >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `EVERY (\op. op <> dead_stack_marker) (compute_operands inst)` by
    (simp[EVERY_MEM] >>
     qpat_assum `EVERY _ (compute_operands inst)`
       (qspec_then `dead_stack_marker` mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  mp_tac (SIMP_RULE bool_ss [asm_sym_rel_core_own, COND_CLAUSES]
    (Q.INST [`allow_own` |-> `T`,
      `code_ok` |-> `\code. asm_data_env_lo_ok lo p env own /\ code = own`,
      `ctx` |-> `unit.cu_context`, `cplan` |-> `cpl`,
      `m` |-> `a.as_memory`, `vs` |-> `s`, `ss` |-> `ss_mid`,
      `tail` |-> `stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack`,
      `values` |-> `value::off::SZ::(case salt of NONE => [] | SOME x => [x])`]
      terminal_arranged_word_stack_mode)) >>
  (impl_tac >- gvs[MEM] >> disch_then strip_assume_tac) >>
  `mid.as_outcomes = s.vs_outcomes /\
    (!b. b IN FDOM ss_mid.sym_mem_labels ==> context_spill_byte cpl b)` by
    fs[venom_asm_rel_def, frame_view_def, sym_kinds_ok_def] >>
  `?stack_tail. ss_mid.sym_stack =
      Val value::Val off::Val SZ::
        (case salt of NONE => stack_tail | SOME x => Val x::stack_tail)` by
    (Cases_on `salt` >> simp[] >> metis_tac[]) >>
  `venom_create_request (window_state n pad s) value off SZ salt = rq` by
    (qpat_assum `venom_create_request w value off SZ salt = rq` mp_tac >>
     BETA_TAC >> simp_tac bool_ss [Abbr `w`, venom_state_fupdcanon]) >>
  (mp_tac (Q.INST [
     `mid` |-> `mid with as_stack := mid.as_stack ++ rest`,
     `c` |-> `ss_mid`, `tail` |-> `stack_tail`] window_create_record_at) >>
   impl_tac >- gvs[Abbr `name`, ADD_COMM] >>
   disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
   >- (qexists_tac `LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops))` >>
       qpat_assum `window_exit env own _ _ _ _ p (SymOK ss_mid)` (mp_tac o BETA_RULE) >>
       BETA_TAC >> fs[]) >>
   qexists_tac `LENGTH (execute_plan cpl.cp_initial_fmp (iops ++ rops)) + 1` >>
   simp[sym_steps_own_add])
QED

Overload window_fields[local] =
  ``\bb j s (SZ:bytes32) (rq:call_request) RD SZ0 rq0.
      window_gas_count bb j s <= LENGTH s.vs_gas_readings ==>
      SZ = SZ0 /\ rq = rq0 /\ RD = DROP (window_gas_count bb j s) s.vs_gas_readings``

Triviality window_fields_step:
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx < j /\
  t.vs_inst_idx = SUC s.vs_inst_idx /\
  (inst.inst_opcode = GAS ==> s.vs_gas_readings <> []) /\
  t.vs_gas_readings = DROP (if inst.inst_opcode = GAS then 1 else 0) s.vs_gas_readings /\
  window_fields bb j s SZ rq RD SZ0 rq0 ==>
  window_fields bb j t SZ rq RD SZ0 rq0
Proof
  strip_tac >> drule_all window_gas_count_step >> strip_tac >>
  Cases_on `inst.inst_opcode = GAS` >> fs[] >>
  Cases_on `s.vs_gas_readings` >> fs[] >>
  simp[DROP_DROP_T, ADD_COMM]
QED

Triviality window_trace_done:
  Exit p (sym_steps_own p env own steps ss) ==>
  asm_own_read_trace Exit (\a. T) p env own ht ss
Proof
  strip_tac >> irule asm_own_read_trace_mono >> qexists_tac `0` >>
  simp[asm_own_read_trace_def] >> qexists_tac `steps` >> simp[]
QED

Triviality window_trace_follow:
  sym_steps_own p env own steps ss = SymOK ss' /\
  asm_own_read_trace Exit (\a. T) p env own h ss' /\ h <= ht ==>
  asm_own_read_trace Exit (\a. T) p env own ht ss
Proof
  metis_tac[asm_own_read_trace_prepend, asm_own_read_trace_mono]
QED

Theorem window_active_trace:
  EVERY inst_wf bb.bb_instructions /\
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  n < LENGTH s.vs_outcomes /\
  create_halt_run (window_pin (window_pred cpl) j RQ SZ0 rq0 RD0)
    fn bb j tv (window_state n pad s) /\
  window_fields bb j s SZ rq RD SZ0 rq0 ==>
  asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own
    (SUC (j - s.vs_inst_idx)) ss
Proof
  map_every qid_spec_tac [`tv`,`n`,`ss`,`a`] >>
  measureInduct_on `j - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule create_halt_run_index_le >> simp[NoAsms] >> strip_tac >>
  drule pin_run_fetch >> simp[NoAsms] >> disch_then (qx_choose_then `inst` assume_tac) >>
  drule_all window_lookup_active >> strip_tac >>
  drule_all window_step_fetch >> strip_tac >>
  drule_all window_pin_observations >> disch_then (assume_tac o CONJUNCT1) >>
  `s.vs_requests <<= RQ` by fs[] >>
  Cases_on `s.vs_inst_idx = j`
  >- (`SZ = SZ0 /\ rq = rq0 /\ RD = s.vs_gas_readings` by fs[] >>
      drule_all window_create_exit >> disch_then (qx_choose_then `steps` assume_tac) >>
      irule window_trace_done >> qexists_tac `steps` >> fs[]) >>
  `s.vs_inst_idx < j` by decide_tac >>
  `!t b bs m ts.
    t.vs_inst_idx = SUC s.vs_inst_idx /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    m < LENGTH t.vs_outcomes /\
    create_halt_run (window_pin (window_pred cpl) j RQ SZ0 rq0 RD0) fn bb j ts
      (window_state m pad t) /\
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn t b ra rest mem0
      ret srest labs bs /\ window_fields bb j t SZ rq RD SZ0 rq0 ==>
    asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own
      (j - s.vs_inst_idx) bs` by
    (rpt gen_tac >> strip_tac >>
     first_x_assum (qspec_then `t.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `t` mp_tac) >> asm_rewrite_tac[] >>
     disch_then (qspecl_then [`b`,`bs`,`m`,`ts`] mp_tac) >> asm_rewrite_tac[] >>
     `SUC (j - SUC s.vs_inst_idx) = j - s.vs_inst_idx` by decide_tac >> fs[]) >>
  `!steps t b bs m ts.
    t.vs_inst_idx = SUC s.vs_inst_idx /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    m < LENGTH t.vs_outcomes /\
    create_halt_run (window_pin (window_pred cpl) j RQ SZ0 rq0 RD0) fn bb j ts
      (window_state m pad t) /\
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn t b ra rest mem0
      ret srest labs bs /\
    (inst.inst_opcode = GAS ==> s.vs_gas_readings <> []) /\
    t.vs_gas_readings = DROP (if inst.inst_opcode = GAS then 1 else 0) s.vs_gas_readings /\
    sym_steps_own p env own steps ss = SymOK bs ==>
    asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own
      (SUC (j - s.vs_inst_idx)) ss` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`bb` |-> `bb`, `t` |-> `t`, `s` |-> `s`,
       `inst` |-> `inst`, `j` |-> `j`, `SZ` |-> `SZ`, `rq` |-> `rq`,
       `RD` |-> `RD`, `SZ0` |-> `SZ0`, `rq0` |-> `rq0`] window_fields_step) >>
     asm_rewrite_tac[] >> disch_tac >>
     qpat_assum `!t b bs m ts. _ ==> _` (qspecl_then [`t`,`b`,`bs`,`m`,`ts`] mp_tac) >>
     fs[] >> strip_tac >>
     irule window_trace_follow >>
     qexistsl_tac [`j - s.vs_inst_idx`,`bs`,`steps`] >> simp[]) >>
  Cases_on `inst.inst_opcode = GAS` >- suspend "gas" >>
  Cases_on `MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >- suspend "assert" >>
  Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` >- suspend "read" >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; GAS; ASSERT; ASSERT_UNREACHABLE]` by
    fs[MEM] >>
  drule_all window_other_step >> strip_tac >>
  qpat_assum `!steps t b bs m ts. _ ==> _`
    (qspecl_then [`steps`,`s'`,`a'`,`ss'`,`m`,`ts`] mp_tac) >>
  impl_tac >-
    (fs[] >> qpat_assum `create_halt_run _ _ _ _ ts _` mp_tac >>
     qpat_assum `s'.vs_gas_readings = s.vs_gas_readings` (PURE_REWRITE_TAC o single) >> BETA_TAC >> simp[]) >>
  BETA_TAC >> simp[]
QED

Resume window_active_trace[gas]:
  qabbrev_tac `w = window_state n pad s` >>
  Cases_on `s.vs_gas_readings`
  >- (drule_all create_window_gas_stop >> strip_tac >>
      irule window_trace_done >> qexists_tac `0` >> simp[sym_steps_own_def]) >>
  rename1 `s.vs_gas_readings = value::readings` >>
  `?out. inst.inst_outputs = [out]` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_outputs` >> fs[]) >>
  drule_all create_window_gas_step >> disch_then (qspecl_then [`pad`,`n`] strip_assume_tac) >>
  `w = window_state n pad s` by fs[Abbr `w`, venom_state_fupdcanon] >>
  `get_instruction bb w.vs_inst_idx = SOME inst /\ w.vs_inst_idx <> j /\
    ~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` by simp[MEM] >>
  `block_step bb w =
      (OK (window_state n pad (next_inst (update_var out value (s with vs_gas_readings := readings)))),F)` by
    metis_tac[] >>
  drule_all pin_run_plain >> strip_tac >>
  `u = window_state n pad (next_inst (update_var out value (s with vs_gas_readings := readings)))` by
    (qpat_x_assum `block_step bb w = (OK u,F)` mp_tac >> asm_rewrite_tac[] >> simp[]) >>
  pop_assum SUBST_ALL_TAC >>
  qpat_assum `!steps t b bs m ts. _ ==> _`
    (qspecl_then [`steps`,`next_inst (update_var out value (s with vs_gas_readings := readings))`,
                  `a'`,`ss'`,`n`,`ts`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> BETA_TAC >> simp[next_inst_def, update_var_def, ADD1]) >>
  BETA_TAC >> simp[]
QED

Resume window_active_trace[assert]:
  drule_all window_assert_step >>
  disch_then (qspecl_then [`rq`,`SZ`,`RD`]
    (DISJ_CASES_THEN2 (qx_choose_then `steps` assume_tac) strip_assume_tac))
  >- (irule window_trace_done >> qexists_tac `steps` >> fs[]) >>
  qpat_assum `!steps t b bs m ts. _ ==> _`
    (qspecl_then [`steps`,`next_inst s`,`a'`,`ss'`,`n`,`tv`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> BETA_TAC >> simp[next_inst_def, ADD1]) >>
  BETA_TAC >> simp[]
QED

Resume window_active_trace[read]:
  Cases_on `source_memory_reads_disjoint cpl inst s`
  >- (SUBGOAL_THEN
        ``(\fn inst s. window_pin (window_pred cpl) j RQ SZ0 rq0 RD0 fn inst s)
          fn inst (window_state n pad s)`` ASSUME_TAC
      >- (simp[] >> metis_tac[SIMP_RULE (srw_ss()) [] window_pred_transport]) >>
      drule_all create_window_covered_read >> strip_tac >>
      qpat_assum `!steps t b bs m ts. _ ==> _`
        (qspecl_then [`steps`,`s'`,`a'`,`ss'`,`n`,
          `if ?x. MEM (Var x) inst.inst_operands /\ x IN tv
            then tv UNION set inst.inst_outputs else tv`] mp_tac) >>
      simp[]) >>
  Cases_on `decode_read_at fn inst s`
  >- (`asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own 1 ss` by
        (irule create_window_decode_read >> simp[] >>
         metis_tac[]) >>
      irule asm_own_read_trace_mono >> qexists_tac `1` >>
      qpat_assum `asm_own_read_trace _ _ _ _ _ 1 _` (mp_tac o SIMP_RULE (srw_ss()) []) >> simp[]) >>
  SUBGOAL_THEN
    ``~(\fn inst s. window_pin (window_pred cpl) j RQ SZ0 rq0 RD0 fn inst s)
      fn inst (window_state n pad s)`` ASSUME_TAC
  >- (simp[] >> metis_tac[SIMP_RULE (srw_ss()) [] window_pred_transport]) >>
  mp_tac (Q.INST [
    `M` |-> `\fn inst s. window_pin (window_pred cpl) j RQ SZ0 rq0 RD0 fn inst s`,
    `Exit` |-> `window_exit env own RQ SZ rq RD`,
    `h` |-> `j - s.vs_inst_idx`] create_window_uncovered_read) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (fn th =>
    SUBGOAL_THEN (fst (dest_imp (concl th)))
      (fn premise => mp_tac (MATCH_MP th premise)))
  >| [ALL_TAC, BETA_TAC >> simp[]] >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!t b bs m ts. _ ==> _`
    (qspecl_then [`update_var out w s with vs_inst_idx := SUC s.vs_inst_idx`,
                  `a'`,`ss'`,`n`,`out INSERT tv`] mp_tac) >>
  impl_tac >-
    (conj_tac >- simp[update_var_def] >>
     conj_tac >- fs[update_var_def] >>
     conj_tac >- fs[update_var_def] >>
     qpat_assum `create_halt_run _ _ _ _ (out INSERT tv) _` (fn th => simp[th]) >>
     mp_tac (Q.INST [`t` |-> `update_var out w s with vs_inst_idx := SUC s.vs_inst_idx`]
       window_fields_step) >>
     asm_rewrite_tac[] >> simp[update_var_def]) >>
  BETA_TAC >> simp[]
QED
Finalise window_active_trace[local]

Triviality window_entry_trace:
  EVERY inst_wf bb.bb_instructions /\
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  entry_frame_symbolic_plan_own lo env own rp unit cpl p fn entry s a
    ra pc_ret rest mem0 ret srest labs ss /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  n < LENGTH s.vs_outcomes /\
  create_halt_run (window_pin (window_pred cpl) j RQ SZ0 rq0 RD0)
    fn bb j tv (window_state n pad s) /\
  window_fields bb j s SZ rq RD SZ0 rq0 ==>
  asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own
    (SUC (j - s.vs_inst_idx)) ss
Proof
  qid_spec_tac `tv` >>
  measureInduct_on `j - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_inst_idx <= LENGTH (get_params (HD fn.fn_blocks).bb_instructions)` by
    fs[entry_frame_symbolic_plan_own_def, entry_frame_plan_reloc_def] >>
  Cases_on `s.vs_inst_idx = LENGTH (get_params (HD fn.fn_blocks).bb_instructions)`
  >- (drule_all (SIMP_RULE bool_ss [sym_steps_mode_def]
        (Q.INST [`allow_own` |-> `T`] (SPEC_ALL entry_frame_symbolic_plan_ready_own))) >>
      strip_tac >>
      drule_all (Q.INST [`SZ` |-> `SZ`, `rq` |-> `rq`, `RD` |-> `RD`] window_active_trace) >>
      strip_tac >> metis_tac[asm_own_read_trace_prepend]) >>
  `s.vs_inst_idx < LENGTH (get_params (HD fn.fn_blocks).bb_instructions)` by decide_tac >>
  drule_all window_entry_next >> strip_tac >>
  first_x_assum (qspec_then `s'.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `s'` mp_tac) >> asm_rewrite_tac[] >>
  disch_then (qspec_then `tv'` mp_tac) >> asm_rewrite_tac[] >>
  disch_then (fn ih =>
    SUBGOAL_THEN (fst (dest_imp (concl ih)))
      (fn walk => assume_tac (MATCH_MP ih walk)))
  >- (qpat_assum `create_halt_run _ _ _ _ tv' _` mp_tac >>
      BETA_TAC >> simp[venom_state_fupdcanon]) >>
  irule asm_own_read_trace_mono >> qexists_tac `SUC (j - SUC s.vs_inst_idx)` >>
  BETA_TAC >> qpat_assum `asm_own_read_trace _ _ _ _ _ _ _` (assume_tac o BETA_RULE) >>
  simp[] >> decide_tac
QED

Triviality window_normal_wf:
  normal_frame_symbolic_plan_own T lo env own rp unit cpl p vs0 es0
    (JointConfig stk PG G tn fn inst s oms om hs h) a ss /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  EVERY inst_wf bb.bb_instructions
Proof
  strip_tac >> drule lookup_block_MEM >> strip_tac >>
  `codegen_ready_fn fn` by
    (fs[normal_frame_symbolic_plan_own_def]
     >- (fs[active_frame_symbolic_plan_own_def] >>
         drule body_plan_inv_facts_reloc >> simp[]) >>
     fs[entry_frame_symbolic_plan_own_def, entry_frame_plan_reloc_def] >>
     metis_tac[body_fn_shape]) >>
  fs[codegen_ready_fn_def] >>
  metis_tac[fn_inst_wf_every_bb]
QED

Triviality window_normal_trace:
  EVERY inst_wf bb.bb_instructions /\
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  normal_frame_symbolic_plan_own T lo env own rp unit cpl p vs0 es0
    (JointConfig stk PG G tn fn inst s oms om hs h) a ss /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  n < LENGTH s.vs_outcomes /\
  create_halt_run (window_pin (window_pred cpl) j RQ SZ0 rq0 RD0)
    fn bb j tv (window_state n pad s) /\
  window_fields bb j s SZ rq RD SZ0 rq0 ==>
  asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own
    (SUC (j - s.vs_inst_idx)) ss
Proof
  strip_tac >> fs[normal_frame_symbolic_plan_own_def]
  >- (drule_all (SIMP_RULE (srw_ss()) [] window_active_trace) >> simp[]) >>
  drule_all (SIMP_RULE (srw_ss()) [] window_entry_trace) >> simp[]
QED

Triviality create_window_induction_proof:
  !rpolicy unit cpl prog lo env vs0 es0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 ast0 ss0 bb j n pad.
  generate_context_plan unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
  codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl /\
  codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
  code_labels_agree prog lo /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  asm_data_env_lo_ok lo prog env vs0.vs_code /\
  focus_s7_symbolic_context_own T unit prog /\
  joint_config_reachable vs0 unit.cu_context (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0) /\
  normal_frame_symbolic_plan_own T lo env vs0.vs_code rpolicy unit cpl prog vs0 es0
    (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0) ast0 ss0 /\
  lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
  create_halt_run (window_pred cpl) fn0 bb j {} (window_state n pad s0) /\
  n < LENGTH s0.vs_outcomes ==>
  (window_gas_count bb j s0 <= LENGTH s0.vs_gas_readings ==>
    ?ht RQ SZ rq RD.
      asm_own_read_trace (window_exit env vs0.vs_code RQ SZ rq RD) (\a. T)
        prog env vs0.vs_code ht ss0 /\
      create_halt_run (window_pin (window_pred cpl) j RQ SZ rq (RD ++ pad))
        fn0 bb j {} (window_state n pad s0)) /\
  (~(window_gas_count bb j s0 <= LENGTH s0.vs_gas_readings) ==>
    ?ht RQ. LENGTH RQ <= LENGTH s0.vs_requests + n /\
      !SZ rq RD. asm_own_read_trace (window_exit env vs0.vs_code RQ SZ rq RD)
        (\a. T) prog env vs0.vs_code ht ss0)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all window_normal_wf >> strip_tac >>
  drule_all create_halt_run_pin >>
  disch_then (qx_choosel_then [`RQ`,`SZ0`,`rq0`,`RD0`] strip_assume_tac) >>
  fs[] >>
  mp_tac (INST [
    ``M:ir_function -> instruction -> venom_state -> bool`` |->
      ``\fn i s. decode_read_at fn i s \/ source_memory_reads_disjoint cpl i s``,
    ``s:venom_state`` |-> ``window_state n pad s0``,
    ``fn:ir_function`` |-> ``fn0:ir_function``,
    ``tv:string set`` |-> ``{}:string set``,
    ``SZ:bytes32`` |-> ``SZ0:bytes32``, ``rq:call_request`` |-> ``rq0:call_request``,
    ``RD:bytes32 list`` |-> ``RD0:bytes32 list``] window_pin_observations) >>
  impl_tac >- simp[venom_state_fupdcanon] >>
  simp[] >> strip_tac >>
  conj_tac >> strip_tac
  >- (qexistsl_tac [`SUC (j - s0.vs_inst_idx)`,`RQ`,`SZ0`,`rq0`,
          `DROP (window_gas_count bb j s0) s0.vs_gas_readings`] >>
      `RD0 = DROP (window_gas_count bb j s0) s0.vs_gas_readings ++ pad` by
        fs[DROP_APPEND1] >>
      conj_tac >-
        (irule (SIMP_RULE (srw_ss()) [] window_normal_trace) >> simp[] >>
         metis_tac[]) >>
      fs[]) >>
  qexistsl_tac [`SUC (j - s0.vs_inst_idx)`,`RQ`] >>
  conj_tac >- fs[LENGTH_TAKE] >>
  rpt gen_tac >>
  irule (SIMP_RULE (srw_ss()) [] window_normal_trace) >> simp[] >> metis_tac[]
QED

Theorem create_window_induction = BETA_RULE create_window_induction_proof
