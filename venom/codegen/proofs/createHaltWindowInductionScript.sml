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
