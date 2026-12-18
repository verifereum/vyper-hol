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
  asmOwnProtectedWithin asmSymWithin asmRunBounded asmSymSemWithin
  asmOwnDecodeReadValue decodeAbortBlock decodeSuffixOwn
  stateFrame createHaltRequestIndependence venomRunBounded
  fnFrameDeepAbort finalizerContractOwn asmSymPcOwn
  fnFrameDeepInst fnFrameDeepGas symControlGasOwn symFrameInstOwn
  symInstDispatchOwn symBumpRunOwn fnPlanPrefix
  contextPlanLayoutProps fnPlanLineageInventory stepWriteFootprintBase
  fnEntryPlan fnEntryStep fnEntryParams symFrameBoundaryOwn codegenEntryFacts venomWfProps
  fnFrameBoundaryEntryParams
  lowerDloadPtrCreateInterfaces[qualified,ignore_grammar]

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

Triviality window_selected_read:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  focus_s7_symbolic_context_own T unit p /\ code_labels_agree p lo /\
  active_inst fn inst s /\ MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] ==>
  ?out pre mid off read_size stk.
    inst.inst_outputs = [out] /\
    sym_steps_own p env own pre ss = SymOK mid /\
    (!i u. i < pre /\ sym_steps_own p env own i ss = SymOK u ==>
      u.sym_base.as_pc < LENGTH p /\
      sym_gas_ok (2 * dimword (:256)) (EL u.sym_base.as_pc p) u.sym_stack) /\
    mid.sym_base.as_pc < LENGTH p /\
    EL mid.sym_base.as_pc p = own_decode_read_opcode read_size /\
    mid.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
    sym_gas_ok (2 * dimword (:256)) (EL mid.sym_base.as_pc p) mid.sym_stack /\
    !w. ?post a' ss'.
      sym_steps_own p env own post (own_decode_read_result off read_size w mid) = SymOK ss' /\
      active_frame_symbolic_plan_own lo env own rp unit cpl p fn
        (update_var out w s with vs_inst_idx := SUC s.vs_inst_idx) a'
        ra rest mem0 ret srest labs ss' /\
      pre + 1 + post <= LENGTH p /\
      (!i u. i < post /\
        sym_steps_own p env own i (own_decode_read_result off read_size w mid) = SymOK u ==>
        u.sym_base.as_pc < LENGTH p /\
        sym_gas_ok (2 * dimword (:256)) (EL u.sym_base.as_pc p) u.sym_stack)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `focus_s7_symbolic_context_own _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [focus_s7_symbolic_context_own_def]) >>
  qpat_x_assum `active_frame_symbolic_plan_own _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [active_frame_symbolic_plan_own_def]) >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`allow_own` |-> `T`]
    (SPEC_ALL read_selected_numeric_own))) >>
  disch_then (qx_choosel_then [`out`, `pre`, `mid`, `off`, `read_size`, `stk`]
    (map_every assume_tac o CONJUNCTS)) >>
  `s.vs_inst_idx = k` by fs[body_plan_inv_reloc_def] >>
  `sym_gas_ok (2 * dimword (:256)) (EL mid.sym_base.as_pc p) mid.sym_stack` by
    (qpat_assum `EL mid.sym_base.as_pc p = _` (PURE_ONCE_REWRITE_TAC o single) >>
     Cases_on `read_size` >>
     simp[NoAsms, own_decode_read_opcode_def, sym_gas_ok_def,
          asm_inst_gas_ok_def, asm_mem_ranges_bounded]) >>
  qexistsl_tac [`out`, `pre`, `mid`, `off`, `read_size`, `stk`] >>
  asm_rewrite_tac[] >>
  conj_tac >- metis_tac[sym_steps_mode_ok, sym_steps_mode_def] >>
  qx_gen_tac `w` >>
  qpat_assum `!w. ?post a' ss'. _` (qspec_then `w`
    (qx_choosel_then [`post`, `a'`, `ss'`] strip_assume_tac)) >>
  qexistsl_tac [`post`, `a'`, `ss'`] >>
  asm_rewrite_tac[] >>
  conj_tac >- metis_tac[sym_steps_mode_ok, sym_steps_mode_def] >>
  simp[active_frame_symbolic_plan_own_def] >>
  qexistsl_tac [`i`, `r`, `liveness`, `dfg`, `cfg`, `ch`, `growth`,
    `spill_base`, `lbl_ctr`, `fn_ops`, `ps_end`, `bb`, `ps_l`, `h`,
    `promised`, `ps_dfs`, `block_ops`, `ps_dfs_after`, `ps_after`,
    `prefix_ops ++ ops'`, `remaining_ops`, `SUC k`, `final`, `pc0`, `pc_ret`] >>
  asm_rewrite_tac[]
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

Triviality window_decode_abort_budget:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  focus_s7_symbolic_context_own T unit p /\ code_labels_agree p lo /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_read_at fn inst s ==>
  sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own (SUC h)
    (SUC ((LENGTH bb.bb_instructions - s.vs_inst_idx) * (LENGTH p + 8))) ss
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  fs[focus_s7_symbolic_context_own_def, active_frame_symbolic_plan_own_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb' /\ s.vs_inst_idx = k` by
    fs[body_plan_inv_reloc_def] >>
  `bb' = bb` by fs[] >> pop_assum SUBST_ALL_TAC >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by
    (qpat_assum `decode_read_at fn inst s` mp_tac >>
     PURE_REWRITE_TAC [decode_read_at_def] >> strip_tac >>
     gvs[get_instruction_def, AllCaseEqs()]) >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule_all (SIMP_RULE bool_ss []
    (Q.INST [`allow_own` |-> `T`] (SPEC_ALL decode_read_selected_numeric_own))) >>
  disch_then (qx_choosel_then [`out`, `n`, `smid`, `off`, `read_size`, `stk`]
    (map_every assume_tac o CONJUNCTS)) >>
  `!w. pure_decode_run (DROP (SUC k) bb.bb_instructions)
    (update_var out w s with vs_inst_idx := SUC k)` by
    (drule_all decode_read_suffix >>
     disch_then (qspecl_then [`0`,`unit.cu_context`]
       (qx_choosel_then [`dest`,`value`] strip_assume_tac)) >> gvs[]) >>
  qabbrev_tac `d = LENGTH (DROP (SUC k) bb.bb_instructions)` >>
  `LENGTH bb.bb_instructions - s.vs_inst_idx = SUC d` by
    (fs[Abbr `d`, LENGTH_DROP] >> decide_tac) >>
  qabbrev_tac `limit = SUC ((LENGTH p + 8) * SUC d)` >>
  `n < limit` by
    (qpat_assum `!w. ?m b bs. _` (qspec_then `w:bytes32` strip_assume_tac) >>
     qunabbrev_tac `limit` >> PURE_REWRITE_TAC [MULT_CLAUSES] >> decide_tac) >>
  `sym_steps_own p env own n ss = SymOK smid` by
    metis_tac[sym_steps_mode_ok, sym_steps_mode_def] >>
  `sym_gas_ok (2 * dimword (:256)) (EL smid.sym_base.as_pc p) smid.sym_stack` by
    (qpat_assum `EL smid.sym_base.as_pc p = _` (PURE_ONCE_REWRITE_TAC o single) >>
     Cases_on `read_size` >>
     simp[NoAsms, own_decode_read_opcode_def, sym_gas_ok_def,
          asm_inst_gas_ok_def, asm_mem_ranges_bounded]) >>
  `!j pre. j < n /\ sym_steps_own p env own j ss = SymOK pre ==>
    pre.sym_base.as_pc < LENGTH p /\
    sym_gas_ok (2 * dimword (:256)) (EL pre.sym_base.as_pc p) pre.sym_stack` by
    (qpat_assum `!target_code j pre. j < n /\ _ ==> _` (qspec_then `own` ACCEPT_TAC)) >>
  qpat_assum `LENGTH bb.bb_instructions - s.vs_inst_idx = SUC d`
    (PURE_ONCE_REWRITE_TAC o single) >>
  qunabbrev_tac `limit` >>
  match_mp_tac (Q.INST [`a` |-> `smid`, `n` |-> `n`, `off` |-> `off`,
    `read_size` |-> `read_size`, `stk` |-> `stk`] sym_protected_within_read) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  gen_tac >>
  qpat_assum `!w. ?m b bs. _` (qspec_then `w`
    (qx_choosel_then [`m`,`b`,`bs`] (CONJUNCTS_THEN2 assume_tac strip_assume_tac))) >>
  `sym_run_within_for (sym_step_own p env own)
    (sym_gas_ok (2 * dimword (:256))) (\i. F) p
    (SUC (d * (LENGTH p + 8))) bs` by
    (qunabbrev_tac `d` >>
     qpat_assum `body_plan_inv_reloc rp unit cpl p _ lo _ i fn r liveness dfg cfg ch
       growth spill_base lbl_ctr fn_ops ps_end bb ps_l _ promised ps_dfs block_ops
       ps_dfs_after ps_after _ _ (SUC k) _ pc0 _ b ra pc_ret rest mem0` (fn plan =>
       mp_tac (Q.INST [`ss` |-> `bs`, `xs` |-> `DROP (SUC k) bb.bb_instructions`,
         `allow_own` |-> `T`, `target_code` |-> `own`]
         (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
           (SPEC_ALL decode_suffix_frame_within_own)) plan))) >>
     qpat_assum `!w. pure_decode_run _ _` (qspec_then `w` assume_tac) >>
     simp[]) >>
  `sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h
    (SUC (d * (LENGTH p + 8))) bs` by
    (Cases_on `h` >> simp[sym_protected_within_def]) >>
  irule sym_protected_within_mono >>
  qexists_tac `m + SUC (d * (LENGTH p + 8))` >>
  conj_tac >- (PURE_REWRITE_TAC [MULT_CLAUSES] >> decide_tac) >>
  irule sym_protected_within_prepend >>
  conj_tac >-
    (qpat_assum `!target_code j pre. j < m /\ _ ==> _` (qspec_then `own` ACCEPT_TAC)) >>
  qexists_tac `bs` >>
  simp[] >> metis_tac[sym_steps_mode_ok, sym_steps_mode_def]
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

Triviality window_gas_empty_protected_step:
  ss.sym_base.as_pc < LENGTH p /\ EL ss.sym_base.as_pc p = AsmOp "GAS" /\
  ss.sym_base.as_gas_readings = [] ==>
  ?next.
    sym_steps_own p env own 1 ss = SymOK next /\
    next.sym_stack = Val 0w :: ss.sym_stack /\
    next.sym_base.as_gas_readings = [] /\
    !h fuel. sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h fuel next ==>
      sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h (SUC fuel) ss
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?next. sym_steps_own p env own 1 ss = SymOK next /\
          next.sym_stack = Val 0w :: ss.sym_stack /\ next.sym_base.as_gas_readings = []` by
    (PURE_REWRITE_TAC [numLib.num_CONV ``1:num``] >>
     simp[sym_steps_own_def, sym_step_own_def, sym_step_op_own_def, sym_step_op_def,
          asmSemTheory.dup_table_def, asmSemTheory.swap_table_def] >>
     simp[sym_step_concrete_def, asm_op_arity_def, asm_op_arity_table_def,
          OPT_MMAP_def, asm_op_mem_reads_def, asm_op_mem_writes_def,
          asmSemTheory.log_table_def, mem_labels_hit_def] >>
     simp[asm_step_op_def, asm_step_arith_def, asm_step_compare_def, asm_step_bitwise_def,
          asm_step_memory_def, asm_step_control_def, asm_step_extcall_def,
          asm_step_copy_def, asm_step_context_def, asm_gas_def, asm_push_val_def,
          asm_next_def, sym_lift_def]) >>
  qexists_tac `next` >> simp[] >> rpt strip_tac >>
  `SUC fuel = 1 + fuel` by simp[] >>
  pop_assum (PURE_ONCE_REWRITE_TAC o single) >>
  irule sym_protected_within_prepend >>
  conj_tac >-
    (rpt strip_tac >> `j = 0` by decide_tac >>
     gvs[sym_steps_own_def, sym_gas_ok_def, asm_inst_gas_ok_def, asm_mem_ranges_def]) >>
  qexists_tac `next` >> simp[]
QED

Triviality window_symbolic_gas_prefix:
  asm_static_wf p /\ code_labels_agree p lo /\
  asm_sym_rel_own lo p env own a ss /\
  create_safe_prefix lo (build_offset_to_pc p) p steps a /\
  sym_steps_own p env own steps ss = SymOK ss' ==>
  !j t. j < steps /\ sym_steps_own p env own j ss = SymOK t ==>
    t.sym_base.as_pc < LENGTH p /\
    sym_gas_ok (2 * dimword (:256)) (EL t.sym_base.as_pc p) t.sym_stack
Proof
  rpt strip_tac >>
  `steps = j + SUC (steps - SUC j)` by decide_tac >>
  `sym_steps_own p env own (SUC (steps - SUC j)) t = SymOK ss'` by
    (qpat_assum `steps = j + _` (fn count =>
       qpat_assum `sym_steps_own p env own steps ss = SymOK ss'`
         (mp_tac o CONV_RULE (LAND_CONV (ONCE_REWRITE_CONV [count])))) >>
     simp[sym_steps_own_add]) >>
  pop_assum (mp_tac o ONCE_REWRITE_RULE [sym_steps_own_def]) >>
  IF_CASES_TAC >> gvs[] >>
  Cases_on `sym_step_own p env own (EL t.sym_base.as_pc p) t` >>
  simp[] >> strip_tac >>
  `?b. asm_steps lo (build_offset_to_pc p) p j a = AsmOK b /\
       asm_sym_rel_own lo p env own b t` by
    (irule (SIMP_RULE bool_ss [sym_steps_mode_def]
       (Q.INST [`allow_own` |-> `T`] asm_sym_steps_mode_sim)) >>
     simp[] >> metis_tac[]) >>
  `b.as_pc = t.sym_base.as_pc` by fs[asm_sym_rel_own_def] >>
  `create_safe (EL t.sym_base.as_pc p) b.as_stack` by
    (qpat_assum `create_safe_prefix _ _ _ _ _`
       (mp_tac o Q.SPECL [`j`, `b`] o REWRITE_RULE [create_safe_prefix_def]) >>
     simp[]) >>
  drule create_safe_imp_gas_ok >> strip_tac >>
  mp_tac (SIMP_RULE bool_ss [] (Q.INST [`allow_own` |-> `T`,
    `inst` |-> `EL t.sym_base.as_pc p`, `ss` |-> `t`, `cs` |-> `b`,
    `H` |-> `2 * dimword (:256)`] (SPEC_ALL sym_gas_ok_conc_mode))) >>
  simp[]
QED

Triviality window_body_ordinary_count:
  body_plan_inv_reloc rpolicy unit cpl prog unit.cu_context
    lo (build_offset_to_pc prog)
    i fn r liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end
    bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops
    rest_ops k ps pc0 s ast ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
  ~in_revert_forward fn s /\ step_inst fuel unit.cu_context inst s = OK post /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  focus_s7_symbolic_context_own allow_own unit prog /\
  focus_s7_symbolic_guard_own lo cpl fn inst s /\
  sym_frame_inv_own lo prog env own unit.cu_context cpl fn ret srest labs0 ps ast ss ==>
  ?ops ps' rest' n ast1 ss1.
    generate_inst_plan liveness dfg cfg fn inst
      (live_vars_at liveness bb.bb_label (k + 1)) (bb_is_halting bb)
      (k + 1 < LENGTH bb.bb_instructions /\
       is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
      bb.bb_label ps = SOME (ops, ps') /\
    generate_block_insts_plan liveness dfg cfg fn bb.bb_label
      (bb_is_halting bb) (LENGTH (get_params bb.bb_instructions))
      (LENGTH bb.bb_instructions) (SUC k - LENGTH (get_params bb.bb_instructions))
      (DROP (SUC k - LENGTH (get_params bb.bb_instructions)) (non_param_insts bb))
      ps' = SOME (rest', ps_after) /\ rest_ops = ops ++ rest' /\
    asm_steps lo (build_offset_to_pc prog) prog n ast = AsmOK ast1 /\
    fn_frame_inv unit.cu_context cpl lo fn ra rest mem0 ps' post ast1 /\
    ast1.as_pc = ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) /\
    sym_steps_mode allow_own prog env own n ss = SymOK ss1 /\
    sym_frame_inv_own lo prog env own unit.cu_context cpl fn ret srest labs0 ps' ast1 ss1 /\
    n <= LENGTH prog /\
    (inst_create_size_ok inst s ==> create_safe_prefix lo (build_offset_to_pc prog) prog n ast)
Proof
  strip_tac >>
  fs[focus_s7_symbolic_context_own_def, focus_s7_symbolic_guard_own_def] >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule body_plan_inv_facts_reloc >> strip_tac >>
  drule_all body_plan_inv_step_reloc >> strip_tac >>
  `s.vs_inst_idx = k` by fs[body_plan_inv_reloc_def] >>
  `!j. ~revert_forward_pair bb k j` by
    (fs[in_revert_forward_def, revert_forward_at_def] >> metis_tac[]) >>
  drule_all body_operands_le_16 >> strip_tac >>
  `(inst.inst_opcode = LOG ==>
     ?tc args. inst.inst_operands = Lit tc :: args /\ w2n tc <= 4)` by
    (strip_tac >> drule_all body_log_topics >> Cases_on `inst.inst_operands` >> simp[] >>
     rename1 `head :: tail` >> Cases_on `head` >> simp[] >> metis_tac[]) >>
  drule_all body_plan_inv_static_reloc >> strip_tac >>
  drule body_plan_inv_equiv_reloc >> disch_then drule >> disch_then drule >> strip_tac >>
  `!e. step_inst fuel unit.cu_context inst s <> Error e` by simp[] >>
  drule body_plan_inv_label_resolve_reloc >> disch_then drule >> disch_then drule >>
  disch_then drule >> disch_then drule >> strip_tac >>
  `fn_shape_ok fn` by
    (fs[body_plan_inv_reloc_def, unit_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  `codegen_assembly rpolicy unit = SOME prog /\ code_labels_agree prog lo /\
   dfg = dfg_build_function fn /\
   fn_frame_inv unit.cu_context cpl lo fn ra rest mem0 ps s ast` by
    fs[body_plan_inv_reloc_def] >>
  `sym_data_label prog env "code_end"` by
    metis_tac[symBodyStaticFactsTheory.codegen_sym_code_end_label] >>
  `(MEM (Label "runtime_begin") inst.inst_operands ==>
    sym_data_label prog env "runtime_begin")` by
    metis_tac[symBodyStaticFactsTheory.codegen_sym_runtime_begin_label] >>
  `LENGTH (execute_plan cpl.cp_initial_fmp ops) <= LENGTH prog` by
    (qpat_assum `asm_block_at prog ast.as_pc (execute_plan _ ops)`
       (ACCEPT_TAC o MATCH_MP asm_block_at_length)) >>
  `generate_context_plan unit.cu_context = SOME cpl` by fs[body_plan_inv_reloc_def] >>
  `cpl.cp_initial_fmp < dimword (:256)` by
    (drule generate_context_plan_spill_gap >> simp[]) >>
  `!n cs ss ss'. asm_sym_rel_own lo prog env own cs ss /\
      sym_steps_mode allow_own prog env own n ss = SymOK ss' ==>
      ?cs'. asm_steps lo (build_offset_to_pc prog) prog n cs = AsmOK cs' /\
            asm_sym_rel_own lo prog env own cs' ss'` by
    metis_tac[asm_sym_steps_mode_sim] >>
  Cases_on `inst.inst_opcode = GAS` >- suspend "gas" >>
  suspend "ordinary"
QED

Resume window_body_ordinary_count[gas]:
  `context_spill_step_safe cpl s post` by metis_tac[noninvoke_spill_step_safe] >>
  qspecl_then
    [`fuel`, `unit.cu_context`, `cpl`, `lo`, `build_offset_to_pc prog`, `prog`,
     `liveness`, `dfg`, `cfg`, `fn`, `inst`,
     `live_vars_at liveness bb.bb_label (k + 1)`, `bb_is_halting bb`,
     `k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`,
     `bb.bb_label`, `spill_base`, `ps`, `s`, `ast`, `ops`, `ps'`, `r`, `ra`, `rest`,
     `mem0`] mp_tac gas_inst_frame_sim_owned_deep_exact_reloc >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  disch_then (qspec_then `post` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `ast1` (map_every assume_tac o CONJUNCTS)) >>
  drule_all gasFrameSimTheory.gas_source_shape >> strip_tac >>
  `spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled` by
    fs[generated_plan_state_wf_marked_def] >>
  qpat_assum `sym_frame_inv_own _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [sym_frame_inv_own_def]) >>
  drule_all (SRULE [asm_sym_rel_core_own]
    (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo prog env own /\ code = own`,
      `p` |-> `prog`, `cs` |-> `ast`, `initial_fmp` |-> `cpl.cp_initial_fmp`]
      (SPEC_ALL sym_gas_plan_frame_sim_mode_conditional))) >>
  disch_then (qx_choosel_then [`a2`, `ss'`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`LENGTH (execute_plan cpl.cp_initial_fmp ops)`, `ast1`, `ss'`] >>
  gvs[sym_frame_inv_own_def] >> metis_tac[]
QED

Resume window_body_ordinary_count[ordinary]:
  `inst.inst_opcode = CODESIZE ==> allow_own` by
    (Cases_on `allow_own` >> gvs[] >> metis_tac[symEmitSimTheory.label_flow_inst_not_codesize]) >>
  qspecl_then
    [`fuel`, `unit.cu_context`, `cpl`, `lo`, `build_offset_to_pc prog`, `prog`,
     `liveness`, `dfg`, `cfg`, `fn`, `inst`,
     `live_vars_at liveness bb.bb_label (k + 1)`, `bb_is_halting bb`,
     `k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`,
     `bb.bb_label`, `spill_base`, `ps`, `s`, `ast`, `ops`, `ps'`, `r`, `ra`, `rest`,
     `mem0`] mp_tac gen_inst_frame_sim_deep_count_reloc >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  disch_then (qspec_then `post` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `ast1` (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `n = LENGTH (execute_plan cpl.cp_initial_fmp ops) -
    (if inst.inst_opcode = ASSERT_UNREACHABLE then 1 else 0)` >>
  `!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled` by
    (rpt strip_tac >>
     qpat_x_assum `!op. _ ==> IS_SOME (stack_get_depth _ _) \/ _` mp_tac >>
     simp[stack_get_depth_is_some, FLOOKUP_DEF, COND_RAND]) >>
  `?ss'. sym_steps_mode allow_own prog env own n ss = SymOK ss' /\
    sym_kinds_ok cpl fn ret srest ps' ss' /\
    (!b. context_spill_byte cpl b /\ ~closure_spill_byte unit.cu_context cpl fn.fn_name b ==>
      FLOOKUP ss'.sym_mem_labels b = FLOOKUP labs0 b)` by
    (qunabbrev_tac `n` >>
     Cases_on `inst.inst_opcode = BUMP` >> simp[]
     >- (drule_all_then strip_assume_tac bump_operand_shape >>
         qpat_assum `compute_operands inst = _` (fn eq =>
           qpat_assum `inst.inst_opcode = BUMP` (fn opc =>
             every_assum (assume_tac o PURE_REWRITE_RULE [eq, opc]))) >>
         fs[sym_frame_inv_own_def] >>
         irule (REWRITE_RULE [asm_sym_rel_core_own]
           (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo prog env own /\ code = own`]
             (INST_TYPE [alpha |-> ``:cfg_analysis``]
               sym_bump_inst_symbolic_run_mode_conditional))) >>
         simp[] >>
         conj_tac >- (qexists_tac `r` >> simp[]) >>
         qexistsl_tac [`base_op`, `bb.bb_label`, `cfg`, `ast`, `fuel`, `bb_is_halting bb`,
           `inst`, `liveness`, `lo`, `mem0`, `next`,
           `live_vars_at liveness bb.bb_label (k + 1)`, `ps`, `ptr'`, `ra`, `rest`,
           `spill_base`, `size_op`, `k + 1 < LENGTH bb.bb_instructions /\
             is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`, `s`, `post`] >>
         gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qspecl_then [`allow_own`, `own`, `fuel`, `unit.cu_context`, `cpl`, `lo`,
       `build_offset_to_pc prog`, `prog`, `liveness`, `dfg`, `cfg`, `fn`, `inst`,
       `live_vars_at liveness bb.bb_label (k + 1)`, `bb_is_halting bb`,
       `k + 1 < LENGTH bb.bb_instructions /\
          is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`,
       `bb.bb_label`, `spill_base`, `ps`, `s`, `ast`, `ops`, `ps'`, `r`, `ra`, `rest`,
       `mem0`, `env`, `ret`, `srest`, `labs0`, `ss`]
       mp_tac sym_non_bump_inst_symbolic_run_own >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
     disch_then (qspec_then `post` mp_tac) >> simp[]) >>
  fs[sym_frame_inv_own_def] >>
  drule_all_then strip_assume_tac asm_sym_steps_mode_sim >>
  qexistsl_tac [`n`, `ast1`, `ss'`] >>
  gvs[Abbr `n`] >>
  IF_CASES_TAC >> simp[] >>
  qpat_assum `LENGTH (execute_plan _ _) <= LENGTH prog` mp_tac >> decide_tac
QED
Finalise window_body_ordinary_count

Triviality window_symbolic_ordinary_counted:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
  ~is_terminator inst.inst_opcode /\ ~in_revert_forward fn s /\
  focus_s7_symbolic_guard_own lo cpl fn inst s /\
  step_inst fuel unit.cu_context inst s = OK post ==>
  ?steps a' ss'. sym_steps_own p env own steps ss = SymOK ss' /\
    steps <= LENGTH p /\
    (inst_create_size_ok inst s ==>
     !i u. i < steps /\ sym_steps_own p env own i ss = SymOK u ==>
       u.sym_base.as_pc < LENGTH p /\
       sym_gas_ok (2 * dimword (:256)) (EL u.sym_base.as_pc p) u.sym_stack) /\
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn
      (post with vs_inst_idx := SUC s.vs_inst_idx) a'
      ra rest mem0 ret srest labs ss'
Proof
  strip_tac >> fs[active_frame_symbolic_plan_own_def] >>
  drule_all body_plan_active_inst_reloc >> strip_tac >>
  drule_all window_body_ordinary_count >> strip_tac >>
  `sym_steps_own p env own n ss = SymOK ss1` by fs[sym_steps_mode_def] >>
  `code_labels_agree p lo` by fs[body_plan_inv_reloc_def] >>
  `asm_static_wf p` by fs[focus_s7_symbolic_context_own_def] >>
  `asm_sym_rel_own lo p env own a ss` by fs[sym_frame_inv_own_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ s.vs_inst_idx = k` by
    fs[body_plan_inv_reloc_def] >>
  `!j. ~revert_forward_pair bb k j` by
    fs[in_revert_forward_def, revert_forward_at_def] >>
  drule_all body_plan_advance_reloc >> strip_tac >>
  qexistsl_tac [`n`, `ast1`, `ss1`] >>
  asm_rewrite_tac[] >>
  conj_tac >-
    (strip_tac >>
     `create_safe_prefix lo (build_offset_to_pc p) p n a` by simp[] >>
     match_mp_tac (Q.INST [`steps` |-> `n`, `ss'` |-> `ss1`]
       window_symbolic_gas_prefix) >> simp[]) >>
  simp[active_frame_symbolic_plan_own_def] >>
  qexistsl_tac [`i`, `r`, `liveness`, `dfg`, `cfg`, `ch`, `growth`,
    `spill_base`, `lbl_ctr`, `fn_ops`, `ps_end`, `bb`, `ps_l`, `h`, `promised`,
    `ps_dfs`, `block_ops`, `ps_dfs_after`, `ps_after`, `prefix_ops ++ ops`, `rest'`,
    `SUC k`, `ps'`, `pc0`, `pc_ret`] >>
  asm_rewrite_tac[]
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
  strip_tac >> drule_all window_symbolic_ordinary_counted >>
  disch_then (qx_choosel_then [`steps`, `a'`, `ss'`] strip_assume_tac) >>
  qexistsl_tac [`steps`, `a'`, `ss'`] >> simp[]
QED

Triviality window_gas_counted:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  active_inst fn inst s /\ inst.inst_opcode = GAS /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_outputs = [out] /\ (s.vs_gas_readings <> [] \/ pad = []) ==>
  ?steps a' ss' t.
    t.vs_inst_idx = SUC s.vs_inst_idx /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    t.vs_outcomes = s.vs_outcomes /\
    t.vs_gas_readings = DROP 1 s.vs_gas_readings /\
    block_step bb s = (OK t,F) /\
    block_step bb (window_state n pad s) = (OK (window_state n pad t),F) /\
    sym_steps_own p env own steps ss = SymOK ss' /\
    steps <= LENGTH p /\
    (!i u. i < steps /\ sym_steps_own p env own i ss = SymOK u ==>
       u.sym_base.as_pc < LENGTH p /\
       sym_gas_ok (2 * dimword (:256)) (EL u.sym_base.as_pc p) u.sym_stack) /\
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn t a'
      ra rest mem0 ret srest labs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~in_revert_forward fn s` by
    (simp[in_revert_forward_def] >> strip_tac >>
     drule_all revert_forward_at_opcode >> simp[]) >>
  `focus_s7_symbolic_guard_own lo cpl fn inst s` by
    simp[focus_s7_symbolic_guard_own_def, source_memory_reads_disjoint_def,
      context_source_memory_writes_disjoint_def,
      source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def] >>
  qabbrev_tac `post = update_var out (HD (s.vs_gas_readings ++ [0w]))
    (s with vs_gas_readings := DROP 1 s.vs_gas_readings)` >>
  `step_inst 0 unit.cu_context inst s = OK post` by
    (Cases_on `s.vs_gas_readings` >>
     simp[Abbr `post`, step_inst_non_invoke, step_inst_base_opcode_eqs, exec_gas_def,
          update_var_def, venom_state_fupdcanon, venom_state_component_equality]) >>
  `inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode` by simp[is_terminator_def] >>
  `inst_create_size_ok inst s` by simp[inst_create_size_ok_def] >>
  drule_all window_symbolic_ordinary_counted >>
  disch_then (qx_choosel_then [`steps`, `a'`, `ss'`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`steps`, `a'`, `ss'`, `next_inst post`] >>
  `!i u. i < steps /\ sym_steps_own p env own i ss = SymOK u ==>
    u.sym_base.as_pc < LENGTH p /\
    sym_gas_ok (2 * dimword (:256)) (EL u.sym_base.as_pc p) u.sym_stack` by
    (first_assum (ACCEPT_TAC o C MATCH_MP
      (ASSUME ``inst_create_size_ok inst s``))) >>
  Cases_on `s.vs_gas_readings` >>
  fs[Abbr `post`, block_step_def, step_inst_base_opcode_eqs, exec_gas_def,
     next_inst_def, update_var_def, venom_state_fupdcanon, venom_state_component_equality, ADD1, is_terminator_def] >>
  first_assum ACCEPT_TAC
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

Triviality window_covered_read_counted:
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
    block_step bb s = (OK s',F) /\
    steps <= LENGTH p /\
    (!i u. i < steps /\ sym_steps_own p env own i ss = SymOK u ==>
       u.sym_base.as_pc < LENGTH p /\
       sym_gas_ok (2 * dimword (:256)) (EL u.sym_base.as_pc p) u.sym_stack) /\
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
  `inst_create_size_ok inst s` by fs[MEM, inst_create_size_ok_def] >>
  drule_all window_symbolic_ordinary_counted >> strip_tac >>
  `inst.inst_opcode <> CALL /\ inst.inst_opcode <> STATICCALL /\
    inst.inst_opcode <> DELEGATECALL` by simp[] >>
  drule_all step_inst_base_oracle >> strip_tac >>
  drule_all step_inst_base_gas_readings >> strip_tac >>
  drule_all step_preserves_control_flow >> strip_tac >>
  qexistsl_tac [`steps`, `a'`, `ss'`, `next_inst post`] >>
  gvs[block_step_def, next_inst_def, ADD1] >>
  first_assum ACCEPT_TAC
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
  drule_all window_covered_read_counted >>
  disch_then (qx_choosel_then [`steps`, `a'`, `ss'`, `s'`] strip_assume_tac) >>
  qexistsl_tac [`steps`, `a'`, `ss'`, `s'`] >> simp[]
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

Triviality window_entry_next_block:
  entry_frame_symbolic_plan_own lo env own rp unit cpl p fn entry s a
    ra pc_ret rest mem0 ret srest labs ss /\
  s.vs_inst_idx < LENGTH (get_params (HD fn.fn_blocks).bb_instructions) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run M fn bb j tv (window_state n pad s) ==>
  ?s' tv' inst.
    get_instruction bb s.vs_inst_idx = SOME inst /\
    ~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
    block_step bb s = (OK s',F) /\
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

Resume window_entry_next_block[step]:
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
  qexistsl_tac [`next_inst post`, `ts`, `inst`] >>
  gvs[block_step_def, next_inst_def, ADD1]
QED
Finalise window_entry_next_block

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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all window_entry_next_block >>
  disch_then (qx_choosel_then [`s'`, `tv'`, `inst`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`s'`, `tv'`] >> asm_rewrite_tac[]
QED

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

Overload window_agree[local] =
  ``\tv s t. state_frame s = state_frame t /\
             !x. x NOTIN tv ==> lookup_var x s = lookup_var x t``

Triviality window_agree_operand:
  window_agree tv s t /\
  ~(?x. MEM (Var x) inst.inst_operands /\ x IN tv) /\
  MEM op inst.inst_operands ==>
  eval_operand op s = eval_operand op t
Proof
  Cases_on `op` >> simp[eval_operand_def] >> metis_tac[]
QED

Triviality window_agree_size:
  window_agree tv s t /\
  ~(?x. MEM (Var x) inst.inst_operands /\ x IN tv) /\
  inst_create_size_ok inst t ==>
  inst_create_size_ok inst s
Proof
  strip_tac >>
  qpat_assum `inst_create_size_ok _ _` (assume_tac o REWRITE_RULE [inst_create_size_ok_def]) >>
  rw[inst_create_size_ok_def] >>
  `MEM sz inst.inst_operands` by simp[] >>
  drule_all window_agree_operand >> metis_tac[]
QED

Triviality window_size_walk_plain:
  create_halt_run (\fn i s. inst_create_size_ok i s) fn bb j {} t /\
  t.vs_inst_idx <> j /\ get_instruction bb t.vs_inst_idx = SOME inst /\
  ~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE] ==>
  inst_create_size_ok inst t /\
  ?u. block_step bb t = (OK u,F) /\
      create_halt_run (\fn i s. inst_create_size_ok i s) fn bb j {} u
Proof
  strip_tac >>
  qpat_x_assum `create_halt_run _ _ _ _ _ _`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  Cases_on `block_step bb t` >> rename1 `block_step bb t = (res,done)` >>
  Cases_on `res` >> Cases_on `done` >>
  Cases_on `inst.inst_opcode = CREATE` >> Cases_on `inst.inst_opcode = CREATE2` >>
  fs[MEM, LET_THM, inst_create_size_ok_def]
QED

Triviality window_agree_next:
  window_agree tv s t ==> window_agree tv (next_inst s) (next_inst t)
Proof
  simp[next_inst_def, lookup_var_def, state_frame_def, venom_state_component_equality]
QED

Triviality window_agree_success:
  window_agree tv s t /\ inst_wf inst /\
  step_inst_base inst s = OK a /\ step_inst_base inst t = OK b /\
  ~is_terminator inst.inst_opcode /\ Eff_MEMORY NOTIN write_effects inst.inst_opcode /\
  (write_effects inst.inst_opcode <> empty_effects ==>
    ~(?x. MEM (Var x) inst.inst_operands /\ x IN tv)) /\
  tv SUBSET ts /\
  ((?x. MEM (Var x) inst.inst_operands /\ x IN tv) ==>
    set inst.inst_outputs SUBSET ts) ==>
  window_agree ts a b
Proof
  strip_tac >>
  `~(?x. MEM (Var x) inst.inst_operands /\ x IN tv) ==>
    !op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
    metis_tac[window_agree_operand] >>
  mp_tac (Q.INST [`i` |-> `inst`, `u` |-> `a`, `v` |-> `b`]
    base_success_frame_and_outputs) >>
  impl_tac >- (BETA_TAC >> asm_rewrite_tac[] >> metis_tac[]) >>
  BETA_TAC >> strip_tac >> asm_rewrite_tac[] >>
  rpt strip_tac >>
  Cases_on `MEM x inst.inst_outputs`
  >- (`~(?x. MEM (Var x) inst.inst_operands /\ x IN tv)` by
       (strip_tac >> fs[SUBSET_DEF] >> metis_tac[]) >>
      metis_tac[]) >>
  `x NOTIN tv` by (fs[SUBSET_DEF] >> metis_tac[]) >>
  imp_res_tac step_inst_base_preserves_all >> fs[]
QED

Triviality window_size_walk_advance:
  window_agree tv s t /\
  create_halt_run (\fn i s. inst_create_size_ok i s) fn bb j {} t /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx < j /\ inst_wf inst /\
  ~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  block_step bb s = (OK s',F) /\
  Eff_MEMORY NOTIN write_effects inst.inst_opcode /\
  (write_effects inst.inst_opcode <> empty_effects ==>
    ~(?x. MEM (Var x) inst.inst_operands /\ x IN tv)) /\
  tv SUBSET ts /\
  ((?x. MEM (Var x) inst.inst_operands /\ x IN tv) ==>
     set inst.inst_outputs SUBSET ts) ==>
  inst_create_size_ok inst s /\
  ?t'. window_agree ts s' t' /\
    create_halt_run (\fn i s. inst_create_size_ok i s) fn bb j {} t'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_inst_idx = t.vs_inst_idx` by fs[state_frame_def, venom_state_component_equality] >>
  `get_instruction bb t.vs_inst_idx = SOME inst /\ t.vs_inst_idx <> j` by
    (asm_rewrite_tac[] >> fs[]) >>
  drule_all window_size_walk_plain >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qx_choose_then `t'` strip_assume_tac)) >>
  conj_tac >-
    (Cases_on `MEM inst.inst_opcode [CREATE; CREATE2]`
     >- (`write_effects inst.inst_opcode <> empty_effects` by fs[MEM, write_effects_def, empty_effects_def, all_effects_def] >>
         `~(?x. MEM (Var x) inst.inst_operands /\ x IN tv)` by
           (qpat_assum `write_effects _ <> _ ==> _` (fn th =>
             first_assum (ACCEPT_TAC o MATCH_MP th))) >>
         irule window_agree_size >> qexistsl_tac [`t`, `tv`] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     fs[MEM, inst_create_size_ok_def]) >>
  qexists_tac `t'` >> asm_rewrite_tac[] >>
  qpat_assum `block_step bb s = (OK s',F)` (fn step =>
    qpat_assum `get_instruction bb s.vs_inst_idx = SOME inst` (fn fetch =>
      strip_assume_tac (MATCH_MP halt_step_ok (CONJ fetch step)))) >>
  qpat_assum `block_step bb t = (OK t',F)` (fn step =>
    qpat_assum `get_instruction bb t.vs_inst_idx = SOME inst` (fn fetch =>
      strip_assume_tac (MATCH_MP halt_step_ok (CONJ fetch step)))) >>
  qpat_x_assum `s' = next_inst _` SUBST_ALL_TAC >>
  qpat_x_assum `t' = next_inst _` SUBST_ALL_TAC >>
  irule window_agree_next >>
  rename1 `step_inst_base inst s = OK post` >>
  rename1 `step_inst_base inst t = OK actual_post` >>
  mp_tac (Q.INST [`inst` |-> `inst`, `s` |-> `s`, `t` |-> `t`,
    `tv` |-> `tv`, `ts` |-> `ts`, `a` |-> `post`,
    `b` |-> `actual_post`] window_agree_success) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> asm_rewrite_tac[]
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

Triviality window_create_step_back_le:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  block_step bb (window_state n pad s) = (OK u,F) /\
  (inst.inst_opcode = CREATE \/ inst.inst_opcode = CREATE2) /\
  n <= LENGTH s.vs_outcomes ==>
  ?m post. n = SUC m /\ step_inst_base inst s = OK post /\
     u = window_state m pad (next_inst post) /\
     m <= LENGTH post.vs_outcomes /\
     (m < LENGTH post.vs_outcomes <=> n < LENGTH s.vs_outcomes)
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
  `LENGTH s.vs_requests < LENGTH post.vs_requests` by
    (irule lowerDloadPtrCreateInterfacesTheory.ld_create_step_request_growth >>
     simp[MEM] >> metis_tac[]) >>
  drule_all (SIMP_RULE (srw_ss()) [record_request_def] noninvoke_recorded_oracle_effect) >>
  strip_tac >>
  gvs[] >> Cases_on `s.vs_outcomes` >> gs[]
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
  `n <= LENGTH s.vs_outcomes` by decide_tac >>
  drule_all window_create_step_back_le >> metis_tac[]
QED

Triviality window_other_counted:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx < j /\
  EVERY inst_wf bb.bb_instructions /\
  ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; GAS; ASSERT; ASSERT_UNREACHABLE] /\
  n <= LENGTH s.vs_outcomes /\
  create_halt_run (window_pin (window_pred cpl) j RQ SZ rq RD)
    fn bb j tv (window_state n pad s) ==>
  ?steps a' ss' s' m ts.
    s'.vs_inst_idx = SUC s.vs_inst_idx /\
    lookup_block s'.vs_current_bb fn.fn_blocks = SOME bb /\
    s'.vs_gas_readings = s.vs_gas_readings /\
    window_gas_count bb j s' = window_gas_count bb j s /\
    m <= LENGTH s'.vs_outcomes /\
    (m < LENGTH s'.vs_outcomes <=> n < LENGTH s.vs_outcomes) /\
    steps <= LENGTH p /\
    (inst_create_size_ok inst s ==>
     !i u. i < steps /\ sym_steps_own p env own i ss = SymOK u ==>
       u.sym_base.as_pc < LENGTH p /\
       sym_gas_ok (2 * dimword (:256)) (EL u.sym_base.as_pc p) u.sym_stack) /\
    block_step bb s = (OK s',F) /\
    Eff_MEMORY NOTIN write_effects inst.inst_opcode /\
    (write_effects inst.inst_opcode <> empty_effects ==>
      ~(?x. MEM (Var x) inst.inst_operands /\ x IN tv)) /\
    tv SUBSET ts /\
    ((?x. MEM (Var x) inst.inst_operands /\ x IN tv) ==>
      set inst.inst_outputs SUBSET ts) /\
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
      u = window_state m pad (next_inst post) /\ m <= LENGTH post.vs_outcomes /\
      (m < LENGTH post.vs_outcomes <=> n < LENGTH s.vs_outcomes)` by
    (Cases_on `inst.inst_opcode = CREATE \/ inst.inst_opcode = CREATE2`
     >- (drule_all window_create_step_back_le >> metis_tac[]) >>
     `inst.inst_opcode <> GAS /\ inst.inst_opcode <> CREATE /\ inst.inst_opcode <> CREATE2` by
       fs[MEM] >>
     drule_all window_plain_step_back >> strip_tac >>
     `inst.inst_opcode <> CALL /\ inst.inst_opcode <> STATICCALL /\
       inst.inst_opcode <> DELEGATECALL` by
       (rpt strip_tac >> fs[write_effects_def, all_effects_def]) >>
     drule_all step_inst_base_oracle >> strip_tac >> metis_tac[]) >>
  `step_inst 0 unit.cu_context inst s = OK post` by simp[step_inst_non_invoke] >>
  drule_all window_symbolic_ordinary_counted >> strip_tac >>
  drule_all step_preserves_control_flow >> strip_tac >>
  `inst.inst_opcode <> GAS` by fs[MEM] >>
  drule_all step_inst_base_gas_readings >> strip_tac >>
  `(next_inst post).vs_inst_idx = SUC s.vs_inst_idx` by fs[next_inst_def, ADD1] >>
  drule_all window_gas_count_step >> strip_tac >>
  qexistsl_tac [`steps`, `a'`, `ss'`, `next_inst post`, `m`, `ts`] >>
  fs[block_step_def, next_inst_def, ADD1] >> first_assum ACCEPT_TAC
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
  strip_tac >>
  `n <= LENGTH s.vs_outcomes` by decide_tac >>
  drule_all window_other_counted >>
  disch_then (qx_choosel_then [`steps`, `a'`, `ss'`, `s'`, `m`, `ts`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`steps`, `a'`, `ss'`, `s'`, `m`, `ts`] >> simp[]
QED

Triviality window_terminal_within:
  code_labels_agree p lo /\ asm_static_wf p /\
  asm_sym_rel_own lo p env own a ss /\
  sym_terminal (sym_steps_own p env own steps ss) /\
  asm_run_bounded lo (build_offset_to_pc p) p (2 * dimword (:256)) k a ==>
  sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h k ss
Proof
  strip_tac >>
  `sym_terminal (sym_run_own p env own steps ss)` by
    (mp_tac (Q.INST [`allow_own` |-> `T`] sym_steps_mode_terminal_run) >>
     disch_then (qspecl_then [`steps`, `ss`, `0`] mp_tac) >>
     simp[sym_steps_mode_def] >>
     disch_then (fn th => simp[th])) >>
  drule sym_terminal_own_not_bad >> strip_tac >>
  `sym_run_within_for (sym_step_own p env own)
     (sym_gas_ok (2 * dimword (:256))) (\i. F) p k ss` by
    (mp_tac (Q.INST [`allow_own` |-> `T`, `H` |-> `2 * dimword (:256)`]
       asm_run_bounded_sym_within_mode) >>
     disch_then (qspecl_then [`k`, `a`, `ss`] mp_tac) >>
     simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  Cases_on `h` >> simp[sym_protected_within_def]
QED

Triviality window_abort_within:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s ast ra rest mem0
    ret srest labs ss /\
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
  source_memory_reads_disjoint cpl inst s /\
  context_source_memory_writes_disjoint cpl inst s /\
  step_inst fuel unit.cu_context inst s = Abort ab post /\
  inst_create_size_ok inst s ==>
  sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h (LENGTH p + 8) ss
Proof
  strip_tac >>
  drule_all (SIMP_RULE bool_ss [sym_steps_mode_def]
    (Q.INST [`allow_own` |-> `T`, `prog` |-> `p`, `labs0` |-> `labs`]
      (SPEC_ALL request_cut_symbolic_active_abort_terminal_own))) >>
  disch_then (qx_choosel_then [`steps`, `out`]
    (assume_tac o CONJUNCT1 o CONJUNCT2)) >>
  qpat_x_assum `active_frame_symbolic_plan_own _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [active_frame_symbolic_plan_own_def]) >>
  drule_all body_plan_active_inst_reloc >> strip_tac >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule body_plan_inv_facts_reloc >> strip_tac >>
  drule_all body_plan_inv_step_reloc >> strip_tac >>
  drule_all body_plan_inv_static_reloc >> strip_tac >>
  drule_all body_operands_le_16 >> strip_tac >>
  `!e. step_inst fuel unit.cu_context inst s <> Error e` by simp[] >>
  drule body_plan_inv_label_resolve_reloc >> disch_then drule >>
  disch_then drule >> disch_then drule >> strip_tac >>
  drule body_plan_inv_equiv_reloc >> disch_then drule >> disch_then drule >> strip_tac >>
  qhdtm_assum `body_plan_inv_reloc`
    (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_def]) >>
  `inst.inst_opcode = ASSERT ==>
    ?off pc. FLOOKUP lo "revert" = SOME off /\
      off < dimword (:256) /\ FLOOKUP (build_offset_to_pc p) off = SOME pc /\
      asm_block_at p pc (execute_plan cpl.cp_initial_fmp revert_postamble)` by
    (strip_tac >> qexistsl_tac [`roff`, `rpc`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qspecl_then
    [`fuel`, `unit.cu_context`, `cpl`, `lo`,
     `build_offset_to_pc p`, `p`, `liveness`, `dfg`, `cfg`, `fn`, `inst`,
     `live_vars_at liveness bb.bb_label (k + 1)`, `bb_is_halting bb`,
     `k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`,
     `bb.bb_label`, `spill_base`, `ps`, `s`, `ast`, `ops`, `ps'`, `r`, `ra`, `rest`,
     `mem0`] mp_tac gen_inst_abort_frame_sim_deep_reloc >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY REFL_TAC >>
     qx_gen_tac `label` >> strip_tac >>
     qpat_assum `!fuel l. _ ==> IS_SOME (FLOOKUP lo l)`
       (qspecl_then [`fuel`, `label`] mp_tac) >>
     simp[]) >>
  disch_then (qspecl_then [`ab`, `post`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`n`, `final`] (map_every assume_tac o CONJUNCTS)) >>
  `SUC n <= LENGTH p + 8` by
    (qpat_assum `asm_block_at p ast.as_pc (execute_plan _ ops)`
       (mp_tac o MATCH_MP asm_block_at_length) >>
     qpat_assum `n <= LENGTH (execute_plan _ _) + 7` mp_tac >>
     decide_tac) >>
  `asm_run_bounded lo (build_offset_to_pc p) p (2 * dimword (:256)) (SUC n) ast` by
    (irule create_safe_prefix_run_bounded >> simp[] >>
     metis_tac[]) >>
  `asm_run_bounded lo (build_offset_to_pc p) p (2 * dimword (:256)) (LENGTH p + 8) ast` by
    metis_tac[asm_run_bounded_mono] >>
  match_mp_tac (Q.INST [`a` |-> `ast`, `lo` |-> `lo`, `steps` |-> `steps`]
    window_terminal_within) >>
  fs[focus_s7_symbolic_context_own_def, sym_frame_inv_own_def]
QED

Triviality window_abort_exit:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
  source_memory_reads_disjoint cpl inst s /\
  context_source_memory_writes_disjoint cpl inst s /\
  step_inst fuel unit.cu_context inst s = Abort ab post /\ s.vs_requests <<= RQ ==>
  ?steps. window_exit env own RQ SZ rq RD p (sym_steps_own p env own steps ss)
Proof
  strip_tac >>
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
  drule_all window_abort_exit >> simp[]
QED

Triviality window_assert_counted:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx < j /\
  inst_wf inst /\ MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  create_halt_run M fn bb j tv (window_state n pad s) /\ s.vs_requests <<= RQ ==>
  ((?steps. window_exit env own RQ SZ rq RD p (sym_steps_own p env own steps ss)) /\
   !h. sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h
          (LENGTH p + 8) ss) \/
  (?steps a' ss'.
    create_halt_run M fn bb j tv (window_state n pad (next_inst s)) /\
    sym_steps_own p env own steps ss = SymOK ss' /\ steps <= LENGTH p /\
    (!i u. i < steps /\ sym_steps_own p env own i ss = SymOK u ==>
       u.sym_base.as_pc < LENGTH p /\
       sym_gas_ok (2 * dimword (:256)) (EL u.sym_base.as_pc p) u.sym_stack) /\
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
    source_memory_reads_disjoint cpl inst s /\
    context_source_memory_writes_disjoint cpl inst s /\ inst_create_size_ok inst s` by
    fs[MEM, is_terminator_def, write_effects_def, empty_effects_def,
       source_memory_reads_disjoint_def, source_memory_read_ranges_def,
       context_source_memory_writes_disjoint_def, codegenRelTheory.source_memory_write_ranges_def,
       inst_create_size_ok_def] >>
  Cases_on `v = 0w`
  >- (disj1_tac >>
      `?ab post. step_inst 0 unit.cu_context inst s = Abort ab post` by
        fs[MEM, step_inst_base_opcode_eqs, step_inst_non_invoke] >>
      conj_tac >- (drule_all window_assert_abort >> simp[]) >>
      gen_tac >> drule_all window_abort_within >> simp[]) >>
  disj2_tac >>
  `step_inst 0 unit.cu_context inst s = OK s` by
    fs[MEM, step_inst_base_opcode_eqs, step_inst_non_invoke] >>
  drule_all window_nonreading_guard >> disch_then (qspec_then `lo` strip_assume_tac) >>
  drule_all window_symbolic_ordinary_counted >> strip_tac >>
  qexistsl_tac [`steps`, `a'`, `ss'`] >>
  fs[next_inst_def, venom_state_fupdcanon, ADD1] >>
  qpat_assum `inst_create_size_ok inst s ==> _` (fn th =>
    first_assum (ACCEPT_TAC o MATCH_MP th))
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
  drule_all window_assert_counted >>
  disch_then (qspecl_then [`rq`, `SZ`, `RD`]
    (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 (qx_choose_then `steps` assume_tac) assume_tac)
      strip_assume_tac))
  >- (disj1_tac >> qexists_tac `steps` >> simp[]) >>
  disj2_tac >> qexistsl_tac [`steps`, `a'`, `ss'`] >> asm_rewrite_tac[]
QED

Triviality window_create_full_abort:
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx = j /\
  n = LENGTH s.vs_outcomes /\
  create_halt_run M fn bb j tv (window_state n pad s) ==>
  MEM inst.inst_opcode [CREATE; CREATE2] /\
  M fn inst (window_state n pad s) /\
  ?post. step_inst fuel C inst s = Abort ExHalt_abort post
Proof
  strip_tac >>
  `get_instruction bb (window_state n pad s).vs_inst_idx = SOME inst` by fs[] >>
  `(window_state n pad s).vs_inst_idx = j` by simp[] >>
  drule_all pin_run_terminal >> strip_tac >> asm_rewrite_tac[] >>
  `step_inst_base inst (window_state n pad s) = Abort ExHalt_abort u` by
    (qpat_assum `get_instruction bb (window_state n pad s).vs_inst_idx = SOME inst` (fn fetch =>
       qpat_assum `block_step bb (window_state n pad s) = _`
         (mp_tac o PURE_REWRITE_RULE [block_step_def, fetch, optionTheory.option_case_def])) >>
     Cases_on `step_inst_base inst (window_state n pad s)` >>
     simp[AllCaseEqs()]) >>
  `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS` by fs[MEM] >>
  drule gas_base_non_gas >>
  simp[gas_replay_at_def] >>
  disch_then (qspecl_then [`s`, `s.vs_gas_readings ++ pad`] mp_tac) >>
  `window_state n pad s = s with vs_gas_readings := s.vs_gas_readings ++ pad` by
    simp[TAKE_LENGTH_ID_rwt, venom_state_component_equality] >>
  fs[step_inst_non_invoke] >>
  Cases_on `step_inst_base inst s` >> simp[lift_result_def] >> metis_tac[]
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

Triviality window_create_step_dispatch:
  sym_step_own p env own (AsmOp "CREATE") s = sym_step_concrete "CREATE" s /\
  sym_step_own p env own (AsmOp "CREATE2") s = sym_step_concrete "CREATE2" s
Proof
  simp[sym_step_own_eq, sym_step_def, sym_step_op_def,
       asmSemTheory.dup_table_def, asmSemTheory.swap_table_def]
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
  simp[sym_steps_own_def, window_create_step_dispatch] >>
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

Overload window_budget[local] =
  “\bb s (p:asm_inst list). SUC ((LENGTH bb.bb_instructions - s.vs_inst_idx) * (LENGTH p + 8))”

Triviality window_budget_advance:
  s.vs_inst_idx < LENGTH bb.bb_instructions /\ t.vs_inst_idx = SUC s.vs_inst_idx ==>
  window_budget bb s p = LENGTH p + 8 + window_budget bb t p
Proof
  strip_tac >>
  SUBGOAL_THEN
    ``LENGTH bb.bb_instructions - s.vs_inst_idx =
      SUC (LENGTH bb.bb_instructions - t.vs_inst_idx)``
    (fn th => PURE_ONCE_REWRITE_TAC [th])
  >- decide_tac >>
  BETA_TAC >> PURE_REWRITE_TAC [MULT_CLAUSES] >> decide_tac
QED

Triviality window_budget_terminal:
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  sym_protected_within P p env own h (LENGTH p + 8) ss ==>
  sym_protected_within P p env own h (window_budget bb s p) ss
Proof
  strip_tac >> irule sym_protected_within_mono >>
  qexists_tac `LENGTH p + 8` >> asm_rewrite_tac[] >>
  `LENGTH bb.bb_instructions - s.vs_inst_idx =
    SUC (LENGTH bb.bb_instructions - SUC s.vs_inst_idx)` by decide_tac >>
  asm_rewrite_tac [MULT_CLAUSES] >> decide_tac
QED

Triviality window_budget_prepend:
  s.vs_inst_idx < LENGTH bb.bb_instructions /\ t.vs_inst_idx = SUC s.vs_inst_idx /\
  steps <= LENGTH p /\
  sym_steps_own p env own steps ss = SymOK bs /\
  (!i u. i < steps /\ sym_steps_own p env own i ss = SymOK u ==>
    u.sym_base.as_pc < LENGTH p /\ P (EL u.sym_base.as_pc p) u.sym_stack) /\
  sym_protected_within P p env own h (window_budget bb t p) bs ==>
  sym_protected_within P p env own h (window_budget bb s p) ss
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all window_budget_advance >>
  disch_then (qspec_then `p` (fn th => PURE_REWRITE_TAC [th])) >>
  irule sym_protected_within_mono >>
  qexists_tac `steps + window_budget bb t p` >>
  conj_tac >- decide_tac >>
  irule sym_protected_within_prepend >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `bs` >>
  asm_rewrite_tac[]
QED

Triviality window_fetch_bound:
  get_instruction bb k = SOME inst ==> k < LENGTH bb.bb_instructions
Proof
  Cases_on `k < LENGTH bb.bb_instructions` >> simp[get_instruction_def]
QED

Triviality window_full_create_terminal:
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx = j /\
  n = LENGTH s.vs_outcomes /\ s.vs_requests <<= RQ /\
  create_halt_run (window_pin (window_pred cpl) j RQ SZ0 rq0 RD0)
    fn bb j tv (window_state n pad s) ==>
  (!SZ rq RD. ?steps. window_exit env own RQ SZ rq RD p
    (sym_steps_own p env own steps ss)) /\
  (!t h. window_agree tv s t /\
    create_halt_run (\fn i u. inst_create_size_ok i u) fn bb j {} t ==>
    sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h
       (window_budget bb s p) ss)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (INST [
    ``M:ir_function -> instruction -> venom_state -> bool`` |->
      ``\fn i s. window_pin (window_pred cpl) j RQ SZ0 rq0 RD0 fn i s``,
    ``fuel:num`` |-> ``0:num``,
    ``C:venom_context`` |-> ``unit.cu_context``]
    (INST_TYPE [alpha |-> ``:ir_function``] window_create_full_abort)) >>
  BETA_TAC >> impl_tac >- gvs[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (qx_choose_then `post` assume_tac))) >>
  `inst.inst_opcode <> INVOKE /\
    context_source_memory_writes_disjoint cpl inst s` by
    (Cases_on `inst.inst_opcode = CREATE` >>
     fs[MEM, context_source_memory_writes_disjoint_def, codegenRelTheory.source_memory_write_ranges_def]) >>
  `source_memory_reads_disjoint cpl inst s` by
    (`~decode_read_at fn inst (window_state n pad s)` by
       (strip_tac >> drule decode_read_at_opcode >> fs[MEM] >> metis_tac[]) >>
     qpat_assum `window_pred _ _ _ _ /\ _` mp_tac >>
     fs[window_pred_transport]) >>
  conj_tac >- (rpt gen_tac >> drule_all window_abort_exit >> simp[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `t.vs_inst_idx = j /\ get_instruction bb t.vs_inst_idx = SOME inst` by
    fs[state_frame_def, venom_state_component_equality] >>
  `(window_state n pad s).vs_inst_idx = j /\
    get_instruction bb (window_state n pad s).vs_inst_idx = SOME inst` by fs[] >>
  `~(?x. MEM (Var x) inst.inst_operands /\ x IN tv)` by
    (drule_all (Q.INST [`tv` |-> `tv`, `s` |-> `window_state n pad s`] pin_run_terminal) >>
     disch_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)) >>
  `inst_create_size_ok inst t` by
    (drule_all (Q.INST [`s` |-> `t`] pin_run_terminal) >>
     disch_then (ACCEPT_TAC o BETA_RULE o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)) >>
  `inst_create_size_ok inst s` by metis_tac[window_agree_size] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_assum `get_instruction bb s.vs_inst_idx = SOME inst`
      (ACCEPT_TAC o MATCH_MP window_fetch_bound)) >>
  irule window_budget_terminal >>
  conj_tac >- first_assum ACCEPT_TAC >>
  drule_all window_abort_within >> simp[]
QED

Triviality window_size_walk_read:
  window_agree tv s t /\
  create_halt_run (\fn i s. inst_create_size_ok i s) fn bb j {} t /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ s.vs_inst_idx < j /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst.inst_outputs = [out] ==>
  ?t'. create_halt_run (\fn i s. inst_create_size_ok i s) fn bb j {} t' /\
    !w. window_agree (out INSERT tv)
      (update_var out w s with vs_inst_idx := SUC s.vs_inst_idx) t'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_inst_idx = t.vs_inst_idx` by fs[state_frame_def, venom_state_component_equality] >>
  `get_instruction bb t.vs_inst_idx = SOME inst /\ t.vs_inst_idx <> j /\
    ~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` by fs[MEM] >>
  drule_all window_size_walk_plain >> strip_tac >>
  rename1 `block_step bb t = (OK t',F)` >>
  qpat_assum `block_step bb t = (OK t',F)` (fn step =>
    qpat_assum `get_instruction bb t.vs_inst_idx = SOME inst` (fn fetch =>
      strip_assume_tac (MATCH_MP halt_step_ok (CONJ fetch step)))) >>
  drule_all decode_read_step_result >> strip_tac >>
  qexists_tac `t'` >> asm_rewrite_tac[] >>
  fs[next_inst_def, update_var_def, state_frame_def,
     lookup_var_def, venom_state_component_equality, FLOOKUP_UPDATE, ADD1] >>
  metis_tac[]
QED

Theorem window_active_general:
  EVERY inst_wf bb.bb_instructions /\
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  n <= LENGTH s.vs_outcomes /\
  create_halt_run (window_pin (window_pred cpl) j RQ SZ0 rq0 RD0)
    fn bb j tv (window_state n pad s) ==>
  (window_fields bb j s SZ rq RD SZ0 rq0 ==>
    asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own
      (SUC (j - s.vs_inst_idx)) ss) /\
  (n = LENGTH s.vs_outcomes /\ pad = [] ==>
    !t h. window_agree tv s t /\
      create_halt_run (\fn i u. inst_create_size_ok i u) fn bb j {} t /\
      SUC (j - s.vs_inst_idx) <= h ==>
      sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h
        (window_budget bb s p) ss)
Proof
  map_every qid_spec_tac [`tv`,`n`,`ss`,`a`] >>
  measureInduct_on `j - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule create_halt_run_index_le >> simp[NoAsms] >> strip_tac >>
  drule pin_run_fetch >> simp[NoAsms] >> disch_then (qx_choose_then `inst` assume_tac) >>
  drule_all window_lookup_active >> strip_tac >>
  drule_all window_step_fetch >> strip_tac >>
  drule_all window_pin_observations >> disch_then (assume_tac o CONJUNCT1) >>
  `s.vs_requests <<= RQ` by fs[] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_assum `get_instruction bb s.vs_inst_idx = SOME inst`
      (ACCEPT_TAC o MATCH_MP window_fetch_bound)) >>
  Cases_on `s.vs_inst_idx = j`
  >- (Cases_on `n < LENGTH s.vs_outcomes`
      >- (conj_tac >-
            (strip_tac >>
             `SZ = SZ0 /\ rq = rq0 /\ RD = s.vs_gas_readings` by fs[] >>
             drule_all window_create_exit >> disch_then (qx_choose_then `steps` assume_tac) >>
             irule window_trace_done >> qexists_tac `steps` >> fs[]) >>
          simp[] >> decide_tac) >>
      `n = LENGTH s.vs_outcomes` by decide_tac >>
      drule_all window_full_create_terminal >> strip_tac >>
      conj_tac >-
        (strip_tac >> qpat_assum `!SZ rq RD. ?steps. _`
          (qspecl_then [`SZ`, `rq`, `RD`] (qx_choose_then `steps` assume_tac)) >>
         irule window_trace_done >> qexists_tac `steps` >>
         qpat_assum `window_exit env own RQ SZ rq RD p _` mp_tac >> simp[NoAsms]) >>
      rpt strip_tac >>
      qpat_assum `!t h. window_agree tv s t /\ _ ==> _`
        (qspecl_then [`t`, `h`] mp_tac) >> simp[]) >>
  `s.vs_inst_idx < j` by decide_tac >>
  `!t b bs m ts.
    t.vs_inst_idx = SUC s.vs_inst_idx /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    m <= LENGTH t.vs_outcomes /\
    create_halt_run (window_pin (window_pred cpl) j RQ SZ0 rq0 RD0) fn bb j ts
      (window_state m pad t) /\
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn t b ra rest mem0
      ret srest labs bs ==>
    (window_fields bb j t SZ rq RD SZ0 rq0 ==>
      asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own
        (j - s.vs_inst_idx) bs) /\
    (m = LENGTH t.vs_outcomes /\ pad = [] ==>
      !u h. window_agree ts t u /\
        create_halt_run (\fn i v. inst_create_size_ok i v) fn bb j {} u /\
        j - s.vs_inst_idx <= h ==>
        sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h
          (window_budget bb t p) bs)` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     first_x_assum (qspec_then `t.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `t` mp_tac) >> asm_rewrite_tac[] >>
     disch_then (qspecl_then [`b`,`bs`,`m`,`ts`] mp_tac) >> asm_rewrite_tac[] >>
     `SUC (j - SUC s.vs_inst_idx) = j - s.vs_inst_idx` by decide_tac >> fs[]) >>
  qpat_x_assum `!y. j - y < _ ==> _` kall_tac >>
  `!steps t b bs m ts.
    t.vs_inst_idx = SUC s.vs_inst_idx /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    m <= LENGTH t.vs_outcomes /\
    create_halt_run (window_pin (window_pred cpl) j RQ SZ0 rq0 RD0) fn bb j ts
      (window_state m pad t) /\
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn t b ra rest mem0
      ret srest labs bs /\
    sym_steps_own p env own steps ss = SymOK bs /\ steps <= LENGTH p ==>
    (((inst.inst_opcode = GAS ==> s.vs_gas_readings <> []) /\
      t.vs_gas_readings = DROP (if inst.inst_opcode = GAS then 1 else 0) s.vs_gas_readings /\
      window_fields bb j s SZ rq RD SZ0 rq0) ==>
      asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own
        (SUC (j - s.vs_inst_idx)) ss) /\
    (m = LENGTH t.vs_outcomes /\ pad = [] ==>
      !u h. window_agree ts t u /\
        create_halt_run (\fn i v. inst_create_size_ok i v) fn bb j {} u /\
        j - s.vs_inst_idx <= h /\
        (!i x. i < steps /\ sym_steps_own p env own i ss = SymOK x ==>
          x.sym_base.as_pc < LENGTH p /\
          sym_gas_ok (2 * dimword (:256)) (EL x.sym_base.as_pc p) x.sym_stack) ==>
        sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h
          (window_budget bb s p) ss)` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!t b bs m ts. _ ==> _` (qspecl_then [`t`, `b`, `bs`, `m`, `ts`] mp_tac) >>
     impl_tac >- (BETA_TAC >> fs[]) >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     conj_tac >-
       (strip_tac >>
        `window_fields bb j t SZ rq RD SZ0 rq0` by
          (mp_tac (Q.INST [`t` |-> `t`] window_fields_step) >> asm_rewrite_tac[]) >>
        irule window_trace_follow >> qexistsl_tac [`j - s.vs_inst_idx`, `bs`, `steps`] >> simp[]) >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h
       (window_budget bb t p) bs` by
       (qpat_assum `m = LENGTH t.vs_outcomes /\ pad = [] ==> _` mp_tac >>
        impl_tac >- fs[] >>
        disch_then (qspecl_then [`u`, `h`] mp_tac) >>
        fs[]) >>
     match_mp_tac (Q.INST [`bs` |-> `bs`, `steps` |-> `steps`, `t` |-> `t`]
       window_budget_prepend) >>
     BETA_TAC >> rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE)) >>
  Cases_on `inst.inst_opcode = GAS` >- suspend "gas" >>
  Cases_on `MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >- suspend "assert" >>
  Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` >- suspend "read" >>
  suspend "ordinary"
QED

Resume window_active_general[ordinary]:
  qpat_x_assum `!t b bs m ts. _ ==> _` kall_tac >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; GAS; ASSERT; ASSERT_UNREACHABLE]` by fs[MEM] >>
  `~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` by fs[MEM] >>
  drule_all window_other_counted >> strip_tac >>
  qpat_x_assum `!steps t b bs m ts. _`
    (qspecl_then [`steps`, `s'`, `a'`, `ss'`, `m`, `ts`] mp_tac) >>
  impl_tac >-
    (qpat_assum `create_halt_run _ _ _ _ ts _` mp_tac >>
     BETA_TAC >> simp[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >-
    (strip_tac >> qpat_assum `_ ==> asm_own_read_trace _ _ _ _ _ _ ss` mp_tac >>
     impl_tac >- simp[] >> simp[NoAsms]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `m = LENGTH s'.vs_outcomes` by decide_tac >>
  mp_tac (Q.INST [`s'` |-> `s'`, `t` |-> `t`, `ts` |-> `ts`]
    (INST_TYPE [alpha |-> ``:ir_function``] window_size_walk_advance)) >>
  impl_tac >- (BETA_TAC >> fs[]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `t'` (map_every assume_tac o CONJUNCTS))) >>
  qpat_assum `m = LENGTH s'.vs_outcomes /\ pad = [] ==> _` mp_tac >>
  impl_tac >- fs[] >>
  disch_then (qspecl_then [`t'`,`h`] mp_tac) >>
  impl_tac >-
    (qpat_assum `inst_create_size_ok inst s ==> _` mp_tac >>
     BETA_TAC >> fs[] >> strip_tac >> simp[] >> decide_tac) >>
  fs[]
QED

Resume window_active_general[assert]:
  drule_all window_assert_counted >>
  disch_then (qspecl_then [`rq`, `SZ`, `RD`]
    (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 (qx_choose_then `steps` assume_tac) assume_tac)
      strip_assume_tac))
  >- (conj_tac >-
        (strip_tac >> irule window_trace_done >> qexists_tac `steps` >>
         qpat_assum `window_exit env own RQ SZ rq RD p _` mp_tac >> simp[NoAsms]) >>
      disch_tac >> rpt gen_tac >> disch_tac >>
      mp_tac (Q.INST [`P` |-> `sym_gas_ok (2 * dimword (:256))`] window_budget_terminal) >>
      impl_tac >- simp[] >> fs[]) >>
  qpat_assum `!steps t b bs m ts. _`
    (qspecl_then [`steps`, `next_inst s`, `a'`, `ss'`, `n`, `tv`] mp_tac) >>
  impl_tac >-
    (asm_rewrite_tac[] >> BETA_TAC >> simp[next_inst_def, ADD1]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >-
    (strip_tac >> qpat_assum `_ ==> asm_own_read_trace _ _ _ _ _ _ ss` mp_tac >>
     impl_tac >- simp[next_inst_def] >> simp[NoAsms]) >>
  strip_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `t.vs_inst_idx = s.vs_inst_idx` by fs[state_frame_def, venom_state_component_equality] >>
  `t.vs_inst_idx <> j /\ get_instruction bb t.vs_inst_idx = SOME inst` by fs[] >>
  `create_halt_run (\fn i u. inst_create_size_ok i u) fn bb j {} (next_inst t)` by
    (drule_all (Q.INST [`s` |-> `t`] pin_run_assert) >> simp[NoAsms]) >>
  `window_agree tv (next_inst s) (next_inst t)` by
    (match_mp_tac window_agree_next >> BETA_TAC >> fs[]) >>
  qpat_assum `n = LENGTH (next_inst s).vs_outcomes /\ pad = [] ==> _` mp_tac >>
  impl_tac >- simp[next_inst_def] >>
  disch_then (qspecl_then [`next_inst t`,`h`] mp_tac) >>
  impl_tac >- (BETA_TAC >> fs[] >> first_assum ACCEPT_TAC) >>
  fs[]
QED

Resume window_active_general[gas]:
  `s.vs_gas_readings = [] ==>
    asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T)
      p env own (SUC (j - s.vs_inst_idx)) ss` by
    (strip_tac >> drule_all create_window_gas_stop >> strip_tac >>
     irule window_trace_done >> qexists_tac `0` >> simp[sym_steps_own_def]) >>
  Cases_on `s.vs_gas_readings <> [] \/ pad = []` >| [ALL_TAC, fs[]] >>
  `?out. inst.inst_outputs = [out]` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_outputs` >> fs[]) >>
  drule_all window_gas_counted >> disch_then (qspec_then `n` strip_assume_tac) >>
  rename1 `block_step bb s = (OK next,F)` >>
  qabbrev_tac `w = window_state n pad s` >>
  `get_instruction bb w.vs_inst_idx = SOME inst /\ w.vs_inst_idx <> j /\
    ~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` by simp[Abbr `w`,MEM] >>
  drule_all pin_run_plain >> strip_tac >>
  `u = window_state n pad next` by
    (qpat_assum `block_step bb w = (OK u,F)` mp_tac >>
     qpat_assum `block_step bb w = (OK (window_state n pad next),F)`
       (fn th => simp_tac (srw_ss()) [th, NoAsms])) >>
  pop_assum SUBST_ALL_TAC >>
  qpat_assum `!steps t b bs m ts. _`
    (qspecl_then [`steps`, `next`, `a'`, `ss'`, `n`, `ts`] mp_tac) >>
  impl_tac >-
    (qpat_assum `create_halt_run _ _ _ _ ts _` mp_tac >>
     BETA_TAC >> simp[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >-
    (strip_tac >> Cases_on `s.vs_gas_readings = []` >-
       (qpat_assum `s.vs_gas_readings = [] ==> asm_own_read_trace _ _ _ _ _ _ ss` mp_tac >>
        impl_tac >- first_assum ACCEPT_TAC >> simp[NoAsms]) >>
     qpat_assum `(_ /\ _ /\ _) ==> asm_own_read_trace _ _ _ _ _ _ ss` mp_tac >>
     impl_tac >- simp[] >> simp[NoAsms]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` by simp[] >>
  mp_tac (Q.INST [`s'` |-> `next`, `t` |-> `t`, `ts` |-> `ts`]
    (INST_TYPE [alpha |-> ``:ir_function``] window_size_walk_advance)) >>
  impl_tac >- (BETA_TAC >> fs[MEM]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `t'` (map_every assume_tac o CONJUNCTS))) >>
  qpat_assum `n = LENGTH next.vs_outcomes /\ pad = [] ==> _` mp_tac >>
  impl_tac >- fs[] >>
  disch_then (qspecl_then [`t'`,`h`] mp_tac) >>
  impl_tac >- (BETA_TAC >> fs[] >> rpt conj_tac >>
    (first_assum ACCEPT_TAC ORELSE decide_tac)) >>
  fs[]
QED

Resume window_active_general[read]:
  Cases_on `source_memory_reads_disjoint cpl inst s` >- suspend "covered" >>
  Cases_on `decode_read_at fn inst s`
  >- (conj_tac >-
        (strip_tac >>
         `asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own 1 ss` by
           (irule create_window_decode_read >> simp[] >> metis_tac[]) >>
         irule asm_own_read_trace_mono >> qexists_tac `1` >>
         qpat_assum `asm_own_read_trace _ _ _ _ _ 1 _` mp_tac >>
         simp[NoAsms]) >>
      strip_tac >> rpt gen_tac >> strip_tac >>
      Cases_on `h` >- fs[] >>
      drule_all window_decode_abort_budget >> simp[]) >>
  SUBGOAL_THEN
    ``~(\fn inst s. window_pin (window_pred cpl) j RQ SZ0 rq0 RD0 fn inst s)
      fn inst (window_state n pad s)`` ASSUME_TAC
  >- (simp[] >> metis_tac[SIMP_RULE (srw_ss()) [] window_pred_transport]) >>
  drule_all window_selected_read >>
  disch_then (qx_choosel_then [`out`,`pre`,`mid`,`off`,`read_size`,`stk`]
    (map_every assume_tac o CONJUNCTS)) >>
  drule_all (Q.INST [
    `M` |-> `\fn inst s. window_pin (window_pred cpl) j RQ SZ0 rq0 RD0 fn inst s`]
    (INST_TYPE [alpha |-> ``:ir_function``] window_read_walk)) >>
  disch_then (assume_tac o BETA_RULE) >>
  `!w. ?post bs.
    sym_steps_own p env own post (own_decode_read_result off read_size w mid) = SymOK bs /\
    pre + 1 + post <= LENGTH p /\
    (!i u. i < post /\
      sym_steps_own p env own i (own_decode_read_result off read_size w mid) = SymOK u ==>
      u.sym_base.as_pc < LENGTH p /\
      sym_gas_ok (2 * dimword (:256)) (EL u.sym_base.as_pc p) u.sym_stack) /\
    (window_fields bb j s SZ rq RD SZ0 rq0 ==>
      asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own
        (j - s.vs_inst_idx) bs) /\
    (n = LENGTH s.vs_outcomes /\ pad = [] ==>
      !t h. window_agree tv s t /\
        create_halt_run (\fn i u. inst_create_size_ok i u) fn bb j {} t /\
        j - s.vs_inst_idx <= h ==>
        sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h
          (SUC ((LENGTH bb.bb_instructions - SUC s.vs_inst_idx) * (LENGTH p + 8))) bs)` by
    (qx_gen_tac `w` >>
     qpat_assum `!w. ?post a' ss'. _` (qspec_then `w`
       (qx_choosel_then [`post`,`a'`,`bs`] (map_every assume_tac o CONJUNCTS))) >>
     qabbrev_tac `next = update_var out w s with vs_inst_idx := SUC s.vs_inst_idx` >>
     qpat_assum `!t b bs m ts. _ ==> _` (qspecl_then [`next`, `a'`, `bs`, `n`, `out INSERT tv`] mp_tac) >>
     impl_tac >-
       (qpat_assum `!w. create_halt_run _ _ _ _ (out INSERT tv) _` (qspec_then `w` mp_tac) >>
        BETA_TAC >> simp[Abbr `next`, update_var_def]) >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     qexistsl_tac [`post`,`bs`] >> asm_rewrite_tac[] >>
     conj_tac >-
       (strip_tac >>
        `window_fields bb j next SZ rq RD SZ0 rq0` by
          (mp_tac (Q.INST [`t` |-> `next`] window_fields_step) >>
           impl_tac >- simp[Abbr `next`, update_var_def] >> simp[NoAsms]) >>
        qpat_assum `window_fields bb j next SZ rq RD SZ0 rq0 ==> _`
          (fn th => first_assum (ACCEPT_TAC o MATCH_MP th))) >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     drule_all window_size_walk_read >>
     disch_then (qx_choose_then `t'` (map_every assume_tac o CONJUNCTS)) >>
     qpat_assum `n = LENGTH next.vs_outcomes /\ pad = [] ==> _` mp_tac >>
     impl_tac >- fs[Abbr `next`, update_var_def] >>
     disch_then (qspecl_then [`t'`,`h`] mp_tac) >>
     impl_tac >-
       (qpat_assum `!w. window_agree (out INSERT tv) _ t'` (qspec_then `w` mp_tac) >>
        BETA_TAC >> simp[Abbr `next`, update_var_def]) >>
     simp[Abbr `next`, update_var_def, NoAsms]) >>
  conj_tac >-
    (strip_tac >> simp[Once asm_own_read_trace_def] >> disj2_tac >>
     qexistsl_tac [`pre`,`mid`,`off`,`read_size`,`stk`] >> asm_rewrite_tac[] >>
     qx_gen_tac `w` >>
     qpat_assum `!w. ?post bs. _` (qspec_then `w` strip_assume_tac) >>
     irule asm_own_read_trace_prepend >> qexistsl_tac [`post`,`bs`] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `window_fields bb j s SZ rq RD SZ0 rq0 ==> _` mp_tac >>
     impl_tac >- first_assum ACCEPT_TAC >> simp[NoAsms]) >>
  disch_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `h` >- fs[] >>
  qpat_assum `s.vs_inst_idx = t.vs_inst_idx` (PURE_REWRITE_TAC o single o SYM) >>
  `pre + 1 <= LENGTH p` by
    (qpat_assum `!w. ?post bs. _` (qspec_then `0w` strip_assume_tac) >>
     decide_tac) >>
  `LENGTH bb.bb_instructions - s.vs_inst_idx =
    SUC (LENGTH bb.bb_instructions - SUC s.vs_inst_idx)` by decide_tac >>
  match_mp_tac (Q.INST [`n` |-> `pre`, `a` |-> `mid`, `off` |-> `off`,
    `read_size` |-> `read_size`, `stk` |-> `stk`] sym_protected_within_read) >>
  BETA_TAC >>
  conj_tac >-
    (BETA_TAC >>
     qpat_assum `LENGTH bb.bb_instructions - s.vs_inst_idx = SUC _`
       (PURE_ONCE_REWRITE_TAC o single) >>
     PURE_REWRITE_TAC [MULT_CLAUSES] >> decide_tac) >>
  rpt (conj_tac >- first_assum (ACCEPT_TAC o BETA_RULE)) >>
  qx_gen_tac `w` >>
  qpat_assum `!w. ?post bs. _` (qspec_then `w` strip_assume_tac) >>
  irule sym_protected_within_mono >>
  qexists_tac `post + SUC ((LENGTH bb.bb_instructions - SUC s.vs_inst_idx) * (LENGTH p + 8))` >>
  conj_tac >-
    (BETA_TAC >>
     qpat_assum `LENGTH bb.bb_instructions - s.vs_inst_idx = SUC _`
       (PURE_ONCE_REWRITE_TAC o single) >>
     PURE_REWRITE_TAC [MULT_CLAUSES] >> decide_tac) >>
  irule sym_protected_within_prepend >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `bs` >> asm_rewrite_tac[] >>
  rename1 `SUC (j - s.vs_inst_idx) <= SUC h` >>
  qpat_assum `n = LENGTH s.vs_outcomes /\ pad = [] ==> !t h. _` mp_tac >>
  impl_tac >- fs[] >>
  disch_then (qspecl_then [`t`,`h`] mp_tac) >>
  impl_tac >- (BETA_TAC >> fs[] >> decide_tac) >>
  fs[]
QED

Resume window_active_general[covered]:
  qpat_x_assum `!t b bs m ts. _ ==> _` kall_tac >>
  SUBGOAL_THEN
    ``(\fn inst s. window_pin (window_pred cpl) j RQ SZ0 rq0 RD0 fn inst s)
      fn inst (window_state n pad s)`` ASSUME_TAC
  >- (simp[] >> metis_tac[SIMP_RULE (srw_ss()) [] window_pred_transport]) >>
  drule_all window_covered_read_counted >> strip_tac >>
  qabbrev_tac `ts = if ?x. MEM (Var x) inst.inst_operands /\ x IN tv then
    tv UNION set inst.inst_outputs else tv` >>
  qpat_x_assum `!steps t b bs m ts. _`
    (qspecl_then [`steps`, `s'`, `a'`, `ss'`, `n`, `ts`] mp_tac) >>
  impl_tac >-
    (qpat_assum `create_halt_run _ _ _ _ ts (window_state n pad s')` mp_tac >>
     BETA_TAC >> simp[Abbr `ts`]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >-
    (strip_tac >> qpat_assum `_ ==> asm_own_read_trace _ _ _ _ _ _ ss` mp_tac >>
     impl_tac >- simp[] >> simp[NoAsms]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
    Eff_MEMORY NOTIN write_effects inst.inst_opcode /\
    write_effects inst.inst_opcode = empty_effects` by fs[MEM,write_effects_def,empty_effects_def] >>
  `tv SUBSET ts /\ ((?x. MEM (Var x) inst.inst_operands /\ x IN tv) ==>
    set inst.inst_outputs SUBSET ts)` by
    (Cases_on `?x. MEM (Var x) inst.inst_operands /\ x IN tv` >> simp[Abbr `ts`]) >>
  mp_tac (Q.INST [`s'` |-> `s'`, `t` |-> `t`, `ts` |-> `ts`]
    (INST_TYPE [alpha |-> ``:ir_function``] window_size_walk_advance)) >>
  impl_tac >- (BETA_TAC >> fs[MEM]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `t'` (map_every assume_tac o CONJUNCTS))) >>
  qpat_assum `n = LENGTH s'.vs_outcomes /\ pad = [] ==> _` mp_tac >>
  impl_tac >- fs[] >>
  disch_then (qspecl_then [`t'`,`h`] mp_tac) >>
  impl_tac >- (BETA_TAC >> fs[] >> rpt conj_tac >>
    (first_assum ACCEPT_TAC ORELSE decide_tac)) >>
  fs[]
QED
Finalise window_active_general[local]


Triviality window_entry_ready_counted:
  entry_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn entry s ast
    ra pc_ret rest mem0 ret srest labs0 ss /\
  code_labels_agree prog lo /\
  focus_s7_symbolic_context_own T unit prog /\
  s.vs_inst_idx = LENGTH (get_params (HD fn.fn_blocks).bb_instructions) ==>
  ?steps ast1 ss1.
    steps <= LENGTH prog /\
    sym_steps_own prog env own steps ss = SymOK ss1 /\
    (!i u. i < steps /\ sym_steps_own prog env own i ss = SymOK u ==>
      u.sym_base.as_pc < LENGTH prog /\
      sym_gas_ok (2 * dimword (:256)) (EL u.sym_base.as_pc prog) u.sym_stack) /\
    active_frame_symbolic_plan_own lo env own rpolicy unit cpl prog fn s ast1
      ra rest mem0 ret srest labs0 ss1
Proof
  pure_rewrite_tac [entry_frame_symbolic_plan_own_def, focus_s7_symbolic_context_own_def] >>
  strip_tac >>
  qpat_x_assum `entry_frame_plan_reloc _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [entry_frame_plan_reloc_def]) >>
  `s.vs_inst_idx = k` by fs[] >>
  `s = entry_bind_pairs
    (entry_param_pairs entry (get_params (HD fn.fn_blocks).bb_instructions)) entry
      with vs_inst_idx := LENGTH (get_params (HD fn.fn_blocks).bb_instructions)` by fs[] >>
  `codegen_ready_fn fn /\ retpc_shape_ok fn /\ opaque_use_ok fn` by
    metis_tac[body_fn_shape] >>
  drule_all region_fn_plan >> strip_tac >>
  drule_all entry_block_plan >> strip_tac >>
  `!off. MEM (SOSpill off) param_ops ==> off < dimword (:256)` by
    metis_tac[entry_step_spill_bound] >>
  `asm_block_at prog ast.as_pc
     (execute_plan cpl.cp_initial_fmp
       (SOLabel (HD fn.fn_blocks).bb_label :: param_ops ++ body_ops)) /\
   asm_block_at prog ast.as_pc
     (execute_plan cpl.cp_initial_fmp
       (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))` by
    (qpat_x_assum `asm_block_at _ _ (execute_plan _ r.sr_plan)` mp_tac >>
     qpat_assum `r.sr_plan = _` (fn th => rewrite_tac[th]) >>
     rewrite_tac[execute_plan_append, stackOpSimTheory.asm_block_at_append] >>
     rpt strip_tac >> fs[]) >>
  `ps1.ps_alloc.sa_next_offset <= r.sr_spill_end` by decide_tac >>
  `?ast1 ss1.
    asm_steps lo (build_offset_to_pc prog) prog
      (LENGTH (execute_plan cpl.cp_initial_fmp
        (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))) ast = AsmOK ast1 /\
    ast1.as_pc = ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp
        (SOLabel (HD fn.fn_blocks).bb_label :: param_ops)) /\
    fn_frame_inv unit.cu_context cpl lo fn ra rest ast.as_memory ps1 s ast1 /\
    sym_steps_mode T prog env own (LENGTH (execute_plan cpl.cp_initial_fmp
        (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))) ss = SymOK ss1 /\
    sym_frame_inv_own lo prog env own unit.cu_context cpl fn ret srest
      ss.sym_mem_labels ps1 ast1 ss1` by
    (irule symFrameBoundaryOwnTheory.sym_entry_prefix_asm_own >> simp[] >>
     conj_tac >-
       (goal_assum (drule_at Any) >> simp[] >>
        qexistsl [`cleanup_caller_height (LENGTH unit.cu_context.ctx_functions)
          unit.cu_context (fcg_analyze unit.cu_context) fn.fn_name`,
          `cleanup_growth_table unit.cu_context (fcg_analyze unit.cu_context)`,
          `lbl_ctr`, `r.sr_spill_base`] >> simp[]) >>
     qexists `entry` >> simp[]) >>
  `!at. MEM at ps1.ps_stack \/ at IN FDOM ps1.ps_spilled ==>
    normalize_operand (dfg_build_function fn) [] at = at` by
    (rpt strip_tac >> irule entry_plan_normalize >> simp[] >> metis_tac[]) >>
  drule_at (Pat `codegen_context_obligations _ _ _`) codegen_invoke_targets_retpc >>
  simp[] >> strip_tac >>
  `!l. FLOOKUP s.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)` by
    gvs[entry_bind_pairs_normal] >>
  `?a'. asm_steps lo (build_offset_to_pc prog) prog
      (LENGTH (execute_plan cpl.cp_initial_fmp
        (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))) ast = AsmOK a' /\
    a'.as_pc = ast.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp
        (SOLabel (HD fn.fn_blocks).bb_label :: param_ops)) /\
    fn_frame_inv unit.cu_context cpl lo fn ra rest ast.as_memory ps1 s a' /\
    create_safe_prefix lo (build_offset_to_pc prog) prog
      (LENGTH (execute_plan cpl.cp_initial_fmp
        (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))) ast` by
    (irule fnEntryParamsTheory.entry_prefix_asm_exact_reloc >>
     simp[] >> metis_tac[LESS_EQ_REFL]) >>
  `LENGTH (execute_plan cpl.cp_initial_fmp
    (SOLabel (HD fn.fn_blocks).bb_label :: param_ops)) <= LENGTH prog` by
    (irule asm_block_at_length >> qexists_tac `ast.as_pc` >> first_assum ACCEPT_TAC) >>
  `sym_steps_own prog env own
    (LENGTH (execute_plan cpl.cp_initial_fmp
      (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))) ss = SymOK ss1` by
    fs[sym_steps_mode_def] >>
  qexistsl [`LENGTH (execute_plan cpl.cp_initial_fmp
    (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))`, `ast1`, `ss1`] >>
  asm_rewrite_tac[] >>
  conj_tac >-
    (mp_tac (Q.INST [`a` |-> `ast`, `p` |-> `prog`, `ss'` |-> `ss1`,
       `steps` |-> `LENGTH (execute_plan cpl.cp_initial_fmp
         (SOLabel (HD fn.fn_blocks).bb_label :: param_ops))`] window_symbolic_gas_prefix) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[NoAsms]) >>
  simp[active_frame_symbolic_plan_own_def] >>
  irule_at Any entry_body_plan_reloc >> simp[] >>
  qexistsl [`ps_end`, `ps_after`, `ps1`, `pc_ret`, `ast.as_pc`,
    `param_ops`, `lbl_ctr`, `i`, `body_ops`] >>
  gvs[entry_bind_pairs_normal, APPEND] >>
  fs[fn_entry_state_rel_def] >> metis_tac[]
QED

Triviality window_entry_general:
  EVERY inst_wf bb.bb_instructions /\
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  entry_frame_symbolic_plan_own lo env own rp unit cpl p fn entry s a
    ra pc_ret rest mem0 ret srest labs ss /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  n <= LENGTH s.vs_outcomes /\
  create_halt_run (window_pin (window_pred cpl) j RQ SZ0 rq0 RD0)
    fn bb j tv (window_state n pad s) ==>
  (window_fields bb j s SZ rq RD SZ0 rq0 ==>
    asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own
      (SUC (j - s.vs_inst_idx)) ss) /\
  (n = LENGTH s.vs_outcomes /\ pad = [] /\
    create_halt_run (\fn i u. inst_create_size_ok i u) fn bb j {} s ==>
    !h. SUC (j - s.vs_inst_idx) <= h ==>
    sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own h
      (LENGTH p + 8 + window_budget bb s p) ss)
Proof
  qid_spec_tac `tv` >>
  measureInduct_on `j - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_inst_idx <= LENGTH (get_params (HD fn.fn_blocks).bb_instructions)` by
    fs[entry_frame_symbolic_plan_own_def, entry_frame_plan_reloc_def] >>
  Cases_on `s.vs_inst_idx = LENGTH (get_params (HD fn.fn_blocks).bb_instructions)`
  >- (drule_all window_entry_ready_counted >> strip_tac >>
      drule_all window_active_general >>
      disch_then (qspecl_then [`rq`, `SZ`, `RD`] (map_every assume_tac o CONJUNCTS)) >>
      conj_tac >- (strip_tac >> metis_tac[asm_own_read_trace_prepend]) >>
      disch_then (map_every assume_tac o CONJUNCTS) >> rpt strip_tac >>
      irule sym_protected_within_mono >>
      qexists_tac `steps + window_budget bb s p` >>
      conj_tac >- decide_tac >>
      irule sym_protected_within_prepend >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexists_tac `ss1` >> asm_rewrite_tac[] >>
      qpat_assum `n = LENGTH s.vs_outcomes /\ pad = [] ==> _` mp_tac >>
      impl_tac >- fs[] >>
      disch_then (qspecl_then [`s`, `h`] mp_tac) >> fs[]) >>
  `s.vs_inst_idx < LENGTH (get_params (HD fn.fn_blocks).bb_instructions)` by decide_tac >>
  drule_all window_entry_next_block >>
  disch_then (qx_choosel_then [`s'`, `tv'`, `inst`] (map_every assume_tac o CONJUNCTS)) >>
  first_x_assum (qspec_then `s'.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `s'` mp_tac) >> asm_rewrite_tac[] >>
  disch_then (qspec_then `tv'` mp_tac) >>
  impl_tac >-
    (qpat_assum `create_halt_run _ _ _ _ tv' _` mp_tac >>
     BETA_TAC >> simp[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >-
    (strip_tac >>
     irule asm_own_read_trace_mono >> qexists_tac `SUC (j - SUC s.vs_inst_idx)` >>
     conj_tac >- decide_tac >>
     qpat_assum `_ ==> asm_own_read_trace _ _ _ _ _ _ ss` mp_tac >>
     impl_tac >- (BETA_TAC >> fs[]) >>
     fs[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt strip_tac >>
  `create_halt_run (\fn i u. inst_create_size_ok i u) fn bb j {} s'` by
    (`s.vs_inst_idx <> j` by decide_tac >>
     drule_all (Q.INST [`t` |-> `s`] window_size_walk_plain) >>
     disch_then (CONJUNCTS_THEN2 assume_tac (qx_choose_then `u` strip_assume_tac)) >>
     `u = s'` by
       (qpat_assum `block_step bb s = (OK u,F)` mp_tac >>
        qpat_assum `block_step bb s = (OK s',F)` (fn th => simp_tac (srw_ss()) [th, NoAsms])) >>
     fs[]) >>
  irule sym_protected_within_mono >>
  qexists_tac `LENGTH p + 8 + window_budget bb s' p` >>
  conj_tac >-
    (simp[LE_MULT_RCANCEL] >> decide_tac) >>
  qpat_assum `_ ==> !h. _` mp_tac >>
  impl_tac >- (BETA_TAC >> fs[]) >>
  disch_then (qspec_then `h` mp_tac) >>
  impl_tac >- decide_tac >>
  fs[]
QED

Theorem window_active_trace[local]:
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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `n <= LENGTH s.vs_outcomes` by decide_tac >>
  drule_all window_active_general >>
  disch_then (qspecl_then [`rq`,`SZ`,`RD`] (mp_tac o CONJUNCT1)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms]
QED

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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `n <= LENGTH s.vs_outcomes` by decide_tac >>
  drule_all window_entry_general >>
  disch_then (qspecl_then [`rq`,`SZ`,`RD`] (mp_tac o CONJUNCT1)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms]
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



Triviality window_context_budget:
  MEM fn unit.cu_context.ctx_functions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  LENGTH p + 8 + window_budget bb s p <=
    SUC (SUC (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))) *
      (LENGTH p + 8))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule lookup_block_MEM >> strip_tac >>
  `!(xs:instruction list) xss. MEM xs xss ==> LENGTH xs <= LENGTH (FLAT xss)` by
    (simp[MEM_SPLIT] >> rpt strip_tac >> simp[FLAT_APPEND]) >>
  `MEM bb.bb_instructions (MAP (\b. b.bb_instructions) fn.fn_blocks)` by
    (simp[MEM_MAP] >> qexists_tac `bb` >> simp[]) >>
  `MEM (fn_insts fn) (MAP fn_insts unit.cu_context.ctx_functions)` by
    (simp[MEM_MAP] >> qexists_tac `fn` >> simp[]) >>
  `LENGTH bb.bb_instructions <= LENGTH (fn_insts fn)` by
    (simp[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat] >> first_x_assum irule >> simp[]) >>
  `LENGTH (fn_insts fn) <= LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))` by
    (first_x_assum irule >> simp[]) >>
  PURE_REWRITE_TAC [MULT_CLAUSES] >>
  `(LENGTH bb.bb_instructions - s.vs_inst_idx) * (LENGTH p + 8) <=
    LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions)) * (LENGTH p + 8)` by
    (simp[LE_MULT_RCANCEL] >> decide_tac) >>
  decide_tac
QED

Triviality window_normal_general:
  EVERY inst_wf bb.bb_instructions /\
  code_labels_agree p lo /\ focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  normal_frame_symbolic_plan_own T lo env own rp unit cpl p vs0 es0
    (JointConfig stk PG G tn fn inst s oms om hs h) a ss /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  n <= LENGTH s.vs_outcomes /\
  create_halt_run (window_pin (window_pred cpl) j RQ SZ0 rq0 RD0)
    fn bb j tv (window_state n pad s) ==>
  (window_fields bb j s SZ rq RD SZ0 rq0 ==>
    asm_own_read_trace (window_exit env own RQ SZ rq RD) (\a. T) p env own
      (SUC (j - s.vs_inst_idx)) ss) /\
  (n = LENGTH s.vs_outcomes /\ pad = [] /\
    create_halt_run (\fn i u. inst_create_size_ok i u) fn bb j {} s ==>
    sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env own
      (SUC (j - s.vs_inst_idx))
      (SUC (SUC (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))) *
         (LENGTH p + 8))) ss)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM fn unit.cu_context.ctx_functions` by
    (fs[normal_frame_symbolic_plan_own_def]
     >- (fs[active_frame_symbolic_plan_own_def] >>
         drule body_plan_inv_facts_reloc >> simp[]) >>
     fs[entry_frame_symbolic_plan_own_def, entry_frame_plan_reloc_def, MEM_EL] >>
     metis_tac[]) >>
  drule_all window_context_budget >> disch_then (qspec_then `p` assume_tac) >>
  fs[normal_frame_symbolic_plan_own_def]
  >- (drule_all (SIMP_RULE (srw_ss()) [] window_active_general) >>
      disch_then (qspecl_then [`rq`, `SZ`, `RD`] (map_every assume_tac o CONJUNCTS)) >>
      conj_tac >- (BETA_TAC >> first_assum ACCEPT_TAC) >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      irule sym_protected_within_mono >> qexists_tac `window_budget bb s p` >>
      conj_tac >- decide_tac >>
      qpat_assum `n = LENGTH s.vs_outcomes /\ pad = [] ==> _` mp_tac >>
      impl_tac >- fs[] >>
      disch_then (qspecl_then [`s`,`SUC (j - s.vs_inst_idx)`] mp_tac) >>
      simp[]) >>
  drule_all (SIMP_RULE (srw_ss()) [] window_entry_general) >>
  disch_then (qspecl_then [`rq`, `SZ`, `RD`] (map_every assume_tac o CONJUNCTS)) >>
  conj_tac >- (BETA_TAC >> first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule sym_protected_within_mono >> qexists_tac `LENGTH p + 8 + window_budget bb s p` >>
  conj_tac >- (BETA_TAC >> fs[]) >>
  qpat_assum `_ ==> !h. _` mp_tac >>
  impl_tac >- fs[] >>
  disch_then (qspec_then `SUC (j - s.vs_inst_idx)` mp_tac) >> simp[]
QED

Theorem create_window_general_proof:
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
  n <= LENGTH s0.vs_outcomes ==>
  ((window_gas_count bb j s0 <= LENGTH s0.vs_gas_readings ==>
    ?ht RQ SZ rq RD.
      asm_own_read_trace (window_exit env vs0.vs_code RQ SZ rq RD) (\a. T)
        prog env vs0.vs_code ht ss0 /\
      create_halt_run (window_pin (window_pred cpl) j RQ SZ rq (RD ++ pad))
        fn0 bb j {} (window_state n pad s0)) /\
  (~(window_gas_count bb j s0 <= LENGTH s0.vs_gas_readings) ==>
    ?ht RQ. LENGTH RQ <= LENGTH s0.vs_requests + n /\
      !SZ rq RD. asm_own_read_trace (window_exit env vs0.vs_code RQ SZ rq RD)
        (\a. T) prog env vs0.vs_code ht ss0)) /\
  (n = LENGTH s0.vs_outcomes /\ pad = [] /\
    create_halt_run (\fn i v. inst_create_size_ok i v) fn0 bb j {} s0 ==>
    sym_protected_within (sym_gas_ok (2 * dimword (:256))) prog env vs0.vs_code
      (SUC (j - s0.vs_inst_idx))
      (SUC (SUC (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))) *
        (LENGTH prog + 8))) ss0)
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
  conj_tac >- suspend "traces" >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (SIMP_RULE (srw_ss()) [] window_normal_general) >>
  disch_then (qspecl_then [`rq0`,`SZ0`,`RD0`] (mp_tac o CONJUNCT2)) >>
  fs[]
QED

Resume create_window_general_proof[traces]:
  conj_tac >> strip_tac
  >- (qexistsl_tac [`SUC (j - s0.vs_inst_idx)`,`RQ`,`SZ0`,`rq0`,
          `DROP (window_gas_count bb j s0) s0.vs_gas_readings`] >>
      `RD0 = DROP (window_gas_count bb j s0) s0.vs_gas_readings ++ pad` by
        fs[DROP_APPEND1] >>
      conj_tac >-
        (irule (SIMP_RULE (srw_ss()) []
          (DISCH_ALL (CONJUNCT1 (UNDISCH window_normal_general)))) >> simp[] >>
         metis_tac[]) >>
      fs[]) >>
  qexistsl_tac [`SUC (j - s0.vs_inst_idx)`,`RQ`] >>
  conj_tac >- fs[LENGTH_TAKE] >>
  rpt gen_tac >>
  irule (SIMP_RULE (srw_ss()) []
          (DISCH_ALL (CONJUNCT1 (UNDISCH window_normal_general)))) >> simp[] >> metis_tac[]
QED
Finalise create_window_general_proof[local]

Theorem create_window_general = BETA_RULE create_window_general_proof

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
  mp_tac (Q.SPECL [
    `rpolicy`, `unit`, `cpl`, `prog`, `lo`, `env`, `vs0`, `es0`,
    `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`,
    `ast0`, `ss0`, `bb`, `j`, `n`, `pad`] create_window_general) >>
  impl_tac >- (BETA_TAC >> fs[] >> decide_tac) >>
  disch_then (mp_tac o CONJUNCT1) >> simp[NoAsms]
QED

Theorem create_window_induction = BETA_RULE create_window_induction_proof

Theorem create_window_gas_bound:
  !rpolicy unit cpl prog lo env vs0 es0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 ast0 ss0 bb j.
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
  create_halt_run
    (\fn i v. (decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v) /\
              inst_create_size_ok i v)
    fn0 bb j {} s0 ==>
    sym_protected_within (sym_gas_ok (2 * dimword (:256))) prog env vs0.vs_code
      (SUC (j - s0.vs_inst_idx))
      (SUC (SUC (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))) *
        (LENGTH prog + 8))) ss0
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all window_normal_wf >> strip_tac >>
  mp_tac (Q.SPECL [
    `rpolicy`, `unit`, `cpl`, `prog`, `lo`, `env`, `vs0`, `es0`,
    `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`,
    `ast0`, `ss0`, `bb`, `j`, `LENGTH s0.vs_outcomes`, `[]`] create_window_general) >>
  simp[venom_state_fupdcanon] >>
  impl_tac >-
    (irule create_halt_run_mono >> simp[] >>
     first_assum (irule_at Any) >> simp[]) >>
  disch_then (irule o CONJUNCT2) >> simp[] >>
  irule create_halt_run_mono >> simp[] >>
  first_assum (irule_at Any) >> simp[]
QED
