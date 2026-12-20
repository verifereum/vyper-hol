Theory o2FmpBlockExit
Ancestors
  o2FmpLoweringContext o2FmpLoweringHandoffDefs o2PassContract o1PassContract
  fmpStageBlockSimCode fmpStageOpBase fmpStageFocus fmpStageRel fmpStageOpCode
  fmpStageTermSimBasic fmpStageTermSimSelfdestruct fmpStageTermSimReturn fmpStageFmpStepsRetExec
  fmpStageOpFrameForwardFetch fmpStageOpFrameForwardScalars fmpStageOpFrameForwardAbort
  fmpStageCoverForwardAssemble fmpStageCoverForwardBoundary fmpLowerDefs
  decodeStopReach decodeAbortBlock decodeAbortDefs ptrDiscipline ptrSafeRun
  ptrStaticDiscipline contextActiveInstProps o2UnitShapeDefs fmpWfDefs
  finite_map pred_set words
  o1LowerDloadShared contextCodegenRel fmpRestoreCheck passSimulationDefs
  venomExecSemantics venomState venomInst venomWf list
  dftGasToListReachBoundary frameReachableAssignAlias o1LowerDloadRequestForward
  midRu45Padding gasEvents stateEquiv o2FmpSplice

Theorem fmp_exit_step_readings[local]:
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS ==>
  lift_result (\u v. v = u with vs_gas_readings := zs)
    (\u v. v = u with vs_gas_readings := zs)
    (\u v. v = u with vs_gas_readings := zs)
    (step_inst k C i s) (step_inst k C i (s with vs_gas_readings := zs))
Proof
  strip_tac >>
  mp_tac (Q.INST [`fuel` |-> `k`, `gs` |-> `zs`] gas_step_prefix_result) >>
  simp[gas_events_step_def]
QED

Theorem fmp_exit_focus_readings[local]:
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo restored
    fn fn' PG G tn s t fl ==>
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo restored
    fn fn' PG G tn (s with vs_gas_readings := zs) (t with vs_gas_readings := zs) fl
Proof
  simp[fmp_focus_rel_at_def, fmp_frame_rel_at_readings, ld_shared_agree_def]
QED

Theorem fmp_stretch_block_exit_facts[local]:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\
  MEM inst.inst_opcode [RETURNDATACOPY; REVERT; RETURN; SELFDESTRUCT; RET] ==>
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  o1_fn_shape_at ShapeO2 X fn /\ wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\ taint_ok fn tn inst s /\
  taint_within D X (fmp_src_root vs' fmp gf) /\
  ?P. fn_static_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `?stk1. stack_gas_variant _ stk1 /\ _` (qx_choose_then `stk1` strip_assume_tac) >>
  `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (irule frame_reachable_while_not_decode_stop >>
     gvs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
  drule frame_reachable_functions_member >> strip_tac >>
  `o1_fn_shape_at ShapeO2 X fn` by
    fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
  `wf_function fn /\ opaque_use_ok fn` by fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gf)` by fs[fmp_stretch_root_def] >>
  qpat_x_assum `fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def]) >>
  `all_reachable fn /\ fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn` by
    fs[fmp_free_ctx_def, EVERY_MEM] >>
  `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      (fmp_src_root vs' fmp gf) X stk1 PG G tn fn inst (s with vs_gas_readings := zs0) /\
     ~decode_stop G tn fn (s with vs_gas_readings := zs0)` by
    (irule frame_reachable_while_not_decode_stop >>
     gvs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
  `taint_ok fn tn inst (s with vs_gas_readings := zs0)` by metis_tac[ptr_state_ok_def] >>
  `taint_ok fn tn inst s` by
    (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> fs[MEM] >>
     gvs[taint_ok_def, source_memory_read_ranges_def, memory_range_of_operands_def]) >>
  rename1 `EVERY (fn_static_ptr_ok P) X.ctx_functions` >>
  `FDOM G SUBSET fn_pv P fn` by
    (drule fmp_stage_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[]) >>
  simp[] >> qexists_tac `P` >> fs[EVERY_MEM]
QED

Theorem fmp_focus_memory_exit_point[local]:
  wf_function fn /\ active_inst fn inst s /\ MEM inst.inst_opcode [RETURN; REVERT] /\
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo T fn fn' PG G tn s t fl /\
  elo < dimword (:256) ==>
  lo < dimword (:256) /\ active_inst fn' inst t
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `lo < dimword (:256)` by (
    `fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t` by
      (simp[fmp_frame_rel_at_iff] >> qexistsl [`infos`, `ctx`, `runner`, `seed`] >> simp[]) >>
    drule fmp_frame_frontier_bound >> metis_tac[]) >>
  simp[] >> qpat_x_assum `MEM _ _` mp_tac >> simp[MEM] >> strip_tac >>
  mp_tac (Q.INST [`restored` |-> `T`, `tv` |-> `tn.t_var`] fmp_frame_target_inst_at) >>
  simp[MEM, pre_fmp_opcode_def]
QED

Theorem fmp_stretch_decode_abort:
  fmp_stretch_root D X X' vs' fmp eom gr /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  active_inst fn inst s /\ decode_stop G tn fn s /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo restored
    fn fn' PG G tn s t fl /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt ==>
  decode_abort_prefix_at bt t /\ get_instruction bt t.vs_inst_idx = SOME inst /\
  !k k'. ?se te.
    exec_block k X bb s = Abort Revert_abort se /\
    exec_block k' X' bt t = Abort Revert_abort te /\
    te.vs_returndata = se.vs_returndata /\
    LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def]) >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gr)` by fs[fmp_stretch_root_def] >>
  qpat_x_assum `fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def]) >>
  `all_reachable fn /\ pre_fmp_syntax_ok fn` by fs[fmp_free_ctx_def, EVERY_MEM] >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  drule_all fmp_frame_decode_prefix >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  `decode_abort_prefix_at bb s` by metis_tac[decode_stop_at_block] >>
  rpt gen_tac >>
  mp_tac (Q.INST [`s` |-> `s`, `C` |-> `X`, `fuel` |-> `k`]
    decode_abort_block_observations) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `se` strip_assume_tac) >>
  mp_tac (Q.INST [`fn` |-> `fn'`, `bb` |-> `bt`, `s` |-> `t`, `C` |-> `X'`, `fuel` |-> `k'`]
    decode_abort_block_observations) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `te` strip_assume_tac) >>
  qexistsl [`se`, `te`] >> fs[ld_shared_agree_def]
QED

Theorem fmp_stretch_revert_forward:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\
  active_inst fn inst s /\ ctx.ctx_entry = X.ctx_entry /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F
    fn fn' PG G tn s t fl /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
  revert_forward_pair bb s.vs_inst_idx j /\
  (!a b. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bt.bb_instructions)) a b ==>
    eval_operand a t = eval_operand b t) /\
  exec_block k X bb s = Abort reason se ==>
  revert_forward_pair bt t.vs_inst_idx (t.vs_inst_idx + (j - s.vs_inst_idx)) /\
  (!h. h <= j - s.vs_inst_idx ==>
    get_instruction bb (s.vs_inst_idx+h) = get_instruction bt (t.vs_inst_idx+h)) /\
  !k'. ?te. exec_block k' X' bt t = Abort reason te /\
            te.vs_returndata = se.vs_returndata /\
            LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `?stk1. stack_gas_variant _ stk1 /\ _` (qx_choose_then `stk1` strip_assume_tac) >>
  drule frame_reachable_functions_member >> strip_tac >>
  `o1_fn_shape_at ShapeO2 X fn` by
    fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
  `wf_function fn /\ opaque_use_ok fn /\
    (fn_is_context_entry ctx fn ==> entry_fn_no_params fn)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def, fn_is_context_entry_def] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[wf_function_def, active_inst_lookup_distinct, optionTheory.SOME_11] >>
  (Q.SUBGOAL_THEN `inst.inst_opcode = RETURNDATACOPY /\
    ?dst src sz. inst.inst_operands = [dst;src;sz]` strip_assume_tac >-
    (fs[revert_forward_pair_def] >> metis_tac[optionTheory.SOME_11])) >>
  `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
     (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (irule frame_reachable_while_not_decode_stop >>
     gvs[pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gf)` by fs[fmp_stretch_root_def] >>
  qpat_x_assum `fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def]) >>
  `all_reachable fn /\ fn.fn_fmp_signature = NONE` by fs[fmp_free_ctx_def, EVERY_MEM] >>
  rename1 `EVERY (fn_static_ptr_ok P) X.ctx_functions` >>
  `fn_static_ptr_ok P fn` by fs[EVERY_MEM] >>
  `FDOM G SUBSET fn_pv P fn` by
    (drule fmp_stage_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[]) >>
  `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      (fmp_src_root vs' fmp gf) X stk1 PG G tn fn inst (s with vs_gas_readings := zs0) /\
     ~decode_stop G tn fn (s with vs_gas_readings := zs0)` by
    (irule frame_reachable_while_not_decode_stop >>
     gvs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
  `taint_ok fn tn inst (s with vs_gas_readings := zs0)` by metis_tac[ptr_state_ok_def] >>
  `taint_ok fn tn inst s` by
    (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> fs[MEM] >>
     gvs[taint_ok_def, source_memory_read_ranges_def, memory_range_of_operands_def]) >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    fn_is_context_entry ctx fn ==> entry_fn_no_params fn` by simp[] >>
  drule_all fmp_frame_forward_fetch_at >> strip_tac >>
  `bb' = bt` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bb' = bt` SUBST_ALL_TAC >>
  `!x. eval_operand src s = SOME x ==> eval_operand src t = SOME x` by
    (rpt strip_tac >> irule fmp_frame_forward_copy_scalar >> metis_tac[MEM, active_inst_mem_fn_insts]) >>
  `!x. eval_operand sz s = SOME x ==> eval_operand sz t = SOME x` by
    (rpt strip_tac >> irule fmp_frame_forward_copy_scalar >> metis_tac[MEM, active_inst_mem_fn_insts]) >>
  `get_instruction bt t.vs_inst_idx = SOME inst` by
    (qpat_assum `!h. h <= _ ==> get_instruction bb _ = _`
       (qspec_then `0` assume_tac) >> fs[] >> metis_tac[]) >>
  `fmp_stage_lowered infos ctx runner fn fn' /\ s.vs_current_bb = t.vs_current_bb /\
   s.vs_labels = t.vs_labels /\
   (!v x. FLOOKUP s.vs_vars v = SOME x ==> ?y. FLOOKUP t.vs_vars v = SOME y)` by
    (fs[fmp_frame_rel_at_def, fmp_env_rel_def] >> metis_tac[]) >>
  `revert_forward_pair bt t.vs_inst_idx (t.vs_inst_idx + (j - s.vs_inst_idx))` by
    (mp_tac (Q.INST [`lbl` |-> `s.vs_current_bb`, `p` |-> `s.vs_inst_idx`,
        `tp` |-> `t.vs_inst_idx`, `bb'` |-> `bt`] fmp_cover_forward_fetch_pair) >>
     impl_tac >- (
       simp[] >> rpt strip_tac >>
       qpat_assum `fmp_stage_lowered _ _ _ _ _`
         (strip_assume_tac o SRULE [fmp_stage_lowered_def, LET_THM]) >>
       `fmp_lower_function (strip_ctx_dalloca_restores ctx) sp
          (strip_dalloca_restores fn) = SOME (fn',sp')` by simp[fmp_lower_function_def] >>
       mp_tac (Q.INST [`lbl` |-> `s.vs_current_bb`, `p` |-> `s.vs_inst_idx`,
         `tp` |-> `t.vs_inst_idx`, `bb'` |-> `bt`] fmp_lowered_copy_prefix_same_after) >>
       simp[]) >>
     simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >>
  mp_tac (Q.INST [`C` |-> `X`, `C'` |-> `X'`, `fuel` |-> `k`,
      `fuel'` |-> `k'`, `bb'` |-> `bt`, `s1` |-> `se`] fmp_forward_available_abort_at) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `te` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexists_tac `te` >> simp[] >>
  `se.vs_requests = s.vs_requests /\ te.vs_requests = t.vs_requests` by
    (conj_tac >- (
       mp_tac (Q.INST [`bb'` |-> `bb`, `t` |-> `s`, `t1` |-> `se`,
         `ctx` |-> `X`, `fuel` |-> `k`] ld_forward_fetch_abort_requests) >> simp[]) >>
     mp_tac (Q.INST [`bb'` |-> `bt`, `t1` |-> `te`, `ctx` |-> `X'`,
       `fuel` |-> `k'`] ld_forward_fetch_abort_requests) >> simp[]) >>
  reverse conj_tac >- fs[ld_shared_agree_def] >>
  Cases_on `reason = Revert_abort` >> gvs[] >>
  `!a b. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) a b ==>
    eval_operand a s = eval_operand b s` by
    (qpat_assum `frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s`
       (mp_tac o MATCH_MP frame_alias_reachable_invariant) >> rpt strip_tac >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`bb` |-> `bt`, `s` |-> `t`, `i` |-> `inst`, `C` |-> `X'`,
    `k` |-> `k'`, `j` |-> `t.vs_inst_idx + (j - s.vs_inst_idx)`, `se` |-> `te`]
    fmp_payload_forward_slice) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`bb` |-> `bb`, `s` |-> `s`, `i` |-> `inst`, `C` |-> `X`,
    `k` |-> `k`, `j` |-> `j`, `se` |-> `se`]
    fmp_payload_forward_slice) >>
  simp[] >> strip_tac >> gvs[] >>
  `eval_operand src t = SOME off' /\ eval_operand sz t = SOME len'` by simp[] >>
  gvs[]
QED

Theorem fmp_stretch_stop_sink_invalid:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\
  active_inst fn inst s /\ MEM inst.inst_opcode [STOP; SINK; INVALID] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo T fn fn' PG G tn s t fl /\
  step_inst k X inst s = r /\ terminates r ==>
  active_inst fn' inst t /\
  ?r'. (!k'. step_inst k' X' inst t = r') /\
    case (r,r') of
    | (Halt se, Halt te) => dead_result_rel D r r'
    | (Abort a se, Abort a' te) =>
        a' = a /\ te.vs_returndata = se.vs_returndata /\
        LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | _ => F
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def]) >>
  `taint_within D X (fmp_src_root vs' fmp gf)` by
    (fs[fmp_stretch_root_def, fmp_stage_input_def, o1_static_inv_def] >> metis_tac[]) >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `pre_fmp_opcode inst.inst_opcode /\ is_terminator inst.inst_opcode /\
    ~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by
    fs[MEM, pre_fmp_opcode_def, is_terminator_def] >>
  conj_tac
  >- (irule fmp_frame_target_inst_at >> simp[] >> rpt (goal_assum (drule_at Any)) >> simp[MEM]) >>
  Cases_on `inst.inst_opcode = INVALID`
  >- (qpat_x_assum `step_inst k X inst s = r` mp_tac >>
      simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >> disch_then (SUBST1_TAC o SYM) >>
      simp[halt_state_def, set_returndata_def] >> fs[ld_shared_agree_def]) >>
  `inst.inst_opcode = STOP \/ inst.inst_opcode = SINK` by fs[MEM] >>
  `?se. r = Halt se` by
    (qpat_x_assum `step_inst k X inst s = r` mp_tac >>
     fs[step_inst_non_invoke, step_inst_base_opcode_eqs] >> metis_tac[]) >>
  qpat_x_assum `r = Halt se` SUBST_ALL_TAC >>
  qpat_assum `?stk1. stack_gas_variant _ stk1 /\ _`
    (qx_choose_then `stk1` strip_assume_tac) >>
  `step_inst k X inst (s with vs_gas_readings := zs0) = Halt (se with vs_gas_readings := zs0)` by
    (mp_tac (Q.INST [`i` |-> `inst`,`zs` |-> `zs0`,`C` |-> `X`]
       fmp_exit_step_readings) >>
     impl_tac >- fs[MEM] >>
     Cases_on `step_inst k X inst (s with vs_gas_readings := zs0)` >> simp[lift_result_def]) >>
  mp_tac (Q.INST [`C` |-> `X`, `C'` |-> `X'`, `vs` |-> `fmp_src_root vs' fmp gf`,
      `stk` |-> `stk1`, `s` |-> `s with vs_gas_readings := zs0`,
      `t` |-> `t with vs_gas_readings := zs0`, `fuel` |-> `k`,
      `s1` |-> `se with vs_gas_readings := zs0`] fmp_frame_stop_sink) >>
  (impl_tac >- (fs[active_inst_def,ld_shared_agree_def] >> metis_tac[])) >>
  disch_then (qx_choose_then `te0` strip_assume_tac) >>
  `step_inst k X' inst t = Halt (te0 with vs_gas_readings := t.vs_gas_readings)` by
    (mp_tac (Q.INST [`i` |-> `inst`, `zs` |-> `t.vs_gas_readings`, `C` |-> `X'`,
        `s` |-> `t with vs_gas_readings := zs0`] fmp_exit_step_readings) >>
     impl_tac >- fs[MEM] >>
     simp[venom_state_component_equality] >>
     Cases_on `step_inst k X' inst t` >> simp[lift_result_def,venom_state_component_equality]) >>
  qexists_tac `Halt (te0 with vs_gas_readings := t.vs_gas_readings)` >>
  gvs[step_inst_non_invoke,MEM,dead_result_rel_def]
QED

Theorem fmp_stretch_selfdestruct:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\
  active_inst fn inst s /\ inst.inst_opcode = SELFDESTRUCT /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo T fn fn' PG G tn s t fl /\
  step_inst k X inst s = r /\ terminates r ==>
  active_inst fn' inst t /\
  ?r'. (!k'. step_inst k' X' inst t = r') /\
  case (r,r') of
  | (Halt se,Halt te) => dead_result_rel D r r'
  | (Abort a se,Abort a' te) => a' = a /\ te.vs_returndata = se.vs_returndata /\
      LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
  | _ => F
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac fmp_stretch_block_exit_facts >> simp[MEM] >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  conj_tac
  >- (qpat_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
      mp_tac (Q.INST [`restored` |-> `T`, `fmp0` |-> `w2n vs'.vs_initial_fmp`,
          `raw0` |-> `w2n (fmp : bytes32)`, `eb` |-> `fmp_frame_base (w2n (fmp : bytes32)) stk`,
          `tv` |-> `tn.t_var`] fmp_frame_target_inst_at) >>
      simp[pre_fmp_opcode_def, MEM]) >>
  qpat_assum `?stk1. stack_gas_variant _ stk1 /\ _`
    (qx_choose_then `stk1` strip_assume_tac) >>
  qabbrev_tac `ra = step_inst k X inst (s with vs_gas_readings := zs0)` >>
  `lift_result (\u v. v = u with vs_gas_readings := zs0)
     (\u v. v = u with vs_gas_readings := zs0)
     (\u v. v = u with vs_gas_readings := zs0) r ra` by
    (mp_tac (Q.INST [`i` |-> `inst`,`zs` |-> `zs0`,`C` |-> `X`] fmp_exit_step_readings) >>
     simp[Abbr`ra`]) >>
  `terminates ra` by (Cases_on `r` >> Cases_on `ra` >> fs[lift_result_def,terminates_def]) >>
  drule fmp_exit_focus_readings >> disch_then (qspec_then `zs0` assume_tac) >>
  mp_tac (Q.INST [`fuel` |-> `k`, `C` |-> `X`, `C'` |-> `X'`,
      `vs` |-> `fmp_src_root vs' fmp gf`, `fmp0` |-> `w2n vs'.vs_initial_fmp`,
      `raw0` |-> `w2n (fmp : bytes32)`, `eb` |-> `fmp_frame_base (w2n (fmp : bytes32)) stk`,
      `stk` |-> `stk1`, `s` |-> `s with vs_gas_readings := zs0`,
      `t` |-> `t with vs_gas_readings := zs0`, `r` |-> `ra`]
    fmp_frame_selfdestruct_result) >>
  (impl_tac >- (gvs[Abbr`ra`,active_inst_def,taint_ok_def,source_memory_read_ranges_def] >> metis_tac[])) >>
  disch_then (qx_choose_then `rta` strip_assume_tac) >>
  `lift_result (\u v. v = u with vs_gas_readings := t.vs_gas_readings)
    (\u v. v = u with vs_gas_readings := t.vs_gas_readings)
    (\u v. v = u with vs_gas_readings := t.vs_gas_readings)
    rta (step_inst k X' inst t)` by
    (mp_tac (Q.INST [`i` |-> `inst`, `zs` |-> `t.vs_gas_readings`, `C` |-> `X'`,
        `s` |-> `t with vs_gas_readings := zs0`] fmp_exit_step_readings) >>
      simp[venom_state_component_equality]) >>
  qexists_tac `step_inst k X' inst t` >>
  conj_tac >- simp[step_inst_non_invoke] >>
  Cases_on `r` >> Cases_on `ra` >> fs[lift_result_def] >>
  Cases_on `rta` >> fs[] >>
  Cases_on `step_inst k X' inst t` >> gvs[lift_result_def,dead_result_rel_def]
QED

Theorem fmp_stretch_return:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\
  active_inst fn inst s /\ inst.inst_opcode = RETURN /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo T fn fn' PG G tn s t fl /\
  elo < dimword (:256) /\
  (stk = [] ==> !z. fl = SOME z ==>
    ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl) /\
  step_inst k X inst s = Halt se ==>
  active_inst fn' inst t /\
  ?te. (!k'. step_inst k' X' inst t = Halt te) /\ dead_result_rel D (Halt se) (Halt te)
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac fmp_stretch_block_exit_facts >> simp[MEM] >> strip_tac >>
  qpat_assum `?stk1. stack_gas_variant _ stk1 /\ _`
    (qx_choose_then `stk1` strip_assume_tac) >>
  `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      (fmp_src_root vs' fmp gf) X stk1 PG G tn fn inst (s with vs_gas_readings := zs0) /\
     ~decode_stop G tn fn (s with vs_gas_readings := zs0)` by
    (irule frame_reachable_while_not_decode_stop >>
     gvs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
  `?stk1. stack_gas_variant stk stk1 /\
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      (fmp_src_root vs' fmp gf) X stk1 PG G tn fn inst (s with vs_gas_readings := zs0)` by metis_tac[] >>
  `access_ok (fmp_memory_ceiling eom fl) G fn inst s` by
    (irule (INST_TYPE [alpha |-> numSyntax.num] fmp_stretch_access_ceiling) >>
     qexistsl_tac [`D`,`PG`,`X`,`X'`,`fmp`,`gf`,`gs`,`lo`,`sm`,`stk`,`tn`,`vs'`,`zs0`] >>
     simp[] >> metis_tac[]) >>
  `ptr_use_static_ok P (fn_pv P fn) inst` by
    (irule fmp_static_use_retained >> simp[] >> metis_tac[active_inst_mem_fn_insts]) >>
  `MEM inst.inst_opcode [RETURN; REVERT]` by simp[] >>
  drule_all fmp_focus_memory_exit_point >> strip_tac >>
  `step_inst k X inst (s with vs_gas_readings := zs0) = Halt (se with vs_gas_readings := zs0)` by
    (mp_tac (Q.INST [`i` |-> `inst`,`zs` |-> `zs0`,`C` |-> `X`] fmp_exit_step_readings) >>
     simp[] >> Cases_on `step_inst k X inst (s with vs_gas_readings := zs0)` >> simp[lift_result_def]) >>
  drule fmp_exit_focus_readings >> disch_then (qspec_then `zs0` assume_tac) >>
  mp_tac (Q.INST [`C` |-> `X`, `C'` |-> `X'`, `fuel` |-> `k`,
    `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp : bytes32)`,
    `eb` |-> `fmp_frame_base (w2n (fmp : bytes32)) stk`, `floor` |-> `fl`,
    `vs` |-> `fmp_src_root vs' fmp gf`, `stk` |-> `stk1`,
    `s` |-> `s with vs_gas_readings := zs0`, `t` |-> `t with vs_gas_readings := zs0`,
    `s1` |-> `se with vs_gas_readings := zs0`] fmp_focus_return_halt) >>
  (impl_tac >- (gvs[active_inst_def,taint_ok_def,source_memory_read_ranges_def,
      memory_range_of_operands_def,access_ok_def,codegenRelTheory.source_memory_write_ranges_def,
      in_revert_forward_def] >> metis_tac[])) >>
  disch_then (qx_choose_then `te0` strip_assume_tac) >>
  `step_inst k X' inst t = Halt (te0 with vs_gas_readings := t.vs_gas_readings)` by
    (mp_tac (Q.INST [`i` |-> `inst`, `zs` |-> `t.vs_gas_readings`, `C` |-> `X'`,
        `s` |-> `t with vs_gas_readings := zs0`] fmp_exit_step_readings) >>
     simp[venom_state_component_equality] >>
     Cases_on `step_inst k X' inst t` >> simp[lift_result_def,venom_state_component_equality]) >>
  simp[] >> qexists_tac `te0 with vs_gas_readings := t.vs_gas_readings` >>
  gvs[step_inst_non_invoke,dead_result_rel_def]
QED

Theorem fmp_stretch_ret:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\
  active_inst fn inst s /\ inst.inst_opcode = RET /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo T fn fn' PG G tn s t fl /\
  terminates (step_inst k X inst s) ==>
  active_inst fn' inst t /\
  ?ret ret'.
    step_inst k X inst s = IntRet ret s /\
    (!k'. step_inst k' X' inst t = IntRet ret' t) /\
    ret'.iret_values = ret.iret_values /\
    ret.iret_adopt_fmp = NONE /\ ret'.iret_adopt_fmp = NONE /\
    ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom fl)
      tn.t_mem s.vs_memory t.vs_memory /\
    ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
    s.vs_returndata = t.vs_returndata
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac fmp_stretch_block_exit_facts >> simp[MEM] >> strip_tac >>
  `ptr_use_static_ok P (fn_pv P fn) inst` by
    (irule fmp_static_use_retained >> simp[] >> metis_tac[active_inst_mem_fn_insts]) >>
  drule_all fmp_focus_ret_result_at >>
  disch_then (qspec_then `X'` ACCEPT_TAC)
QED

Theorem fmp_stretch_revert_abort:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\
  active_inst fn inst s /\ inst.inst_opcode = REVERT /\ ~in_revert_forward fn s /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo T fn fn' PG G tn s t fl /\
  elo < dimword (:256) /\
  (stk = [] ==> !z. fl = SOME z ==>
    ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl) /\
  step_inst k X inst s = Abort Revert_abort se ==>
  active_inst fn' inst t /\
  ?te. (!k'. step_inst k' X' inst t = Abort Revert_abort te) /\
       te.vs_returndata = se.vs_returndata /\
       LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac fmp_stretch_block_exit_facts >> simp[MEM] >> strip_tac >>
  qpat_assum `?stk1. stack_gas_variant _ stk1 /\ _`
    (qx_choose_then `stk1` strip_assume_tac) >>
  `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      (fmp_src_root vs' fmp gf) X stk1 PG G tn fn inst (s with vs_gas_readings := zs0) /\
     ~decode_stop G tn fn (s with vs_gas_readings := zs0)` by
    (irule frame_reachable_while_not_decode_stop >>
     gvs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
  `?stk1. stack_gas_variant stk stk1 /\
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      (fmp_src_root vs' fmp gf) X stk1 PG G tn fn inst (s with vs_gas_readings := zs0)` by metis_tac[] >>
  `access_ok (fmp_memory_ceiling eom fl) G fn inst s` by
    (irule (INST_TYPE [alpha |-> numSyntax.num] fmp_stretch_access_ceiling) >>
     qexistsl_tac [`D`,`PG`,`X`,`X'`,`fmp`,`gf`,`gs`,`lo`,`sm`,`stk`,`tn`,`vs'`,`zs0`] >>
     simp[] >> metis_tac[]) >>
  `ptr_use_static_ok P (fn_pv P fn) inst` by
    (irule fmp_static_use_retained >> simp[] >> metis_tac[active_inst_mem_fn_insts]) >>
  `MEM inst.inst_opcode [RETURN; REVERT]` by simp[] >>
  drule_all fmp_focus_memory_exit_point >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `X`, `C'` |-> `X'`, `fuel` |-> `k`,
    `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp : bytes32)`,
    `eb` |-> `fmp_frame_base (w2n (fmp : bytes32)) stk`, `restored` |-> `T`,
    `floor` |-> `fl`] fmp_focus_revert_abort) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `te` strip_assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `te` >> simp[] >>
  qpat_x_assum `step_inst k X' inst t = _` mp_tac >> simp[step_inst_non_invoke]
QED
