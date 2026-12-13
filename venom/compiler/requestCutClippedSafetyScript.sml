Theory requestCutClippedSafety
Ancestors
  loweringBudgetFrameOracleTransport
  requestCutOracleFrames requestCutOracleReplay e2eRequestCutDefs jointRequestCut
  concretizePtrCoverageStaticMemReachability frameRawProjection
  contextRawReachable contextCodegenRel unitMemInv unitTransformDefs
  o1SafeUpto o1PassContract unitShapeDefs ptrDiscipline memSafeRun lowerDloadDefs
  opcodeClass instIdxIndep venomExecSemantics
  venomState venomInst list rich_list arithmetic
Libs
  BasicProvers stepInstBaseLib

val _ = export_rewrites
  ["loweringBudgetFrameOracleTransport.read_ranges_outcomes_update"]

Theorem frame_reachable_clipped_oracle[local]:
  (!rq rqs. record_request rq rqs = rqs ++ [rq]) /\
  vs.vs_outcomes = short ++ tail /\
  LENGTH short + LENGTH vs.vs_requests <= k /\
  frame_reachable (vs with vs_outcomes := short) C stk PG G tn fn i s ==>
  request_cut k s /\
  frame_reachable vs C
    (MAP (\f. f with cf_state := (f.cf_state with
      vs_outcomes := f.cf_state.vs_outcomes ++ tail)) stk)
    PG G tn fn i (s with vs_outcomes := s.vs_outcomes ++ tail)
Proof
  strip_tac >> drule frame_reachable_oracle_length >> simp[request_cut_def] >>
  disch_tac >>
  drule frame_reachable_outcome_suffix >>
  disch_then (qspec_then `tail` mp_tac) >> simp[] >>
  `vs with vs_outcomes := short ++ tail = vs` by
    simp[venom_state_component_equality] >>
  simp[]
QED

Theorem raw_reachable_clipped_oracle[local]:
  (!rq rqs. record_request rq rqs = rqs ++ [rq]) /\
  vs.vs_outcomes = short ++ tail /\
  LENGTH short + LENGTH vs.vs_requests <= k /\
  EVERY wf_function C.ctx_functions /\
  raw_reachable (vs with vs_outcomes := short) C fn i s ==>
  request_cut k s /\
  raw_reachable vs C fn i (s with vs_outcomes := s.vs_outcomes ++ tail)
Proof
  strip_tac >> drule ptr_raw_reachable_frame >> strip_tac >>
  drule_all frame_reachable_clipped_oracle >>
  metis_tac[frame_reachable_raw]
QED

Triviality decode_step_outcome_update:
  pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT] ==>
  step_inst_base i (s with vs_outcomes := os) =
  exec_result_map (\t. t with vs_outcomes := os) (step_inst_base i s)
Proof
  simp[decodeAbortDefsTheory.pure_decode_opcode_def,
       decodeAbortDefsTheory.operand_only_opcode_def] >>
  strip_tac >>
  simp[step_inst_base_opcode_eqs, exec_pure1_def, exec_pure2_def, exec_pure3_def,
       exec_read1_def, update_var_def, LET_THM] >>
  TRY PURE_TOP_CASE_TAC >> simp[exec_result_map_def, update_var_def, revert_state_def, venom_state_fupdcanon] >>
  TRY PURE_TOP_CASE_TAC >> simp[exec_result_map_def, update_var_def, revert_state_def, venom_state_fupdcanon] >>
  TRY PURE_TOP_CASE_TAC >> simp[exec_result_map_def, update_var_def, revert_state_def, venom_state_fupdcanon] >>
  TRY PURE_TOP_CASE_TAC >> simp[exec_result_map_def, update_var_def, revert_state_def, venom_state_fupdcanon] >>
  TRY PURE_TOP_CASE_TAC >> simp[exec_result_map_def, update_var_def, revert_state_def, venom_state_fupdcanon] >>
  TRY PURE_TOP_CASE_TAC >> simp[exec_result_map_def, update_var_def, revert_state_def, venom_state_fupdcanon] >>
  rpt (PURE_TOP_CASE_TAC >> simp[exec_result_map_def, update_var_def, revert_state_def, venom_state_fupdcanon]) >>
  simp[mload_def, read_memory_def, set_returndata_def, venom_state_fupdcanon]
QED

Triviality pure_decode_run_outcome_update:
  !xs s os. pure_decode_run xs (s with vs_outcomes := os) <=> pure_decode_run xs s
Proof
  Induct >> simp[decodeAbortDefsTheory.pure_decode_run_def] >>
  rpt gen_tac >> simp[decodeAbortDefsTheory.decode_fault_at_def] >>
  Cases_on `h.inst_opcode = NOP`
  >- (gvs[step_inst_base_opcode_eqs, venom_state_fupdcanon] >>
      qpat_x_assum `!u os. _`
        (qspecl_then [`s with vs_inst_idx := SUC s.vs_inst_idx`, `os`] mp_tac) >>
      simp[venom_state_fupdcanon]) >>
  Cases_on `pure_decode_opcode h.inst_opcode \/ h.inst_opcode = ASSERT` >>
  gvs[] >>
  mp_tac (Q.INST [`i` |-> `h`] decode_step_outcome_update) >>
  (impl_tac >- metis_tac[MEM]) >> disch_then assume_tac >>
  Cases_on `step_inst_base h s` >> gvs[exec_result_map_def, venom_state_fupdcanon] >>
  rename1 `step_inst_base h s = OK next` >>
  qpat_x_assum `!u os. _`
    (qspecl_then [`next with vs_inst_idx := SUC s.vs_inst_idx`, `os`] mp_tac) >>
  simp[venom_state_fupdcanon]
QED

Triviality decode_abort_prefix_at_outcome_update:
  decode_abort_prefix_at bb (s with vs_outcomes := os) <=> decode_abort_prefix_at bb s
Proof
  simp[decodeAbortDefsTheory.decode_abort_prefix_at_def] >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` >>
  fs[pure_decode_run_outcome_update] >>
  qabbrev_tac `i = EL s.vs_inst_idx bb.bb_instructions` >>
  mp_tac decode_step_outcome_update >>
  (impl_tac >- fs[]) >> disch_then assume_tac >>
  Cases_on `step_inst_base i s` >> gvs[exec_result_map_def] >>
  rename1 `step_inst_base i s = OK next` >>
  `!out value. update_var out value (next with vs_outcomes := os) =
      update_var out value next with vs_outcomes := os` by
    simp[update_var_def, venom_state_fupdcanon] >>
  simp[venom_state_fupdcanon,
       SRULE [venom_state_fupdcanon] (Q.INST [`s` |-> `st with vs_inst_idx := idx`]
         (SPEC_ALL pure_decode_run_outcome_update))]
QED

Theorem request_cut_safety_outcome_update[local]:
  request_cut k (s with vs_outcomes := os) = request_cut k s /\
  raw_mem_ok C fn i (s with vs_outcomes := os) = raw_mem_ok C fn i s /\
  dload_offset_ok C fn i (s with vs_outcomes := os) = dload_offset_ok C fn i s /\
  inst_dload_in_section i (s with vs_outcomes := os) = inst_dload_in_section i s /\
  access_ok lo G fn i (s with vs_outcomes := os) = access_ok lo G fn i s /\
  taint_ok fn tn i (s with vs_outcomes := os) = taint_ok fn tn i s /\
  allocas_from lo (s with vs_outcomes := os) = allocas_from lo s /\
  allocas_below_fmp (s with vs_outcomes := os) = allocas_below_fmp s /\
  ret_taint tn i (s with vs_outcomes := os) = ret_taint tn i s
Proof
  simp[request_cut_def, raw_mem_ok_def, inst_mem_ok_in_fn_def,
       inst_mem_below_frontiers_def, dalloca_no_wrap_def,
       dload_offset_ok_def, inst_dload_in_section_def, access_ok_def,
       taint_ok_def, in_revert_forward_def, active_inst_def,
       allocas_from_def, allocas_below_fmp_def, ret_taint_def,
       decodeAbortDefsTheory.decode_read_at_def, decode_abort_prefix_at_outcome_update] >>
  rpt (PURE_TOP_CASE_TAC >> simp[])
QED

Theorem noninvoke_halt_oracle[local]:
  i.inst_opcode <> INVOKE /\ step_inst fuel C i s = Halt t ==>
  t.vs_outcomes = s.vs_outcomes
Proof
  strip_tac >> drule step_inst_halt_opcodes >> strip_tac >>
  fs[step_inst_non_invoke] >>
  qpat_x_assum `step_inst_base i s = Halt t` mp_tac >>
  with_opcode_clause (fn clauses =>
    simp (clauses @ [halt_state_def, set_returndata_def, AllCaseEqs()])) >>
  rpt strip_tac >> gvs[halt_state_def, set_returndata_def]
QED

Triviality decode_stop_outcome_update:
  decode_stop G tn fn (s with vs_outcomes := os) <=> decode_stop G tn fn s
Proof
  simp[decode_stop_def, decode_prefix_reloc_ok_def, lookup_var_def,
       decodeAbortDefsTheory.in_decode_abort_prefix_def, decode_abort_prefix_at_outcome_update]
QED

Triviality guarded_frame_reachable_outcome_suffix:
  !Q vs C stk PG G tn fn inst s.
  frame_reachable_while Q
    vs C stk PG G tn fn inst s ==>
  (!rq rqs. record_request rq rqs = rqs ++ [rq]) /\
  (!G tn fn i s. Q G tn fn i (s with vs_outcomes := s.vs_outcomes ++ tail) <=>
                 Q G tn fn i s) ==>
  frame_reachable_while Q
    (vs with vs_outcomes := vs.vs_outcomes ++ tail) C
    (MAP (\f. f with cf_state := (f.cf_state with
       vs_outcomes := f.cf_state.vs_outcomes ++ tail)) stk)
    PG G tn fn inst (s with vs_outcomes := s.vs_outcomes ++ tail)
Proof
  ho_match_mp_tac frame_reachable_while_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> fs[]
  >- (irule frame_reachable_while_entry >> simp[] >>
      drule enters_block_outcome_suffix >>
      disch_then (qspec_then `tail` assume_tac) >> fs[] >> metis_tac[])
  >- (rename1 `step_inst fuel C i s = OK t` >>
      `s.vs_outcomes = [] ==> t.vs_outcomes = []` by
        (drule_all noninvoke_recorded_oracle_effect >> strip_tac >> simp[]) >>
      mp_tac (Q.INST [`inst` |-> `i`, `r` |-> `OK t`]
        step_inst_noninvoke_success_outcome_suffix) >> simp[exec_result_map_def] >>
      disch_tac >>
      drule step_taint_outcome_suffix >>
      disch_then (qspecl_then [`tn`, `tail`, `i`] assume_tac) >>
      mp_tac (Q.SPECL [`Q`,
        `vs with vs_outcomes := vs.vs_outcomes ++ tail`, `C`,
        `MAP (\f. f with cf_state := (f.cf_state with
          vs_outcomes := f.cf_state.vs_outcomes ++ tail)) stk`,
        `PG`, `G`, `tn`, `fn`, `i`, `inst'`,
        `s with vs_outcomes := s.vs_outcomes ++ tail`,
        `t with vs_outcomes := t.vs_outcomes ++ tail`, `fuel`]
        frame_reachable_while_next) >>
      fs[active_inst_def] >> metis_tac[])
  >- (rename1 `step_inst fuel C i s = OK t` >>
      `i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
      mp_tac (Q.INST [`inst` |-> `i`, `r` |-> `OK t`]
        step_inst_noninvoke_success_outcome_suffix) >> simp[exec_result_map_def] >>
      disch_tac >>
      drule enters_block_outcome_suffix >> disch_then (qspec_then `tail` assume_tac) >>
      rename1 `enters_block fn t u` >>
      mp_tac (Q.SPECL [`Q`,
        `vs with vs_outcomes := vs.vs_outcomes ++ tail`, `C`,
        `MAP (\f. f with cf_state := (f.cf_state with
          vs_outcomes := f.cf_state.vs_outcomes ++ tail)) stk`,
        `PG`, `G`, `tn`, `fn`, `i`, `inst'`,
        `s with vs_outcomes := s.vs_outcomes ++ tail`,
        `t with vs_outcomes := t.vs_outcomes ++ tail`,
        `u with vs_outcomes := u.vs_outcomes ++ tail`, `fuel`] frame_reachable_while_block) >>
      fs[active_inst_def] >> metis_tac[])
  >- (rename1 `setup_callee callee args s = SOME cs` >>
      `setup_callee callee args (s with vs_outcomes := s.vs_outcomes ++ tail) =
         SOME (cs with vs_outcomes := cs.vs_outcomes ++ tail)` by
        (drule calleeTransportTheory.setup_callee_oracle >>
         simp[setup_callee_outcome_update]) >>
      imp_res_tac enters_block_outcome_suffix >>
      irule frame_reachable_while_call >> simp[] >> metis_tac[]) >>
  rename1 `step_inst fuel C i s = IntRet ret t` >>
  `i.inst_opcode <> INVOKE` by metis_tac[ptrSafeRunTheory.step_inst_intret_not_invoke] >>
  `step_inst fuel C i (s with vs_outcomes := s.vs_outcomes ++ tail) =
    IntRet ret (t with vs_outcomes := t.vs_outcomes ++ tail)` by
    (mp_tac (Q.INST [`inst` |-> `i`, `r` |-> `IntRet ret t`]
       step_inst_noninvoke_success_outcome_suffix) >> simp[exec_result_map_def]) >>
  drule calleeTransportTheory.bind_outputs_oracle >> strip_tac >>
  `s'.vs_outcomes = t.vs_outcomes` by
    (fs[adopt_return_fmp_def, merge_callee_state_def, AllCaseEqs()] >> metis_tac[]) >>
  mp_tac (Q.SPECL [`Q`,
    `vs with vs_outcomes := vs.vs_outcomes ++ tail`, `C`,
    `f with cf_state := (f.cf_state with vs_outcomes := f.cf_state.vs_outcomes ++ tail)`,
    `MAP (\f. f with cf_state := (f.cf_state with
      vs_outcomes := f.cf_state.vs_outcomes ++ tail)) stk`,
    `PG`, `G`, `tn`, `fn`, `i`, `s with vs_outcomes := s.vs_outcomes ++ tail`,
    `ret`, `t with vs_outcomes := t.vs_outcomes ++ tail`,
    `s' with vs_outcomes := s'.vs_outcomes ++ tail`, `inst'`, `fuel`] frame_reachable_while_ret) >>
  simp[merge_callee_outcomes_update, bind_outputs_outcome_update,
       adopt_return_outcomes_update] >>
  fs[active_inst_def] >> metis_tac[]
QED

Triviality guarded_frame_reachable_clipped_oracle:
  (!rq rqs. record_request rq rqs = rqs ++ [rq]) /\
  vs.vs_outcomes = short ++ tail /\
  LENGTH short + LENGTH vs.vs_requests <= k /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    (vs with vs_outcomes := short) C stk PG G tn fn i s ==>
  request_cut k s /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s) vs C
    (MAP (\f. f with cf_state := (f.cf_state with
      vs_outcomes := f.cf_state.vs_outcomes ++ tail)) stk)
    PG G tn fn i (s with vs_outcomes := s.vs_outcomes ++ tail)
Proof
  strip_tac >>
  `!Q v C stk PG G tn fn i s. frame_reachable_while Q v C stk PG G tn fn i s ==>
     frame_reachable v C stk PG G tn fn i s` by
    (ho_match_mp_tac frame_reachable_while_ind >>
     rpt strip_tac >> metis_tac[frame_reachable_rules]) >>
  `frame_reachable (vs with vs_outcomes := short) C stk PG G tn fn i s` by
    metis_tac[] >>
  drule_all frame_reachable_clipped_oracle >> strip_tac >> simp[] >>
  drule guarded_frame_reachable_outcome_suffix >>
  disch_then (qspec_then `tail` mp_tac) >> simp[decode_stop_outcome_update] >>
  `vs with vs_outcomes := short ++ tail = vs` by
    simp[venom_state_component_equality] >>
  simp[]
QED

Theorem raw_safe_rq_upto_clipped_oracle:
  (!rq rqs. record_request rq rqs = rqs ++ [rq]) /\
  vs.vs_outcomes = short ++ tail /\
  LENGTH short + LENGTH vs.vs_requests <= k /\
  EVERY wf_function C.ctx_functions /\
  C.ctx_entry = SOME entry /\ lookup_function entry C.ctx_functions = SOME f /\
  fn_entry_label f = SOME lbl /\ raw_safe_rq_upto D lo k C vs ==>
  ptr_discipline lo C (vs with vs_outcomes := short) /\
  taint_within D C (vs with vs_outcomes := short) /\
  mem_inv raw_mem_ok C (vs with vs_outcomes := short) /\
  mem_inv dload_offset_ok C (vs with vs_outcomes := short) /\
  mem_inv (\ctx fn i s. inst_dload_in_section i s) C (vs with vs_outcomes := short)
Proof
  strip_tac >> fs[raw_safe_rq_upto_def] >> rpt conj_tac
  >- (fs[ptr_discipline_def, ptr_discipline_rq_upto_def] >>
      qexists_tac `P` >> simp[] >> rpt gen_tac >> strip_tac >>
      drule_all guarded_frame_reachable_clipped_oracle >> strip_tac >>
      `request_cut k (s with vs_outcomes := s.vs_outcomes ++ tail)` by
        simp[request_cut_safety_outcome_update] >>
      qpat_x_assum `!stk PG G tn fn i s.
        frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
          vs C stk PG G tn fn i s /\ request_cut k s ==> _` drule_all >>
      simp[request_cut_safety_outcome_update, ptr_state_ok_def, decode_stop_outcome_update])
  >- (fs[taint_within_def, taint_within_rq_upto_def] >> conj_tac
      >- (rpt strip_tac >>
          drule_all frame_reachable_clipped_oracle >> strip_tac >>
          rename1 `step_inst fuel C i s = OK t` >>
          mp_tac (Q.INST [`inst` |-> `i`, `r` |-> `OK t`]
            step_inst_noninvoke_success_outcome_suffix) >>
          simp[exec_result_map_def] >> strip_tac >>
          qpat_x_assum `!stk PG G tn fn i s fuel t.
            frame_reachable vs C stk PG G tn fn i s /\ request_cut k s /\
            active_inst fn i s /\ i.inst_opcode <> INVOKE /\
            step_inst fuel C i s = OK t /\ _ ==> _` drule >>
          simp[request_cut_safety_outcome_update] >>
          disch_then (qspecl_then [`fuel`, `t with vs_outcomes := t.vs_outcomes ++ tail`] mp_tac) >>
          simp[])
      >> simp[final_taint_def] >> rpt strip_tac >> gvs[] >>
      drule_all frame_reachable_clipped_oracle >> strip_tac >>
      rename1 `step_inst fuel C i s = Halt t` >>
      mp_tac (Q.INST [`inst` |-> `i`, `r` |-> `Halt t`]
        step_inst_noninvoke_success_outcome_suffix) >>
      simp[exec_result_map_def] >> strip_tac >>
      `t.vs_outcomes = s.vs_outcomes` by
        (irule noninvoke_halt_oracle >> metis_tac[]) >>
      qpat_x_assum `!stk PG G tn fn i s fuel t.
        frame_reachable vs C stk PG G tn fn i s /\ request_cut k s /\
        active_inst fn i s /\ i.inst_opcode <> INVOKE /\
        step_inst fuel C i s = Halt t ==> _` drule >>
      simp[request_cut_safety_outcome_update] >>
      disch_then (qspecl_then [`fuel`, `t with vs_outcomes := t.vs_outcomes ++ tail`] mp_tac) >>
      simp[step_taint_outcome_suffix])
  >> simp[mem_inv_raw_reachable] >> rpt strip_tac >>
  drule_all raw_reachable_clipped_oracle >> strip_tac >>
  qpat_x_assum `!fn i s. raw_reachable vs C fn i s /\ request_cut k s ==> _` drule >>
  simp[request_cut_safety_outcome_update]
QED

Theorem request_cut_clipped_pre_walk:
  (!rq rqs. record_request rq rqs = rqs ++ [rq]) /\
  vs.vs_outcomes = short ++ tail /\
  LENGTH short + LENGTH vs.vs_requests <= k /\
  EVERY wf_function C.ctx_functions /\
  C.ctx_entry = SOME entry /\ lookup_function entry C.ctx_functions = SOME f /\
  fn_entry_label f = SOME lbl /\ raw_safe_rq_upto D lo k C vs /\
  o1_safe_upto Ds reserve n C vs /\ fixed_region_reserved lo C /\
  EVERY (\fn. fn_defs_reach_uses fn /\
              EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)) C.ctx_functions ==>
  o1_pre_walk_inv D C (vs with vs_outcomes := short) /\
  mem_inv (\ctx fn i s. inst_dload_in_section i s /\
    s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
    C (vs with vs_outcomes := short)
Proof
  strip_tac >> drule_all raw_safe_rq_upto_clipped_oracle >> strip_tac >>
  fs[o1_safe_upto_def, o1_ptr_safe_upto_def] >>
  `mem_inv dload_headroom_ok C (vs with vs_outcomes := short)` by
    (fs[mem_inv_raw_reachable] >> rpt strip_tac >>
     drule_all raw_reachable_clipped_oracle >> strip_tac >>
     qpat_x_assum `!fn i s. raw_reachable vs C fn i s ==> dload_headroom_ok C fn i s`
       drule >> simp[dload_headroom_ok_def]) >>
  conj_tac
  >- (simp[o1_pre_walk_inv_def, o1_src_inv_def] >> metis_tac[]) >>
  fs[mem_inv_raw_reachable] >>
  rpt strip_tac >> drule raw_reachable_code_data >> simp[] >> metis_tac[]
QED

Theorem request_cut_source_pre_walk:
  (!rq rqs. record_request rq rqs = rqs ++ [rq]) /\
  o1_source_unit_ok unit /\ unit_defs_reach_uses unit /\
  o1_ctx_shape unit.cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\
  lookup_function entry unit.cu_context.ctx_functions = SOME f /\
  fn_entry_label f = SOME lbl /\
  raw_safe_rq_upto D 0 k unit.cu_context vs /\
  o1_safe_upto Ds reserve n unit.cu_context vs /\
  raw_reachable vs unit.cu_context fn i s /\ LENGTH s.vs_requests = k /\
  clipped = (vs with vs_outcomes := TAKE (k - LENGTH vs.vs_requests) vs.vs_outcomes) ==>
  o1_pre_walk_inv D unit.cu_context clipped /\
  mem_inv (\ctx fn i s. inst_dload_in_section i s /\
      s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
    unit.cu_context clipped
Proof
  strip_tac >> drule_all raw_reachable_recorded_oracle_drop >> strip_tac >>
  `EVERY wf_function unit.cu_context.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `EVERY (\fn. fn_defs_reach_uses fn /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)) unit.cu_context.ctx_functions` by
    (fs[o1_source_unit_ok_def, unit_defs_reach_uses_def, EVERY_MEM] >>
     rpt strip_tac >>
     qpat_x_assum `!f. _ ==> !i. MEM i (fn_insts f) ==> _` drule >>
     disch_then drule >> simp[raw_opcode_ok_def]) >>
  mp_tac (Q.INST [`C` |-> `unit.cu_context`, `lo` |-> `0`,
    `short` |-> `TAKE (k - LENGTH vs.vs_requests) vs.vs_outcomes`,
    `tail` |-> `DROP (k - LENGTH vs.vs_requests) vs.vs_outcomes`]
    request_cut_clipped_pre_walk) >>
  simp[TAKE_DROP, fixed_region_reserved_def] >>
  `LENGTH (TAKE (k - LENGTH vs.vs_requests) vs.vs_outcomes) +
     LENGTH vs.vs_requests <= k` by
    (simp[LENGTH_TAKE_EQ, arithmeticTheory.MIN_DEF] >> decide_tac) >>
  metis_tac[]
QED
