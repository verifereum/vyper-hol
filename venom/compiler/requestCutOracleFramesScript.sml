Theory requestCutOracleFrames
Ancestors
  requestCutOracleReplay jointRequestCut ptrDiscipline decodeStopReach[qualified] contextCodegenRel codegenRel
  instIdxIndep opcodeClass venomExecSemantics venomState venomInst list
  loweringBudgetFrameOracleTransport
Libs
  BasicProvers

val _ = export_rewrites
  ["loweringBudgetFrameOracleTransport.active_inst_outcomes_update",
   "loweringBudgetFrameOracleTransport.write_ranges_outcomes_update",
   "loweringBudgetFrameOracleTransport.step_prov_outcomes_update"]

Theorem noninvoke_ok_oracle_length[local]:
  (!rq rqs. record_request rq rqs = rqs ++ [rq]) /\
  i.inst_opcode <> INVOKE /\ step_inst fuel C i s = OK t ==>
  LENGTH t.vs_requests + LENGTH t.vs_outcomes =
  LENGTH s.vs_requests + LENGTH s.vs_outcomes
Proof
  strip_tac >> drule_all noninvoke_recorded_oracle_effect >> strip_tac >> simp[] >>
  Cases_on `s.vs_outcomes` >> gvs[]
QED

Theorem frame_reachable_oracle_length:
  !vs C stk PG G tn fn inst s.
    frame_reachable vs C stk PG G tn fn inst s ==>
    (!rq rqs. record_request rq rqs = rqs ++ [rq]) ==>
    LENGTH s.vs_requests + LENGTH s.vs_outcomes =
    LENGTH vs.vs_requests + LENGTH vs.vs_outcomes
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> fs[]
  >- (drule enters_block_oracle >> simp[])
  >- (drule_all noninvoke_ok_oracle_length >> simp[])
  >- (rename1 `step_inst fuel C i s = OK t` >>
      `i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
      drule_all noninvoke_ok_oracle_length >> drule enters_block_oracle >> simp[])
  >- (drule calleeTransportTheory.setup_callee_oracle >>
      drule enters_block_oracle >> simp[]) >>
  drule calleeTransportTheory.bind_outputs_oracle >>
  drule step_inst_intret_requests >> strip_tac >> strip_tac >>
  fs[adopt_return_fmp_def, merge_callee_state_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem setup_callee_outcome_suffix[local]:
  setup_callee f args s = SOME t ==>
  setup_callee f args (s with vs_outcomes := s.vs_outcomes ++ tail) =
    SOME (t with vs_outcomes := t.vs_outcomes ++ tail)
Proof
  strip_tac >> simp[setup_callee_outcome_update] >>
  drule calleeTransportTheory.setup_callee_oracle >> simp[]
QED

Theorem entry_ghost_outcome_update[simp]:
  entry_prov f (s with vs_outcomes := os) G = entry_prov f s G /\
  entry_taint_vars f (s with vs_outcomes := os) tn = entry_taint_vars f s tn
Proof
  simp[entry_prov_def, entry_taint_vars_def]
QED

Theorem step_taint_outcome_suffix:
  (s.vs_outcomes = [] ==> t.vs_outcomes = []) ==>
  step_taint i (s with vs_outcomes := s.vs_outcomes ++ tail)
    (t with vs_outcomes := t.vs_outcomes ++ tail) tn = step_taint i s t tn
Proof
  Cases_on `s.vs_outcomes` >>
  simp[step_taint_def, mem_taint_def, step_writes_def, new_site_bytes_def,
       written_taint_def, out_taint_def, store_taint_def, imm_taint_def, APPEND_11]
QED

Theorem guarded_frame_reachable_outcome_suffix:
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

Theorem frame_reachable_outcome_suffix:
  !vs C stk PG G tn fn inst s.
  frame_reachable vs C stk PG G tn fn inst s ==>
  (!rq rqs. record_request rq rqs = rqs ++ [rq]) ==>
  frame_reachable (vs with vs_outcomes := vs.vs_outcomes ++ tail) C
    (MAP (\f. f with cf_state := (f.cf_state with
       vs_outcomes := f.cf_state.vs_outcomes ++ tail)) stk)
    PG G tn fn inst (s with vs_outcomes := s.vs_outcomes ++ tail)
Proof
  simp[GSYM decodeStopReachTheory.frame_reachable_unguarded] >>
  rpt strip_tac >> drule guarded_frame_reachable_outcome_suffix >>
  simp[]
QED
