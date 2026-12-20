Theory frameReachableGasReplay
Ancestors
  ptrDiscipline decodeStopReach[qualified] gasOracleReplay removeUnusedGasProofs dftGasToListReplay
  concretizeLayoutCutSafe gasCount stateEquiv contextCodegenRel
  venomExecSemantics venomState codegenRel list rich_list arithmetic

Theorem step_taint_gas_update[simp,local]:
  step_taint inst (s with vs_gas_readings := gs)
    (t with vs_gas_readings := hs) tn = step_taint inst s t tn
Proof
  simp[step_taint_def, mem_taint_def, new_site_bytes_def, step_writes_def,
       written_taint_def, out_taint_def, store_taint_def, imm_taint_def,
       source_memory_write_ranges_def, fixed_source_write_range_def,
       sized_source_write_range_def]
QED

Theorem step_prov_gas_update[simp,local]:
  step_prov PG G inst (s with vs_gas_readings := gs) = step_prov PG G inst s
Proof
  simp[step_prov_def, out_prov_def, lookup_var_def]
QED

Theorem entry_ghost_gas_update[simp,local]:
  entry_prov fn (s with vs_gas_readings := gs) G = entry_prov fn s G /\
  entry_taint_vars fn (s with vs_gas_readings := gs) tn = entry_taint_vars fn s tn
Proof
  simp[entry_prov_def, entry_taint_vars_def]
QED

Theorem active_inst_gas_index_update[simp,local]:
  active_inst fn i ((s with vs_gas_readings := gs) with vs_inst_idx := n) <=>
  active_inst fn i (s with vs_inst_idx := n)
Proof
  simp[active_inst_def]
QED

Theorem step_gas_replay[local]:
  ~(?err. step_inst k ctx i s = Error err) ==>
  gas_count_suffix (gas_count_step k ctx i s) s (step_inst k ctx i s) /\
  !ys. gas_prefix (gas_count_step k ctx i s) ys =
         gas_prefix (gas_count_step k ctx i s) s.vs_gas_readings ==>
    lift_result
      (\t t'. t' = t with vs_gas_readings := DROP (gas_count_step k ctx i s) ys)
      (\t t'. t' = t with vs_gas_readings := DROP (gas_count_step k ctx i s) ys)
      (\t t'. t' = t with vs_gas_readings := DROP (gas_count_step k ctx i s) ys)
      (step_inst k ctx i s) (step_inst k ctx i (s with vs_gas_readings := ys))
Proof
  strip_tac >> simp[CONJUNCT1 gas_count_suffix] >> rpt strip_tac >>
  mp_tac (Q.SPECL [`k`, `ctx`, `i`, `s`, `k`, `ys`]
    remove_unused_step_successful_prefix_threshold) >> simp[] >> metis_tac[]
QED

Theorem step_ok_gas_replay[local]:
  step_inst k ctx i s = OK t ==>
  t.vs_gas_readings = DROP (gas_count_step k ctx i s) s.vs_gas_readings /\
  !ys. gas_prefix (gas_count_step k ctx i s) ys =
         gas_prefix (gas_count_step k ctx i s) s.vs_gas_readings ==>
    step_inst k ctx i (s with vs_gas_readings := ys) =
      OK (t with vs_gas_readings := DROP (gas_count_step k ctx i s) ys)
Proof
  strip_tac >>
  `~(?err. step_inst k ctx i s = Error err)` by simp[] >>
  drule step_gas_replay >> simp[gas_count_suffix_def] >>
  strip_tac >> rpt strip_tac >>
  first_x_assum (qspec_then `ys` mp_tac) >>
  Cases_on `step_inst k ctx i (s with vs_gas_readings := ys)` >>
  simp[lift_result_def]
QED

Theorem step_intret_gas_replay[local]:
  step_inst k ctx i s = IntRet ret t ==>
  t.vs_gas_readings = DROP (gas_count_step k ctx i s) s.vs_gas_readings /\
  !ys. gas_prefix (gas_count_step k ctx i s) ys =
         gas_prefix (gas_count_step k ctx i s) s.vs_gas_readings ==>
    step_inst k ctx i (s with vs_gas_readings := ys) =
      IntRet ret (t with vs_gas_readings := DROP (gas_count_step k ctx i s) ys)
Proof
  strip_tac >>
  `~(?err. step_inst k ctx i s = Error err)` by simp[] >>
  drule step_gas_replay >> simp[gas_count_suffix_def] >>
  strip_tac >> rpt strip_tac >>
  first_x_assum (qspec_then `ys` mp_tac) >>
  Cases_on `step_inst k ctx i (s with vs_gas_readings := ys)` >>
  simp[lift_result_def]
QED

Theorem frame_reachable_while_gas_replay:
  !Q vs ctx stk PG G tn fn i s.
    frame_reachable_while F Q vs ctx stk PG G tn fn i s ==>
    (!G tn fn i s ys. Q G tn fn i (s with vs_gas_readings := ys) <=>
                       Q G tn fn i s) ==>
    ?n. s.vs_gas_readings = DROP n vs.vs_gas_readings /\
      !ys. gas_prefix n ys = gas_prefix n vs.vs_gas_readings ==>
        ?stk'. LIST_REL
          (\f f'. f' = f with cf_state :=
            (f.cf_state with vs_gas_readings := f'.cf_state.vs_gas_readings))
          stk stk' /\
        frame_reachable_while F Q
          (vs with vs_gas_readings := ys)
          ctx stk' PG G tn fn i (s with vs_gas_readings := DROP n ys)
Proof
  ho_match_mp_tac frame_reachable_while_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac
  >- (qexists_tac `0` >>
      drule enters_block_readings >> simp[] >> strip_tac >>
      qx_gen_tac `ys` >> irule frame_reachable_while_entry >> simp[] >>
      drule enters_block_gas_update >>
      disch_then (qspec_then `ys` assume_tac) >>
      fs[] >> metis_tac[])
  >- (rename1 `step_inst fuel ctx inst s = OK t` >>
      rename1 `active_inst fn next (t with vs_inst_idx := SUC s.vs_inst_idx)` >>
      first_x_assum (drule_then strip_assume_tac) >>
      drule step_ok_gas_replay >> strip_tac >>
      rename1 `s.vs_gas_readings = DROP n vs.vs_gas_readings` >>
      qabbrev_tac `m = gas_count_step fuel ctx inst s` >>
      qexists_tac `n + m` >> conj_tac >- simp[DROP_DROP_T, ADD_COMM] >>
      qx_gen_tac `ys` >> strip_tac >> drule remove_unused_gas_prefix_split >> strip_tac >>
      qpat_assum `gas_prefix n ys = _` (fn eq =>
        qpat_assum `!ys. gas_prefix n ys = _ ==> _`
          (qx_choose_then `replay_stack` strip_assume_tac o
           C MATCH_MP eq o Q.SPEC `ys`)) >>
      qexists_tac `replay_stack` >> simp[] >>
      mp_tac (Q.SPECL
        [`Q`, `vs with vs_gas_readings := ys`, `ctx`, `replay_stack`, `PG`, `G`,
         `tn`, `fn`, `inst`, `next`, `s with vs_gas_readings := DROP n ys`,
         `t with vs_gas_readings := DROP m (DROP n ys)`, `fuel`]
        (Q.SPEC `F` frame_reachable_while_next)) >>
      fs[DROP_DROP_T, ADD_COMM])
  >- (rename1 `step_inst fuel ctx inst s = OK t` >>
      rename1 `enters_block fn t u` >>
      rename1 `active_inst fn next u` >>
      first_x_assum (drule_then strip_assume_tac) >>
      drule step_ok_gas_replay >> strip_tac >>
      drule enters_block_readings >> strip_tac >>
      rename1 `s.vs_gas_readings = DROP n vs.vs_gas_readings` >>
      qabbrev_tac `m = gas_count_step fuel ctx inst s` >>
      qexists_tac `n + m` >> conj_tac >- simp[DROP_DROP_T, ADD_COMM] >>
      qx_gen_tac `ys` >> strip_tac >> drule remove_unused_gas_prefix_split >> strip_tac >>
      qpat_assum `gas_prefix n ys = _` (fn eq =>
        qpat_assum `!ys. gas_prefix n ys = _ ==> _`
          (qx_choose_then `replay_stack` strip_assume_tac o
           C MATCH_MP eq o Q.SPEC `ys`)) >>
      drule enters_block_gas_update >>
      disch_then (qspec_then `DROP m (DROP n ys)` assume_tac) >>
      qexists_tac `replay_stack` >> simp[] >>
      mp_tac (Q.SPECL
        [`Q`, `vs with vs_gas_readings := ys`, `ctx`, `replay_stack`, `PG`, `G`,
         `tn`, `fn`, `inst`, `next`, `s with vs_gas_readings := DROP n ys`,
         `t with vs_gas_readings := DROP m (DROP n ys)`,
         `u with vs_gas_readings := DROP m (DROP n ys)`, `fuel`]
        (Q.SPEC `F` frame_reachable_while_block)) >>
      fs[DROP_DROP_T, ADD_COMM])
  >- (first_x_assum (drule_then strip_assume_tac) >>
      drule gas_setup_callee_readings >> strip_tac >>
      drule enters_block_readings >> strip_tac >>
      rename1 `s.vs_gas_readings = DROP n vs.vs_gas_readings` >>
      qexists_tac `n` >> simp[] >>
      qx_gen_tac `ys` >> strip_tac >>
      qpat_assum `gas_prefix n ys = _` (fn eq =>
        qpat_assum `!ys. gas_prefix n ys = _ ==> _`
          (qx_choose_then `replay_stack` strip_assume_tac o
           C MATCH_MP eq o Q.SPEC `ys`)) >>
      drule enters_block_gas_update >> disch_then (qspec_then `DROP n ys` assume_tac) >>
      rename1 `active_inst caller call_inst s` >>
      qexists_tac `<|cf_fn := caller; cf_inst := call_inst;
        cf_state := s with vs_gas_readings := DROP n ys;
        cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: replay_stack` >>
      simp[] >> irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >>
      simp[gas_setup_callee] >> metis_tac[])
  >> rename1 `step_inst fuel ctx ri s = IntRet ret t` >>
  first_x_assum (drule_then strip_assume_tac) >>
  drule step_intret_gas_replay >> strip_tac >>
  drule gas_bind_outputs_readings >> strip_tac >>
  rename1 `s.vs_gas_readings = DROP n vs.vs_gas_readings` >>
  qabbrev_tac `m = gas_count_step fuel ctx ri s` >>
  qexists_tac `n + m` >> conj_tac >- simp[DROP_DROP_T, ADD_COMM] >>
  qx_gen_tac `ys` >> strip_tac >> drule remove_unused_gas_prefix_split >> strip_tac >>
  qpat_assum `gas_prefix n ys = _` (fn eq =>
    qpat_assum `!ys. gas_prefix n ys = _ ==> _`
      (qx_choose_then `replay_stack` strip_assume_tac o
       C MATCH_MP eq o Q.SPEC `ys`)) >>
  fs[LIST_REL_CONS1] >>
  rename1 `replay_stack = replay_frame::rest` >>
  qpat_x_assum `replay_stack = replay_frame::rest` SUBST_ALL_TAC >>
  qpat_x_assum `replay_frame = _` (fn eq =>
    map_every (fn field => assume_tac (SIMP_RULE (srw_ss()) []
      (Q.AP_TERM field eq)))
      [`\f. f.cf_inst`, `\f. f.cf_fn`, `\f. f.cf_params`, `\f. f.cf_prov`,
       `\f. f.cf_tvar`, `\f. f.cf_state`]) >>
  qpat_x_assum `replay_frame.cf_state = _` (fn eq =>
    (assume_tac o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `\s. s.vs_inst_idx`) eq >>
    (assume_tac o SIMP_RULE (srw_ss()) [gas_merge_callee] o Q.AP_TERM
      `\s. merge_callee_state s (t with vs_gas_readings := DROP m (DROP n ys))`) eq) >>
  qexists_tac `rest` >> simp[] >>
  rename1 `active_inst f.cf_fn next (u with vs_inst_idx := SUC f.cf_state.vs_inst_idx)` >>
  mp_tac (Q.SPECL
    [`Q`, `vs with vs_gas_readings := ys`, `ctx`, `replay_frame`, `rest`, `PG`, `G`,
     `tn`, `fn`, `ri`, `s with vs_gas_readings := DROP n ys`, `ret`,
     `t with vs_gas_readings := DROP m (DROP n ys)`,
     `u with vs_gas_readings := DROP m (DROP n ys)`, `next`, `fuel`]
    (Q.SPEC `F` frame_reachable_while_ret)) >>
  fs[gas_adopt_return, gas_bind_outputs, DROP_DROP_T, ADD_COMM]
QED
Theorem frame_reachable_gas_replay:
  !vs ctx stk PG G tn fn i s.
    frame_reachable F vs ctx stk PG G tn fn i s ==>
    ?n. s.vs_gas_readings = DROP n vs.vs_gas_readings /\
      !ys. gas_prefix n ys = gas_prefix n vs.vs_gas_readings ==>
        ?stk'. LIST_REL
          (\f f'. f' = f with cf_state :=
            (f.cf_state with vs_gas_readings := f'.cf_state.vs_gas_readings))
          stk stk' /\
        frame_reachable F
          (vs with vs_gas_readings := ys)
          ctx stk' PG G tn fn i (s with vs_gas_readings := DROP n ys)
Proof
  simp[GSYM decodeStopReachTheory.frame_reachable_unguarded] >>
  rpt strip_tac >> drule frame_reachable_while_gas_replay >> simp[]
QED
