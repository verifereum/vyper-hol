Theory o2ScfgDjumpFrame
Ancestors
  o2MiddleStretchDefs o1PassLift o1FrameLockstep ctxLookupAgree
  loadElimPaddedCalls loadElimPaddedNoncall loadElimMemoryRel
  loadElimPaddedSimHelpers codegenRel stateFrame stateEquiv passSimulationDefs
  fmpPruneSim venomExecSemantics venomExecProps venomState finite_map

Triviality mid_frame_entry_control:
  fn_entry_state fn s /\ fn_entry_state fn t /\
  s.vs_params = t.vs_params /\ s.vs_return_pc_token = t.vs_return_pc_token /\
  mid_frame_eq s t ==> le_padded_control {} s t
Proof
  strip_tac >>
  fs[mid_frame_eq_def, fn_entry_state_def, le_padded_control_def,
     padded_exec_equiv_def] >>
  simp[lookup_var_def] >> conj_tac
  >- (irule read_memory_read_byte_ext >> simp[]) >>
  gvs[execution_frame_def, fmp_prune_normalize_def,
      venom_state_component_equality]
QED

Triviality padded_exec_equiv_mid_frame:
  padded_exec_equiv G s t ==> mid_frame_eq s t
Proof
  strip_tac >> simp[mid_frame_eq_def] >> conj_tac
  >- metis_tac[padded_exec_equiv_read_byte] >>
  gvs[padded_exec_equiv_def, execution_frame_def, fmp_prune_normalize_def,
      venom_state_component_equality]
QED

Triviality mid_res_trans:
  mid_res r q /\ mid_res q z ==> mid_res r z
Proof
  `!s t u. mid_frame_eq s t /\ mid_frame_eq t u ==> mid_frame_eq s u` by
    (simp[mid_frame_eq_def, execution_frame_def, fmp_prune_normalize_def,
          venom_state_component_equality] >> metis_tac[]) >>
  Cases_on `r` >> Cases_on `q` >> Cases_on `z` >> simp[mid_res_def] >>
  metis_tac[]
QED

Triviality frame_result_rel_mid_res:
  frame_result_rel r q ==> mid_res r q
Proof
  Cases_on `r` >> Cases_on `q` >> simp[frame_result_rel_def, mid_res_def] >>
  rpt strip_tac >>
  gvs[mid_frame_eq_def, execution_frame_def, fmp_prune_normalize_def,
      venom_state_component_equality]
QED

Triviality padded_result_mid_res:
  lift_result R (padded_exec_equiv G) (padded_exec_equiv G) r q /\
  (!u. r <> OK u) /\ terminates r ==> terminates q /\ mid_res r q
Proof
  `!s t. padded_exec_equiv G s t ==>
    s.vs_returndata = t.vs_returndata /\ s.vs_requests = t.vs_requests` by
    (rw[padded_exec_equiv_def] >>
     drule execution_frame_fields >> simp[]) >>
  Cases_on `r` >> Cases_on `q` >>
  simp[terminates_def, lift_result_def, mid_res_def] >>
  metis_tac[padded_exec_equiv_mid_frame]
QED

Theorem scfg_equal_fuel_forward_finish:
  ctx_agree Calls X X' /\ fn_calls_within Calls fn' /\
  fn_entry_state fn' s /\ fn_entry_state fn' t /\
  s.vs_params = t.vs_params /\ s.vs_return_pc_token = t.vs_return_pc_token /\
  mid_frame_eq s t /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn') /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn)) X.ctx_functions /\
  frame_result_rel r (run_blocks fuel X fn' s) ==>
  terminates (run_blocks fuel X' fn' t) /\ mid_res r (run_blocks fuel X' fn' t)
Proof
  strip_tac >>
  `le_padded_control {} s t` by metis_tac[mid_frame_entry_control] >>
  `terminates (run_blocks fuel X fn' s)` by
    metis_tac[frame_result_rel_terminates] >>
  `run_blocks fuel X' fn' t = run_blocks fuel X fn' t` by
    metis_tac[run_defs_ctx_agree] >>
  simp[] >>
  `mid_res r (run_blocks fuel X fn' s)` by
    metis_tac[frame_result_rel_mid_res] >>
  drule_all_then (qspec_then `fuel` strip_assume_tac) le_padded_run_blocks
  >- fs[terminates_def] >>
  `!u. run_blocks fuel X fn' s <> OK u` by simp[run_blocks_not_OK] >>
  drule_all padded_result_mid_res >> strip_tac >> simp[] >>
  metis_tac[mid_res_trans]
QED

Triviality mid_frame_eq_sym:
  mid_frame_eq s t ==> mid_frame_eq t s
Proof
  simp[mid_frame_eq_def, execution_frame_def, fmp_prune_normalize_def,
       venom_state_component_equality] >> metis_tac[]
QED

Triviality mid_res_sym:
  mid_res r q ==> mid_res q r
Proof
  Cases_on `r` >> Cases_on `q` >> simp[mid_res_def] >>
  metis_tac[mid_frame_eq_sym]
QED

Theorem scfg_equal_fuel_finish:
  fn_bisim_fuel I fn fn' /\ fn_bisim fn fn' /\
  ctx_agree Calls X X' /\ fn_calls_within Calls fn' /\
  fn_entry_state fn s /\ fn_entry_state fn' t /\
  s.vs_params = t.vs_params /\ s.vs_return_pc_token = t.vs_return_pc_token /\
  mid_frame_eq s t /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn') /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) X.ctx_functions ==>
  runs_rel mid_res (\fuel. run_blocks fuel X fn s)
                   (\fuel. run_blocks fuel X' fn' t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label fn' = fn_entry_label fn` by fs[fn_bisim_fuel_def] >>
  `fn_entry_state fn' s /\ fn_entry_state fn t` by fs[fn_entry_state_def] >>
  simp[runs_rel_def] >> conj_tac
  >- (rpt strip_tac >>
      `frame_result_rel (run_blocks fuel X fn s) (run_blocks fuel X fn' s)` by
        fs[fn_bisim_fuel_def] >>
      metis_tac[scfg_equal_fuel_forward_finish]) >>
  rpt strip_tac >> rename1 `terminates (run_blocks n X' fn' t)` >>
  `run_blocks n X' fn' t = run_blocks n X fn' t` by
    metis_tac[run_defs_ctx_agree] >>
  `?fuel. frame_result_rel (run_blocks fuel X fn t) (run_blocks n X fn' t)` by
    (fs[fn_bisim_def] >> metis_tac[]) >>
  `frame_result_rel (run_blocks n X' fn' t) (run_blocks fuel X fn t)` by
    metis_tac[frame_result_rel_sym] >>
  `le_padded_control {} t s` by metis_tac[mid_frame_eq_sym, mid_frame_entry_control] >>
  `terminates (run_blocks fuel X fn t)` by metis_tac[frame_result_rel_terminates] >>
  `mid_res (run_blocks n X' fn' t) (run_blocks fuel X fn t)` by
    metis_tac[frame_result_rel_mid_res] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `C` |-> `X`, `s` |-> `t`, `t` |-> `s`,
                 `fuel` |-> `fuel`] le_padded_run_blocks) >>
  impl_tac >- simp[] >> strip_tac
  >- fs[terminates_def] >>
  `!u. run_blocks fuel X fn t <> OK u` by simp[run_blocks_not_OK] >>
  drule_all padded_result_mid_res >> strip_tac >>
  qexists_tac `fuel` >> simp[] >>
  metis_tac[mid_res_trans, mid_res_sym]
QED
