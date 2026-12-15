Theory o2MiddleStretch
Ancestors
  o2MiddleStretchDefs o1ScheduleDecompHelpers o1LowerDloadStackFunctions
  o1PassContract ctxLookupAgree ctxLookupAgreeHelpers venomFnScheduleRunner
  fcgDefs fmpPruneSim o1PassLift stateFrame stateEquiv passSimulationDefs
  loadElimPaddedCalls loadElimPaddedNoncall loadElimMemoryRel
  venomExecSemantics venomInst venomState venomWf list

Theorem mid_fn_rel_strengthen_guard:
  mid_fn_rel Guard X X' g g' /\ (!s. Guard' X g s ==> Guard X g s) ==>
  mid_fn_rel Guard' X X' g g'
Proof
  strip_tac >> simp[mid_fn_rel_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `mid_fn_rel Guard X X' g g'` mp_tac >>
  simp[mid_fn_rel_def] >>
  disch_then (qspecl_then [`s`, `t`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality callee_first_scope:
  callee_first names fns /\ MEM fn fns /\
  (fn.fn_name = g \/ list_precedes fn.fn_name g names) ==>
  fn_calls_within (\h. list_precedes h g names) fn
Proof
  simp[fn_calls_within_def, EVERY_MEM, inst_calls_within_def] >>
  rpt strip_tac >> rename1 `decode_invoke inst = SOME (callee,ops)` >>
  `MEM callee (fn_invoke_targets fn)` by
    (simp[fn_invoke_targets_def, fcg_scan_function_def] >>
     metis_tac[ld_invoke_target_member]) >>
  metis_tac[callee_first_def, ld_list_precedes_trans]
QED

Triviality stretch_lookup_other:
  (form p g).fn_name = g /\ h <> g ==>
  lookup_function h (stretch_ctx C form p g).ctx_functions =
  lookup_function h (all_at C form 56).ctx_functions
Proof
  simp[stretch_ctx_def, ctx_with_fn_def] >>
  metis_tac[replace_fn_lookup_other]
QED

Theorem stretch_contexts_agree_off:
  (form p g).fn_name = g /\ (form q g).fn_name = g ==>
  mid_contexts_agree_off (stretch_ctx C form p g) (stretch_ctx C form q g) g
Proof
  simp[mid_contexts_agree_off_def] >> metis_tac[stretch_lookup_other]
QED

Theorem stretch_contexts_agree_on_callees:
  (form p g).fn_name = g /\ (form q g).fn_name = g /\
  callee_first (ctx_fn_names C) (MAP (form 56) (ctx_fn_names C)) ==>
  ctx_agree (\h. list_precedes h g (ctx_fn_names C))
    (stretch_ctx C form p g) (stretch_ctx C form q g)
Proof
  simp[ctx_agree_def] >> rpt strip_tac >>
  `h <> g` by metis_tac[ld_list_precedes_irrefl]
  >- metis_tac[stretch_lookup_other] >>
  `lookup_function h (all_at C form 56).ctx_functions = SOME fn` by
    metis_tac[stretch_lookup_other] >>
  imp_res_tac lookup_function_selected_name >>
  imp_res_tac lookup_function_MEM >>
  fs[all_at_def, ctx_fn_names_def, MAP_MAP_o, combinTheory.o_DEF] >>
  irule callee_first_scope >> simp[] >> metis_tac[]
QED

Theorem stretch_function_callee_scope:
  MEM g (ctx_fn_names C) /\ (form p g).fn_name = g /\
  callee_first (ctx_fn_names C) (MAP (form p) (ctx_fn_names C)) ==>
  fn_calls_within (\h. list_precedes h g (ctx_fn_names C)) (form p g)
Proof
  strip_tac >> irule callee_first_scope >> simp[] >>
  qexists_tac `MAP (form p) (ctx_fn_names C)` >>
  simp[MEM_MAP] >> metis_tac[]
QED

Theorem mid_frame_entry_le_equiv[local]:
  fn_entry_state fn s /\ fn_entry_state fn' t /\
  s.vs_params = t.vs_params /\ s.vs_return_pc_token = t.vs_return_pc_token /\
  mid_frame_eq (s with vs_gas_readings := t.vs_gas_readings) t ==>
  padded_exec_equiv G (s with vs_gas_readings := t.vs_gas_readings) t
Proof
  strip_tac >> fs[mid_frame_eq_def, fn_entry_state_def, padded_exec_equiv_def] >>
  simp[lookup_var_def] >> conj_tac
  >- (irule read_memory_read_byte_ext >> simp[]) >>
  gvs[execution_frame_def, fmp_prune_normalize_def, venom_state_component_equality]
QED

Theorem le_equiv_mid_frame[local]:
  padded_exec_equiv G s t ==> mid_frame_eq s t
Proof
  strip_tac >> simp[mid_frame_eq_def] >> conj_tac
  >- metis_tac[loadElimPaddedSimHelpersTheory.padded_exec_equiv_read_byte] >>
  gvs[padded_exec_equiv_def, execution_frame_def, fmp_prune_normalize_def,
      venom_state_component_equality]
QED

Theorem le_unchanged_run_matches_error[local]:
  le_padded_control {} s t /\
  EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts fn) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  run_blocks fuel C fn s = Error e ==>
  ?e'. run_blocks fuel C fn t = Error e'
Proof
  strip_tac >>
  `le_padded_control {} t s` by
    (fs[le_padded_control_def] >> metis_tac[padded_exec_equiv_sym]) >>
  mp_tac (Q.INST [`s` |-> `t`, `t` |-> `s`] le_padded_run_blocks) >>
  simp[] >> metis_tac[analysisSimProofsBaseTheory.lift_result_error_left]
QED

Theorem mid_frame_same_function_control[local]:
  fn_entry_state fn s /\ fn_entry_state fn t /\
  s.vs_params = t.vs_params /\ s.vs_return_pc_token = t.vs_return_pc_token /\
  mid_frame_eq (s with vs_gas_readings := t.vs_gas_readings) t ==>
  le_padded_control {} (s with vs_gas_readings := t.vs_gas_readings) t
Proof
  strip_tac >> rewrite_tac[le_padded_control_def] >> conj_tac
  >- (irule mid_frame_entry_le_equiv >> simp[] >>
      conj_tac >> qexists_tac `fn` >> simp[]) >>
  fs[fn_entry_state_def]
QED

Theorem mid_same_context_entry_result[local]:
  fn_entry_state fn s /\ fn_entry_state fn t /\
  s.vs_params = t.vs_params /\ s.vs_return_pc_token = t.vs_return_pc_token /\
  mid_frame_eq (s with vs_gas_readings := t.vs_gas_readings) t /\
  EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts fn) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) X.ctx_functions ==>
  lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
    (run_blocks fuel X fn (s with vs_gas_readings := t.vs_gas_readings))
    (run_blocks fuel X fn t)
Proof
  strip_tac >> drule_all mid_frame_same_function_control >> strip_tac >>
  drule_all_then (qspec_then `fuel` strip_assume_tac) le_padded_run_blocks >>
  simp[] >>
  drule_all le_unchanged_run_matches_error >> strip_tac >> simp[lift_result_def]
QED

Theorem mid_same_fuel_result[local]:
  lift_result R (padded_exec_equiv G) (padded_exec_equiv G) r r' /\
  (!s. r <> OK s) ==>
  (terminates r <=> terminates r') /\
  (terminates r ==> mid_res r r')
Proof
  `!s t. padded_exec_equiv G s t ==>
    s.vs_returndata = t.vs_returndata /\ s.vs_requests = t.vs_requests` by
    (rw[padded_exec_equiv_def] >>
     drule o1FrameLockstepTheory.execution_frame_fields >> simp[]) >>
  Cases_on `r` >> Cases_on `r'` >>
  simp[terminates_def, lift_result_def, mid_res_def] >>
  metis_tac[le_equiv_mid_frame]
QED

Theorem mid_callee_continuation_from_agreement[local]:
  ctx_agree R X X' /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn)) X.ctx_functions ==>
  mid_callee_continuation X X' g R
Proof
  simp_tac bool_ss [mid_callee_continuation_def, LET_THM] >>
  strip_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  `fn_calls_within R callee` by metis_tac[ctx_agree_def] >>
  `run_blocks fuel X' callee t = run_blocks fuel X callee t` by
    metis_tac[run_defs_ctx_agree] >>
  pop_assum SUBST1_TAC >>
  irule mid_same_fuel_result >> simp[run_blocks_not_OK] >>
  qexistsl [`{}`, `le_padded_control {}`] >>
  irule mid_same_context_entry_result >> fs[EVERY_MEM] >>
  metis_tac[lookup_function_MEM]
QED

Theorem stretch_callee_continuation:
  (form p g).fn_name = g /\ (form q g).fn_name = g /\
  callee_first (ctx_fn_names C) (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form p g).ctx_functions ==>
  mid_callee_continuation (stretch_ctx C form p g) (stretch_ctx C form q g) g
    (\h. list_precedes h g (ctx_fn_names C))
Proof
  strip_tac >> irule mid_callee_continuation_from_agreement >> simp[] >>
  irule stretch_contexts_agree_on_callees >> simp[]
QED
