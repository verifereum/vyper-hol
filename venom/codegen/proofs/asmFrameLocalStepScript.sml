(*
 * Every instruction but CALL and STATICCALL against the frame's run:
 * the single-context steps (asmEvmStepStarve, asmEvmGasStep) moved into
 * the nested frame (evmStepTransplant), with the frame's trace and
 * run_call carried across the step (frameObsStep).
 *
 * TOP-LEVEL:
 *   asm_frame_local_step
 *)

Theory asmFrameLocalStep
Ancestors
  vfmWfState
  asmFrameRel frameObsStep frameStep evmStepTransplant asmEvmStepStarve asmEvmGasStep
  evmStepSim asmDataSuffixProps codegenRel asmSem asmWf symbolResolve
  callTrace frameOutcome vfmExecution vfmExecutionProp list rich_list
  vfmOperation alist asmEncodeParse vfmState vfmSameFrame vfmRunWithinFrame
  vfmRunCall vfmContext vfmContextLength evmCreationGuard

Theorem frame_rel_singleton:
  asm_evm_rel p a es /\ es.contexts = (c,rb)::rest ==>
  asm_evm_rel p a (es with contexts := [(c,rb)])
Proof
  strip_tac >> gvs[asm_evm_rel_def]
QED

Theorem frame_rel_output_to:
  asm_evm_rel p a es /\ es.contexts = (c,rb)::rest ==>
  !addr. c.msgParams.outputTo <> Code addr
Proof
  strip_tac >> gvs[asm_evm_rel_def]
QED

(* Only REVERT steps to AsmRevert. *)
Theorem asm_consume_outcome_not_revert[local]:
  asm_consume_call_outcome rq ro rs stk st <> AsmRevert x /\
  asm_consume_create_outcome rq stk st <> AsmRevert x
Proof
  Cases_on `st.as_outcomes = []` >>
  simp[asm_consume_call_outcome_def, asm_consume_create_outcome_def] >>
  rpt (pairarg_tac >> gvs[])
QED

Theorem asm_helpers_not_revert[local]:
  asm_binop ff st <> AsmRevert x /\ asm_unop gg st <> AsmRevert x /\
  asm_ternop hh st <> AsmRevert x /\ asm_push_val w st <> AsmRevert x /\
  asm_pop st <> AsmRevert x /\ asm_dup n st <> AsmRevert x /\
  asm_swap n st <> AsmRevert x /\ asm_state_unop kk st <> AsmRevert x /\
  asm_mload st <> AsmRevert x /\ asm_mstore st <> AsmRevert x /\
  asm_mstore8 st <> AsmRevert x /\ asm_sload st <> AsmRevert x /\
  asm_sstore st <> AsmRevert x /\ asm_tload st <> AsmRevert x /\
  asm_tstore st <> AsmRevert x /\ asm_jump o2 st <> AsmRevert x /\
  asm_jumpi o2 st <> AsmRevert x /\ asm_return_op st <> AsmRevert x /\
  asm_log n st <> AsmRevert x /\ asm_sha3 st <> AsmRevert x /\
  asm_copy_to_mem bs st <> AsmRevert x /\
  asm_returndatacopy st <> AsmRevert x /\
  asm_extcodecopy st <> AsmRevert x /\ asm_mcopy st <> AsmRevert x /\
  asm_selfdestruct st <> AsmRevert x /\ asm_exec_call b st <> AsmRevert x /\
  asm_exec_staticcall st <> AsmRevert x /\ asm_gas st <> AsmRevert x /\
  asm_exec_delegatecall st <> AsmRevert x /\
  asm_exec_create st <> AsmRevert x /\ asm_exec_create2 st <> AsmRevert x
Proof
  simp[asm_consume_outcome_not_revert, AllCaseEqs(), asm_binop_def,
       asm_unop_def, asm_ternop_def, asm_push_val_def, asm_pop_def,
       asm_dup_def, asm_swap_def, asm_state_unop_def, asm_mload_def,
       asm_mstore_def, asm_mstore8_def, asm_sload_def, asm_sstore_def,
       asm_tload_def, asm_tstore_def, asm_jump_def, asm_jumpi_def,
       asm_return_op_def, asm_log_def, asm_sha3_def, asm_copy_to_mem_def,
       asm_returndatacopy_def, asm_extcodecopy_def, asm_mcopy_def,
       asm_selfdestruct_def, asm_exec_call_def, asm_exec_staticcall_def,
       asm_gas_def, asm_exec_delegatecall_def, asm_exec_create_def,
       asm_exec_create2_def, LET_THM] >>
  rw[] >> gvs[]
QED

Theorem asm_step_groups_not_revert[local]:
  asm_step_arith name st <> SOME (AsmRevert x) /\
  asm_step_compare name st <> SOME (AsmRevert x) /\
  asm_step_bitwise name st <> SOME (AsmRevert x) /\
  asm_step_memory name st <> SOME (AsmRevert x) /\
  asm_step_extcall name st <> SOME (AsmRevert x) /\
  asm_step_copy name st <> SOME (AsmRevert x) /\
  asm_step_context name st <> SOME (AsmRevert x)
Proof
  rw[asm_step_arith_def, asm_step_compare_def, asm_step_bitwise_def,
     asm_step_memory_def, asm_step_extcall_def, asm_step_copy_def,
     asm_step_context_def, asm_helpers_not_revert]
QED

Theorem asm_step_control_revert[local]:
  asm_step_control o2pc name st = SOME (AsmRevert x) ==> name = "REVERT"
Proof
  rw[asm_step_control_def, asm_helpers_not_revert]
QED

Theorem asm_step_revert_inst:
  asm_step lo o2pc i a = AsmRevert a1 ==> i = AsmOp "REVERT"
Proof
  Cases_on `i` >> simp[asm_step_def, AllCaseEqs()] >>
  simp[asm_step_op_def, AllCaseEqs(), asm_step_groups_not_revert,
       asm_helpers_not_revert] >>
  metis_tac[asm_step_control_revert]
QED

Theorem frame_local_instruction[local]:
  asm_frame_prog_ok prog /\ i < LENGTH prog /\
  ~is_data_inst (EL i prog) /\
  EL i prog <> AsmOp "CALL" /\ EL i prog <> AsmOp "STATICCALL" /\
  EL i prog <> AsmOp "DELEGATECALL" /\ EL i prog <> AsmOp "CREATE" /\
  EL i prog <> AsmOp "CREATE2" /\ EL i prog <> AsmOp "SELFDESTRUCT" ==>
  asm_encoding_wf prog /\
  (!j. j <= i ==> ~is_data_inst (EL j prog)) /\
  (!name. EL i prog = AsmOp name ==> ~is_evm_call_name name)
Proof
  simp[asm_frame_prog_ok_def, is_evm_call_name_def] >> metis_tac[]
QED

Theorem frame_next_opcode:
  asm_frame_prog_ok prog /\
  asm_evm_rel (prog ++ [AsmDataItem data]) a es /\
  es.contexts = (c,rb)::rest /\ a.as_pc < LENGTH prog /\
  ~is_data_inst (EL a.as_pc prog) ==>
  ?op. next_opcode c = SOME op /\
    FLOOKUP c.msgParams.parsed c.pc = SOME op /\ wf_opname op /\
    opcode op = encode_inst (SND (compute_label_offsets
      (prog ++ [AsmDataItem data]))) (EL a.as_pc prog)
Proof
  strip_tac >>
  `asm_evm_rel (prog ++ [AsmDataItem data]) a
    (es with contexts := [(c,rb)])` by metis_tac[frame_rel_singleton] >>
  `asm_encoding_wf prog /\
   (!j. j <= a.as_pc ==> ~is_data_inst (EL j prog))` by
    metis_tac[asm_frame_prog_ok_def] >>
  `asm_encoding_wf (prog ++ [AsmDataItem data])` by
    metis_tac[data_suffix_encoding_wf] >>
  `a.as_pc < LENGTH (prog ++ [AsmDataItem data])` by simp[] >>
  `!j. j <= a.as_pc ==>
       ~is_data_inst (EL j (prog ++ [AsmDataItem data]))` by
    (gen_tac >> disch_tac >> `j < LENGTH prog` by decide_tac >>
     simp[EL_APPEND1]) >>
  `LENGTH (es with contexts := [(c,rb)]).contexts = 1` by simp[] >>
  `~is_data_inst (EL a.as_pc (prog ++ [AsmDataItem data]))` by
    simp[EL_APPEND1] >>
  drule_all asm_evm_step_setup >>
  simp[EL_APPEND1] >> strip_tac >> gvs[] >>
  simp[next_opcode_def] >> metis_tac[]
QED

Theorem frame_encode_returndatacopy:
  ~is_data_inst inst /\
  opcode ReturnDataCopy = encode_inst offsets inst ==>
  inst = AsmOp "RETURNDATACOPY"
Proof
  Cases_on `inst`
  >- (simp[encode_inst_def] >> strip_tac >>
      gvs[opcode_def, AllCaseEqs(), evm_opcode_byte_def] >>
      drule ALOOKUP_MEM >>
      qpat_x_assum `ALOOKUP _ _ = _` kall_tac >>
      simp_tac std_ss [evm_opcode_table_def, MEM, pairTheory.PAIR_EQ,
        wordsTheory.n2w_11, wordsTheory.dimword_8]) >>
  strip_tac >>
  gvs[is_data_inst_def, encode_inst_def, opcode_def,
      AllCaseEqs(), wordsTheory.dimword_8] >>
  rename1 `encode_inst offsets (AsmPush bytes)` >>
  Cases_on `bytes` >> gvs[encode_inst_def, wordsTheory.dimword_8]
QED

Theorem frame_encode_system[local]:
  ~is_data_inst inst /\
  MEM op [Call; CallCode; DelegateCall; StaticCall; Create; Create2; Gas] /\
  opcode op = encode_inst offsets inst ==>
  (inst = AsmOp "CALL" /\ op = Call) \/
  (inst = AsmOp "STATICCALL" /\ op = StaticCall) \/
  (inst = AsmOp "DELEGATECALL" /\ op = DelegateCall) \/
  (inst = AsmOp "CREATE" /\ op = Create) \/
  (inst = AsmOp "CREATE2" /\ op = Create2) \/
  (inst = AsmOp "GAS" /\ op = Gas)
Proof
  Cases_on `inst`
  >- (simp[encode_inst_def] >> strip_tac >>
      gvs[opcode_def, AllCaseEqs(), evm_opcode_byte_def] >>
      drule ALOOKUP_MEM >>
      qpat_x_assum `ALOOKUP _ _ = _` kall_tac >>
      simp_tac std_ss [evm_opcode_table_def, MEM, pairTheory.PAIR_EQ,
        wordsTheory.n2w_11, wordsTheory.dimword_8]) >>
  strip_tac >>
  gvs[is_data_inst_def, encode_inst_def, opcode_def,
      AllCaseEqs(), wordsTheory.dimword_8] >>
  Cases_on `l` >> gvs[encode_inst_def, wordsTheory.dimword_8]
QED

Theorem frame_local_opcode[local]:
  asm_frame_prog_ok prog /\
  asm_evm_rel (prog ++ [AsmDataItem data]) a es /\
  es.contexts = (c,rb)::rest /\ a.as_pc < LENGTH prog /\
  ~is_data_inst (EL a.as_pc prog) /\
  EL a.as_pc prog <> AsmOp "CALL" /\
  EL a.as_pc prog <> AsmOp "STATICCALL" /\
  EL a.as_pc prog <> AsmOp "DELEGATECALL" /\
  EL a.as_pc prog <> AsmOp "CREATE" /\
  EL a.as_pc prog <> AsmOp "CREATE2" /\
  EL a.as_pc prog <> AsmOp "SELFDESTRUCT" ==>
  (!op. next_opcode c = SOME op ==>
     ~MEM op [Call; CallCode; DelegateCall; StaticCall; Create; Create2]) /\
  ~observable_call c /\
  (next_opcode c = SOME Gas <=> EL a.as_pc prog = AsmOp "GAS")
Proof
  strip_tac >> drule_all frame_next_opcode >> strip_tac >>
  `~MEM op [Call; CallCode; DelegateCall; StaticCall; Create; Create2]` by
    (strip_tac >>
     `MEM op [Call; CallCode; DelegateCall; StaticCall; Create; Create2; Gas]`
       by gvs[] >>
     drule_all frame_encode_system >>
     gvs[asm_frame_prog_ok_def] >> metis_tac[]) >>
  conj_tac >- (rpt strip_tac >> gvs[]) >>
  conj_tac >- (gvs[observable_call_def] >> metis_tac[]) >>
  simp[] >>
  eq_tac
  >- (strip_tac >>
      `MEM op [Call; CallCode; DelegateCall; StaticCall; Create; Create2; Gas]`
        by simp[] >>
      drule_all frame_encode_system >> gvs[]) >>
  strip_tac >> gvs[] >>
  `opcode op = opcode Gas` by
    gvs[encode_inst_def, evm_opcode_byte_def, evm_opcode_table_def, opcode_def] >>
  `op = Gas` by (irule opcode_wf_inj >> simp[wf_opname_def]) >> simp[]
QED

Theorem frame_continue_transplant[local]:
  es.contexts = (c,rb)::rest /\ wf_state es /\
  (!op. next_opcode c = SOME op ==>
    ~MEM op [Call; CallCode; DelegateCall; StaticCall; Create; Create2]) /\
  step (es with contexts := [(c,rb)]) = (INL (),t) /\
  LENGTH t.contexts = 1 /\ asm_evm_rel p a t ==>
  ?es1. step es = (INL (),es1) /\
    LENGTH es1.contexts = LENGTH es.contexts /\
    run_call es1 = run_call es /\ asm_evm_rel p a es1
Proof
  strip_tac >> Cases_on `rest = []`
  >- (`es with contexts := [(c,rb)] = es` by
        (gvs[execution_state_component_equality]) >>
      gvs[] >>
      irule run_call_same_depth_step >> simp[]) >>
  drule_all step_transplant_continue >> strip_tac >>
  qexists_tac `t with contexts := (c',rb)::rest` >>
  conj_tac >- simp[] >>
  conj_asm1_tac >- simp[] >>
  conj_tac >- (irule run_call_same_depth_step >> simp[]) >>
  gvs[asm_evm_rel_def]
QED

Theorem frame_continue_rel[local]:
  asm_frame_rel prog data es0 a es /\
  step es = (INL (),es1) /\
  LENGTH es1.contexts = LENGTH es.contexts /\
  asm_evm_rel (prog ++ [AsmDataItem data]) a1 es1 /\
  a1.as_call_ctx = a.as_call_ctx /\
  a1.as_requests = a.as_requests /\ call_trace es1 = call_trace es /\
  a1.as_outcomes = MAP SND (call_trace es1) /\
  a1.as_gas_readings = gas_readings es1 ==>
  asm_frame_rel prog data es0 a1 es1
Proof
  strip_tac >>
  qpat_x_assum `asm_frame_rel _ _ _ _ _` mp_tac >>
  simp[asm_frame_rel_def] >> strip_tac >>
  `!addr. c.msgParams.outputTo <> Code addr` by
    metis_tac[frame_rel_output_to] >>
  `outputTo_consistent es` by gvs[outputTo_consistent_def] >>
  `same_frame_rel es es1` by (irule step_same_frame >> simp[]) >>
  `wf_state es1` by
    (drule step_preserves_wf_state >> simp[]) >>
  `account_empty (lookup_account c.msgParams.callee es1.originalAccounts) =
   account_empty (lookup_account c.msgParams.callee es.originalAccounts)` by
    (irule step_creation_original_empty >> metis_tac[]) >>
  `!addr. account_already_created (lookup_account addr es.rollback.accounts) ==>
      account_already_created (lookup_account addr es1.rollback.accounts)` by
    (mp_tac (Q.INST [`d` |-> `LENGTH es.contexts`, `B` |-> `es.rollback`,
                    `s` |-> `es`, `t` |-> `es1`, `x` |-> `()`]
       step_continuing_collision_current) >> simp[]) >>
  `RTC (\a b. LENGTH a.contexts >= LENGTH es0.contexts /\
              step a = (INL (), b)) es0 es1` by
    (irule (cj 2 relationTheory.RTC_RULES_RIGHT1) >>
     qexists_tac `es` >> gvs[]) >>
  Cases_on `es1.contexts` >> gvs[same_frame_rel_def] >>
  PairCases_on `h` >> gvs[] >>
  `?d1. es1.msdomain = Collect d1` by
    (Cases_on `es1.msdomain` >> gvs[msdomain_compatible_def]) >>
  simp[asm_frame_rel_def] >> gvs[call_requests_def]
QED

Theorem frame_terminal_transplant[local]:
  asm_frame_rel prog data es0 a es /\ es.contexts = (c,rb)::rest /\
  (!op. next_opcode c = SOME op ==>
    ~MEM op [Call; CallCode; DelegateCall; StaticCall; Create; Create2]) /\
  step (es with contexts := [(c,rb)]) = (INR e,t) /\
  t.contexts = [(ct,rt)] /\ ~vfm_abort e ==>
  ?r es' lgs. run_call es = SOME (r,es') /\
    frame_outcome es0 r es' e ct.returnData lgs /\
    (e = NONE ==> lgs = ct.logs /\ es'.rollback = t.rollback) /\
    call_requests es = [] /\ frame_last es
Proof
  strip_tac >>
  qpat_x_assum `asm_frame_rel _ _ _ _ _` mp_tac >>
  simp[asm_frame_rel_def] >> strip_tac >> gvs[] >>
  `!addr. c.msgParams.outputTo <> Code addr` by
    metis_tac[frame_rel_output_to] >>
  Cases_on `rest = []`
  >- (`es with contexts := [(c,rb)] = es` by
        gvs[execution_state_component_equality] >>
      `t.txParams = es.txParams` by
        (irule same_frame_rel_imp_txParams_rel >> irule step_same_frame >>
         gvs[outputTo_consistent_def]) >>
      `step es = (INR e,t)` by gvs[] >>
      `run_call es = SOME (INR e,t)` by
        (irule run_call_terminal_step >> simp[]) >>
      `call_trace es = []` by
        (drule frame_obs_terminal >> simp[]) >>
      qexistsl_tac [`INR e`,`t`,`ct.logs`] >>
      simp[frame_outcome_def, call_requests_def, frame_last_def]) >>
  drule_all (SRULE [MEM] step_transplant_end) >> strip_tac >> gvs[] >>
  `LENGTH es'.contexts < LENGTH es.contexts` by
    (`2 <= LENGTH es.contexts` by (Cases_on `rest` >> gvs[]) >>
     drule_all frame_outcome_nested_length >> simp[]) >>
  `run_call es = SOME (INL (),es')` by
    (irule frame_outcome_nested_run >> Cases_on `rest` >> gvs[] >> metis_tac[]) >>
  `call_trace es = []` by (drule frame_obs_terminal >> simp[]) >>
  mp_tac (Q.INST [`r` |-> `INL ()`, `exc` |-> `e`,
    `out` |-> `c'.returnData`] frame_outcome_mid) >>
  simp[] >> strip_tac >>
  qexists_tac `c.logs ++ lgs` >>
  simp[call_requests_def, frame_last_def] >> gvs[]
QED

Theorem frame_terminal_singleton_length:
  wf_state es /\ es.contexts = (c,rb)::rest /\
  (!addr. c.msgParams.outputTo <> Code addr) /\
  step (es with contexts := [(c,rb)]) = (INR e,t) /\ ~vfm_abort e ==>
  LENGTH t.contexts = 1
Proof
  strip_tac >>
  `EVERY (wf_context o FST) (es with contexts := [(c,rb)]).contexts` by
    gvs[wf_state_def] >>
  `(es with contexts := [(c,rb)]).contexts <> []` by simp[] >>
  `outputTo_consistent (es with contexts := [(c,rb)])` by
    simp[outputTo_consistent_def] >>
  drule_all step_inr_not_abort_length >> simp[] >> strip_tac >>
  drule step_preserves_nonempty_contexts >> simp[] >>
  Cases_on `t.contexts` >> gvs[]
QED

Theorem frame_starved_lift:
  asm_frame_rel prog data es0 a es /\ es.contexts = (c,rb)::rest /\
  (!op. next_opcode c = SOME op ==>
    ~MEM op [Call; CallCode; DelegateCall; StaticCall; Create; Create2]) /\
  step (es with contexts := [(c,rb)]) = (INR (SOME exc),t) /\
  (exc = OutOfGas \/ exc = StackOverflow) ==>
  ?r es'. run_call es = SOME (r,es') /\ frame_resource_starved es0 r es' /\
          call_requests es = [] /\ frame_last es
Proof
  strip_tac >>
  `wf_state es /\ (!addr. c.msgParams.outputTo <> Code addr)` by
    (gvs[asm_frame_rel_def] >> metis_tac[frame_rel_output_to]) >>
  `~vfm_abort (SOME exc)` by
    (gvs[vfm_abort_def]) >>
  `LENGTH t.contexts = 1` by
    (irule frame_terminal_singleton_length >> goal_assum (drule_at Any) >>
     simp[] >> metis_tac[]) >>
  `?op. frame_inst_raises es exc op` by
    (drule_at (Pat `step _ = _`) step_transplant_raises >>
     gvs[wf_state_def] >> metis_tac[]) >>
  `frame_inst_raises es0 exc op` by
    (irule frameGasTheory.frame_inst_raises_mid >> qexists_tac `es` >>
     fs[asm_frame_rel_def] >> gvs[]) >>
  `frame_raises es0 exc` by
    (irule frameGasTheory.frame_inst_raises_frame_raises >>
     simp[] >> metis_tac[]) >>
  Cases_on `t.contexts` >> gvs[] >> PairCases_on `h` >>
  drule (SRULE [MEM] frame_terminal_transplant) >>
  disch_then drule >> simp[vfm_abort_def] >> strip_tac >>
  goal_assum (drule_at Any) >> simp[frame_resource_starved_def] >>
  metis_tac[]
QED

Theorem frame_terminal_lift:
  asm_frame_rel prog data es0 a es /\ es.contexts = (c,rb)::rest /\
  (!op. next_opcode c = SOME op ==>
    ~MEM op [Call; CallCode; DelegateCall; StaticCall; Create; Create2]) /\
  step (es with contexts := [(c,rb)]) = (INR e,t) /\
  LENGTH t.contexts = 1 /\ ~vfm_abort e ==>
  ?r es' lgs. run_call es = SOME (r,es') /\
    frame_outcome es0 r es' e (FST (HD t.contexts)).returnData lgs /\
    (e = NONE ==> lgs = (FST (HD t.contexts)).logs /\
                  es'.rollback = t.rollback) /\ call_requests es = [] /\ frame_last es
Proof
  strip_tac >> Cases_on `t.contexts` >> gvs[] >> PairCases_on `h` >>
  drule (SRULE [MEM] frame_terminal_transplant) >>
  disch_then drule >> simp[]
QED

Theorem frame_terminal_rel_lift[local]:
  asm_frame_rel prog data es0 a es /\ es.contexts = (c,rb)::rest /\
  (!op. next_opcode c = SOME op ==>
    ~MEM op [Call; CallCode; DelegateCall; StaticCall; Create; Create2]) /\
  step (es with contexts := [(c,rb)]) = (INR e,t) /\
  LENGTH t.contexts = 1 /\ ~vfm_abort e /\
  asm_evm_rel (prog ++ [AsmDataItem data]) a1 t ==>
  ?r es' lgs. run_call es = SOME (r,es') /\
    frame_outcome es0 r es' e a1.as_returndata lgs /\
    (e = NONE ==> lgs = a1.as_logs /\
      es'.rollback.accounts = a1.as_accounts /\
      es'.rollback.toDelete = a1.as_pending_deletions /\
      es'.rollback.tStorage = a1.as_transient) /\ call_requests es = [] /\
    frame_last es
Proof
  strip_tac >> drule_all frame_terminal_lift >> strip_tac >>
  Cases_on `t.contexts` >> gvs[] >> PairCases_on `h` >>
  gvs[asm_evm_rel_def] >> goal_assum (drule_at Any) >> simp[]
QED

Theorem frame_asm_stack_observers[local]:
  MEM r [asm_binop f a; asm_unop g a; asm_ternop h a;
         asm_push_val w a; asm_pop a; asm_dup n a; asm_swap n a;
         asm_state_unop k a] /\
  (r = AsmOK a1 \/ r = AsmHalt a1) ==>
  a1.as_requests = a.as_requests /\ a1.as_outcomes = a.as_outcomes /\
  a1.as_gas_readings = a.as_gas_readings /\ a1.as_call_ctx = a.as_call_ctx
Proof
  simp[MEM] >> strip_tac >>
  gvs[asm_binop_def, asm_unop_def, asm_ternop_def, asm_push_val_def,
      asm_pop_def, asm_dup_def, asm_swap_def, asm_state_unop_def,
      asm_next_def, AllCaseEqs()]
QED

Theorem frame_asm_memory_observers[local]:
  MEM r [asm_mload a; asm_mstore a; asm_mstore8 a; asm_sload a;
         asm_sstore a; asm_tload a; asm_tstore a; asm_jump pc a;
         asm_jumpi pc a; asm_return_op a; asm_revert_op a;
         asm_log n a; asm_sha3 a; asm_copy_to_mem bytes a;
         asm_returndatacopy a; asm_extcodecopy a; asm_mcopy a] /\
  (r = AsmOK a1 \/ r = AsmHalt a1) ==>
  a1.as_requests = a.as_requests /\ a1.as_outcomes = a.as_outcomes /\
  a1.as_gas_readings = a.as_gas_readings /\ a1.as_call_ctx = a.as_call_ctx
Proof
  simp[MEM] >> strip_tac >>
  gvs[asm_mload_def, asm_mstore_def, asm_mstore8_def, asm_sload_def,
      asm_sstore_def, asm_tload_def, asm_tstore_def, asm_jump_def,
      asm_jumpi_def, asm_return_op_def, asm_revert_op_def, asm_log_def,
      asm_sha3_def, asm_copy_to_mem_def, asm_returndatacopy_def,
      asm_extcodecopy_def, asm_mcopy_def, asm_expand_memory_def,
      asm_next_def, AllCaseEqs()]
QED

Theorem frame_pred_cond[local]:
  P (if b then x else y) = (if b then P x else P y)
Proof
  Cases_on `b` >> simp[]
QED

Theorem frame_context_pred[local]:
  !P name a. name <> "GAS" /\ P NONE /\
  (!w. P (SOME (asm_push_val w a))) /\
  (!k. P (SOME (asm_state_unop k a))) ==>
  P (asm_step_context name a)
Proof
  rpt gen_tac >> strip_tac >>
  pure_rewrite_tac[asm_step_context_def] >>
  ASM_SIMP_TAC bool_ss [frame_pred_cond]
QED

Theorem frame_asm_group_observers:
  name <> "GAS" /\ ~is_evm_call_name name /\ name <> "SELFDESTRUCT" /\
  MEM (SOME r) [asm_step_arith name a; asm_step_compare name a;
    asm_step_bitwise name a; asm_step_memory name a;
    asm_step_control pc name a; asm_step_extcall name a;
    asm_step_copy name a; asm_step_context name a] /\
  (r = AsmOK a1 \/ r = AsmHalt a1) ==>
  a1.as_requests = a.as_requests /\ a1.as_outcomes = a.as_outcomes /\
  a1.as_gas_readings = a.as_gas_readings /\ a1.as_call_ctx = a.as_call_ctx
Proof
  simp[MEM, is_evm_call_name_def] >> strip_tac >>
  all_tac
  >- suspend "arith" >- suspend "arith"
  >- suspend "compare" >- suspend "compare"
  >- suspend "bitwise" >- suspend "bitwise"
  >- suspend "memory" >- suspend "memory"
  >- suspend "control" >- suspend "control"
  >- suspend "extcall" >- suspend "extcall"
  >- suspend "copy" >- suspend "copy"
  >- suspend "context" >> suspend "context"
QED

Resume frame_asm_group_observers[arith]:
  markerLib.RESUME_TAC >> rpt strip_tac >>
  qpat_x_assum `SOME _ = asm_step_arith _ _` (mp_tac o SYM) >>
  rpt (qpat_x_assum `name <> _` kall_tac) >>
  simp[NoAsms, asm_step_arith_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[frame_asm_stack_observers, MEM]
QED
Resume frame_asm_group_observers[compare]:
  markerLib.RESUME_TAC >> rpt strip_tac >> gvs[asm_step_compare_def, AllCaseEqs()] >>
  metis_tac[frame_asm_stack_observers, MEM]
QED
Resume frame_asm_group_observers[bitwise]:
  markerLib.RESUME_TAC >> rpt strip_tac >> gvs[asm_step_bitwise_def, AllCaseEqs()] >>
  metis_tac[frame_asm_stack_observers, MEM]
QED
Resume frame_asm_group_observers[memory]:
  markerLib.RESUME_TAC >>
  gvs[asm_step_memory_def, AllCaseEqs()] >>
  gvs[asm_pop_def, asm_push_val_def, asm_next_def, AllCaseEqs()] >>
  all_tac >>~- ([`a1.as_requests = a.as_requests`],
    metis_tac[frame_asm_memory_observers, frame_asm_stack_observers, MEM])
QED
Resume frame_asm_group_observers[control]:
  markerLib.RESUME_TAC >> rpt strip_tac >> gvs[asm_step_control_def, asm_next_def, AllCaseEqs()] >>
  metis_tac[frame_asm_memory_observers, MEM]
QED
Resume frame_asm_group_observers[extcall]:
  markerLib.RESUME_TAC >> rpt strip_tac >> gvs[asm_step_extcall_def]
QED
Resume frame_asm_group_observers[copy]:
  markerLib.RESUME_TAC >> rpt strip_tac >> gvs[asm_step_copy_def, AllCaseEqs()] >>
  metis_tac[frame_asm_memory_observers, MEM]
QED
Resume frame_asm_group_observers[context]:
  markerLib.RESUME_TAC >>
  qspec_then `\v. !r a1. v = SOME r /\
    (r = AsmOK a1 \/ r = AsmHalt a1) ==>
    a1.as_requests = a.as_requests /\ a1.as_outcomes = a.as_outcomes /\
    a1.as_gas_readings = a.as_gas_readings /\ a1.as_call_ctx = a.as_call_ctx` mp_tac frame_context_pred >>
  disch_then (qspecl_then [`name`,`a`] mp_tac) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  (impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- simp[] >>
     conj_tac >> simp_tac std_ss [] >>
     metis_tac[frame_asm_stack_observers, MEM])) >>
  disch_then (qspecl_then [`r`,`a1`] mp_tac) >> simp[]
QED
Finalise frame_asm_group_observers[local]

Theorem frame_asm_step_observers:
  (!name. inst = AsmOp name ==>
    ~is_evm_call_name name /\ name <> "GAS" /\ name <> "SELFDESTRUCT") /\
  (asm_step labels pc inst a = AsmOK a1 \/
   asm_step labels pc inst a = AsmHalt a1) ==>
  a1.as_requests = a.as_requests /\ a1.as_outcomes = a.as_outcomes /\
  a1.as_gas_readings = a.as_gas_readings /\ a1.as_call_ctx = a.as_call_ctx
Proof
  Cases_on `inst` >> simp[asm_step_def] >> strip_tac >>
  gvs[asm_next_def, AllCaseEqs()] >>
  gvs[asm_step_op_def, AllCaseEqs()] >>
  gvs[asm_dup_def, asm_swap_def, asm_log_def, asm_expand_memory_def,
      asm_next_def, AllCaseEqs()] >>
  metis_tac[frame_asm_group_observers, MEM]
QED

Theorem frame_plain_singleton_sim[local]:
  asm_frame_prog_ok prog /\ asm_frame_rel prog data es0 a es /\
  es.contexts = (c,rb)::rest /\
  a.as_pc < LENGTH prog /\ ~is_data_inst (EL a.as_pc prog) /\
  EL a.as_pc prog <> AsmOp "CALL" /\
  EL a.as_pc prog <> AsmOp "STATICCALL" /\
  EL a.as_pc prog <> AsmOp "DELEGATECALL" /\
  EL a.as_pc prog <> AsmOp "CREATE" /\
  EL a.as_pc prog <> AsmOp "CREATE2" /\
  EL a.as_pc prog <> AsmOp "SELFDESTRUCT" /\
  EL a.as_pc prog <> AsmOp "GAS" ==>
  (?t exc. step (es with contexts := [(c,rb)]) = (INR (SOME exc),t) /\
     (exc = OutOfGas \/ exc = StackOverflow)) \/
  case asm_step (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
                (EL a.as_pc prog) a of
    AsmOK a1 => ?t. step (es with contexts := [(c,rb)]) = (INL (),t) /\
      LENGTH t.contexts = 1 /\ asm_evm_rel (prog ++ [AsmDataItem data]) a1 t
  | AsmHalt a1 => ?t. step (es with contexts := [(c,rb)]) = (INR NONE,t) /\
      LENGTH t.contexts = 1 /\ asm_evm_rel (prog ++ [AsmDataItem data]) a1 t
  | AsmRevert a1 => ?t. step (es with contexts := [(c,rb)]) = (INR (SOME Reverted),t) /\
      LENGTH t.contexts = 1 /\ asm_evm_rel (prog ++ [AsmDataItem data]) a1 t
  | AsmFault a1 => ?t exc. step (es with contexts := [(c,rb)]) = (INR (SOME exc),t) /\
      exc <> Reverted /\ ~vfm_abort (SOME exc) /\ LENGTH t.contexts = 1 /\
      (FST (HD t.contexts)).returnData = []
  | AsmError _ => T
Proof
  strip_tac >> irule asm_evm_step_starve >>
  drule_all frame_local_instruction >> strip_tac >>
  gvs[asm_frame_prog_ok_def, asm_frame_rel_def] >>
  metis_tac[frame_rel_singleton]
QED

Theorem frame_plain_step:
  asm_frame_prog_ok prog /\ asm_frame_rel prog data es0 a es /\
  a.as_pc < LENGTH prog /\ ~is_data_inst (EL a.as_pc prog) /\
  EL a.as_pc prog <> AsmOp "CALL" /\
  EL a.as_pc prog <> AsmOp "STATICCALL" /\
  EL a.as_pc prog <> AsmOp "DELEGATECALL" /\
  EL a.as_pc prog <> AsmOp "CREATE" /\
  EL a.as_pc prog <> AsmOp "CREATE2" /\
  EL a.as_pc prog <> AsmOp "SELFDESTRUCT" /\
  EL a.as_pc prog <> AsmOp "GAS" ==>
  asm_frame_step_ok prog data es0 a es /\
  ((!e. asm_step (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
       (EL a.as_pc prog) a <> AsmError e) ==>
   frame_last es \/ ?a1 es1.
     asm_step (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
       (EL a.as_pc prog) a = AsmOK a1 /\
     frame_next es es1 /\ asm_frame_rel prog data es0 a1 es1)
Proof
  strip_tac >>
  `?c rb rest. es.contexts = (c,rb)::rest` by gvs[asm_frame_rel_def] >>
  `asm_evm_rel (prog ++ [AsmDataItem data]) a es /\ wf_state es` by
    gvs[asm_frame_rel_def] >>
  drule_all frame_local_opcode >> strip_tac >>
  drule_all frame_plain_singleton_sim >> strip_tac
  >- (drule (SRULE [MEM] frame_starved_lift) >>
      disch_then drule >> simp[] >> strip_tac >>
      gvs[asm_frame_step_ok_def])
  >- (drule (SRULE [MEM] frame_starved_lift) >>
      disch_then drule >> simp[] >> strip_tac >>
      gvs[asm_frame_step_ok_def]) >>
  Cases_on `asm_step (SND (compute_label_offsets prog))
    (build_offset_to_pc prog) (EL a.as_pc prog) a` >>
  gvs[asm_frame_step_ok_def]
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "revert"
  >> suspend "fault"
QED

Resume frame_plain_step[ok]:
  drule_all (SRULE [MEM] frame_continue_transplant) >> strip_tac >>
  `next_opcode (FST (HD es.contexts)) <> SOME Gas /\
   ~observable_call (FST (HD es.contexts))` by simp[] >>
  `LENGTH es1.contexts = LENGTH es.contexts` by simp[] >>
  drule_all frame_obs_plain_step >> strip_tac >>
  `!name. EL a.as_pc prog = AsmOp name ==>
    ~is_evm_call_name name /\ name <> "GAS" /\ name <> "SELFDESTRUCT"` by
    (drule_all frame_local_instruction >> strip_tac >>
     gvs[asm_frame_prog_ok_def] >> metis_tac[]) >>
  `a'.as_requests = a.as_requests /\ a'.as_outcomes = a.as_outcomes /\
   a'.as_gas_readings = a.as_gas_readings /\ a'.as_call_ctx = a.as_call_ctx` by
    (irule frame_asm_step_observers >> metis_tac[]) >>
  `asm_frame_rel prog data es0 a' es1` by
    (irule frame_continue_rel >> simp[] >>
     conj_tac >- gvs[asm_frame_rel_def] >>
     conj_tac >- gvs[asm_frame_rel_def] >>
     qexistsl_tac [`a`,`es`] >> simp[]) >>
  conj_tac >- (disj2_tac >> metis_tac[]) >>
  simp[] >> disj2_tac >> qexists_tac `es1` >>
  simp[frame_next_def] >> metis_tac[]
QED
Resume frame_plain_step[halt]:
  drule (SRULE [MEM] frame_terminal_rel_lift) >>
  disch_then drule >> simp[vfm_abort_def] >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  `!name. EL a.as_pc prog = AsmOp name ==>
    ~is_evm_call_name name /\ name <> "GAS" /\ name <> "SELFDESTRUCT"` by
    (drule_all frame_local_instruction >> strip_tac >>
     gvs[asm_frame_prog_ok_def] >> metis_tac[]) >>
  `a'.as_requests = a.as_requests` by
    metis_tac[frame_asm_step_observers] >>
  simp[] >> disj2_tac >> gvs[asm_frame_rel_def]
QED
Resume frame_plain_step[revert]:
  drule (SRULE [MEM] frame_terminal_rel_lift) >>
  disch_then drule >> simp[vfm_abort_def] >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  `EL a.as_pc prog = AsmOp "REVERT"` by metis_tac[asm_step_revert_inst] >>
  `FLOOKUP c.msgParams.parsed c.pc = SOME Revert` by
    (drule_all frame_next_opcode >> strip_tac >>
     `op = Revert` by
       (irule opcode_wf_inj >> simp[wf_opname_def, opcode_def] >>
        gvs[encode_inst_def] >> EVAL_TAC) >>
     gvs[next_opcode_def, AllCaseEqs()]) >>
  `?op. frame_inst_raises es Reverted op /\
        !op'. FLOOKUP c.msgParams.parsed c.pc = SOME op' ==> op' = op` by
    (irule step_transplant_raises >> gvs[wf_state_def] >>
     metis_tac[frame_rel_output_to]) >>
  `frame_inst_raises es0 Reverted Revert` by
    (irule frameGasTheory.frame_inst_raises_mid >> qexists_tac `es` >>
     fs[asm_frame_rel_def] >> gvs[] >> metis_tac[]) >>
  simp[] >> disj2_tac >> metis_tac[]
QED
Resume frame_plain_step[fault]:
  drule_all (SRULE [MEM] frame_terminal_lift) >> strip_tac >>
  simp[] >> disj2_tac >> metis_tac[]
QED
Finalise frame_plain_step[local]

Theorem frame_rel_readings_update[local]:
  asm_evm_rel p a es ==>
  asm_evm_rel p (a with as_gas_readings := readings) es
Proof
  simp[asm_evm_rel_def]
QED

Theorem frame_gas_asm_step[local]:
  a.as_gas_readings = w::readings ==>
  asm_step labels pc (AsmOp "GAS") a =
    AsmOK (a with <|as_stack := w::a.as_stack; as_pc := a.as_pc + 1;
                   as_gas_readings := readings|>)
Proof
  simp[asm_step_def, asm_step_op_def, asm_step_arith_def,
       asm_step_compare_def, asm_step_bitwise_def, asm_step_memory_def,
       asm_step_control_def, asm_step_extcall_def, asm_step_copy_def,
       asm_step_context_def, asm_gas_def, asm_push_val_def, asm_next_def]
QED

Theorem frame_gas_step:
  asm_frame_prog_ok prog /\ asm_frame_rel prog data es0 a es /\
  a.as_pc < LENGTH prog /\ ~is_data_inst (EL a.as_pc prog) /\
  EL a.as_pc prog <> AsmOp "CALL" /\
  EL a.as_pc prog <> AsmOp "STATICCALL" /\
  EL a.as_pc prog = AsmOp "GAS" ==>
  asm_frame_step_ok prog data es0 a es /\
  ((!e. asm_step (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
       (EL a.as_pc prog) a <> AsmError e) ==>
   frame_last es \/ ?a1 es1.
     asm_step (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
       (EL a.as_pc prog) a = AsmOK a1 /\
     frame_next es es1 /\ asm_frame_rel prog data es0 a1 es1)
Proof
  strip_tac >>
  `EL a.as_pc prog <> AsmOp "DELEGATECALL" /\
   EL a.as_pc prog <> AsmOp "CREATE" /\
   EL a.as_pc prog <> AsmOp "CREATE2" /\
   EL a.as_pc prog <> AsmOp "SELFDESTRUCT"` by simp[] >>
  `?c rb rest. es.contexts = (c,rb)::rest` by gvs[asm_frame_rel_def] >>
  `asm_evm_rel (prog ++ [AsmDataItem data]) a es /\ wf_state es` by
    gvs[asm_frame_rel_def] >>
  drule_all frame_local_opcode >> strip_tac >>
  `asm_evm_rel (prog ++ [AsmDataItem data]) a
    (es with contexts := [(c,rb)])` by metis_tac[frame_rel_singleton] >>
  `asm_encoding_wf prog /\ (!j. j <= a.as_pc ==>
    ~is_data_inst (EL j prog))` by metis_tac[frame_local_instruction] >>
  `LENGTH (es with contexts := [(c,rb)]).contexts = 1` by simp[] >>
  drule_all asm_evm_gas_step >> strip_tac
  >- (drule (SRULE [MEM] frame_starved_lift) >>
      disch_then drule >> simp[] >> strip_tac >>
      gvs[asm_frame_step_ok_def])
  >- (drule (SRULE [MEM] frame_starved_lift) >>
      disch_then drule >> simp[] >> strip_tac >>
      gvs[asm_frame_step_ok_def]) >>
  suspend "continue"
QED
Resume frame_gas_step[continue]:
  rename1 `step (es with contexts := [(c,rb)]) = (INL (),t)` >>
  drule_all frame_continue_transplant >> strip_tac >>
  `LENGTH es1.contexts = LENGTH es.contexts /\
   next_opcode (FST (HD es.contexts)) = SOME Gas` by simp[] >>
  drule_all frame_obs_gas_step >> strip_tac >>
  `HD (FST (HD es1.contexts)).stack = w` by
    (qpat_x_assum `asm_evm_rel _ _ es1` mp_tac >>
     simp[asm_evm_rel_def] >> Cases_on `es1.contexts` >> simp[] >>
     PairCases_on `h` >> simp[] >> strip_tac >> gvs[]) >>
  `a.as_gas_readings = w::gas_readings es1` by
    gvs[asm_frame_rel_def] >>
  drule frame_gas_asm_step >> strip_tac >>
  `asm_frame_rel prog data es0
     (a with <|as_stack := w::a.as_stack; as_pc := a.as_pc + 1;
               as_gas_readings := gas_readings es1|>) es1` by
    (irule frame_continue_rel >> simp[] >>
     conj_tac >- gvs[asm_frame_rel_def] >>
     conj_tac
     >- (drule frame_rel_readings_update >>
         disch_then (qspec_then `gas_readings es1` mp_tac) >> simp[]) >>
     qexistsl_tac [`a`,`es`] >> simp[]) >>
  simp[asm_frame_step_ok_def] >> conj_tac
  >- (disj2_tac >> metis_tac[]) >>
  disj2_tac >> qexists_tac `es1` >> simp[frame_next_def] >> metis_tac[]
QED
Finalise frame_gas_step[local]

Theorem asm_frame_gas_readings_available:
  asm_frame_prog_ok prog /\ asm_frame_rel prog data es0 a es /\
  a.as_pc < LENGTH prog /\ ~is_data_inst (EL a.as_pc prog) /\
  EL a.as_pc prog = AsmOp "GAS" ==>
  ((?r es'. run_call es = SOME (r,es') /\
      frame_resource_starved es0 r es' /\ call_requests es = []) \/
   gas_readings es <> [])
Proof
  strip_tac >>
  `EL a.as_pc prog <> AsmOp "CALL" /\
   EL a.as_pc prog <> AsmOp "STATICCALL" /\
   EL a.as_pc prog <> AsmOp "DELEGATECALL" /\
   EL a.as_pc prog <> AsmOp "CREATE" /\
   EL a.as_pc prog <> AsmOp "CREATE2" /\
   EL a.as_pc prog <> AsmOp "SELFDESTRUCT"` by simp[] >>
  `?c rb rest. es.contexts = (c,rb)::rest` by gvs[asm_frame_rel_def] >>
  `asm_evm_rel (prog ++ [AsmDataItem data]) a es /\ wf_state es` by
    gvs[asm_frame_rel_def] >>
  drule_all frame_local_opcode >> strip_tac >>
  `asm_evm_rel (prog ++ [AsmDataItem data]) a
    (es with contexts := [(c,rb)])` by metis_tac[frame_rel_singleton] >>
  `asm_encoding_wf prog /\ (!j. j <= a.as_pc ==>
    ~is_data_inst (EL j prog))` by metis_tac[frame_local_instruction] >>
  `LENGTH (es with contexts := [(c,rb)]).contexts = 1` by simp[] >>
  drule_all asm_evm_gas_step >> strip_tac
  >- (drule (SRULE [MEM] frame_starved_lift) >>
      disch_then drule >> simp[] >>
      impl_tac >- gvs[MEM] >> metis_tac[])
  >- (drule (SRULE [MEM] frame_starved_lift) >>
      disch_then drule >> simp[] >>
      impl_tac >- gvs[MEM] >> metis_tac[]) >>
  rename1 `step (es with contexts := [(c,rb)]) = (INL (),t)` >>
  drule_all frame_continue_transplant >> strip_tac >>
  `LENGTH es1.contexts = LENGTH es.contexts /\
   next_opcode (FST (HD es.contexts)) = SOME Gas` by simp[] >>
  drule_all frame_obs_gas_step >> simp[]
QED

Theorem asm_frame_noncall_step:
  asm_frame_prog_ok prog /\ asm_frame_rel prog data es0 as es /\
  as.as_pc < LENGTH prog /\ ~is_data_inst (EL as.as_pc prog) /\
  EL as.as_pc prog <> AsmOp "CALL" /\ EL as.as_pc prog <> AsmOp "STATICCALL" /\
  EL as.as_pc prog <> AsmOp "DELEGATECALL" /\
  EL as.as_pc prog <> AsmOp "CREATE" /\
  EL as.as_pc prog <> AsmOp "CREATE2" /\
  EL as.as_pc prog <> AsmOp "SELFDESTRUCT" ==>
  asm_frame_step_ok prog data es0 as es /\
  ((!e. asm_step (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
       (EL as.as_pc prog) as <> AsmError e) ==>
   frame_last es \/ ?as1 es1.
     asm_step (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
       (EL as.as_pc prog) as = AsmOK as1 /\
     frame_next es es1 /\ asm_frame_rel prog data es0 as1 es1)
Proof
  Cases_on `EL as.as_pc prog = AsmOp "GAS"`
  >- metis_tac[frame_gas_step] >>
  metis_tac[frame_plain_step]
QED

(* Non-context primitives leave the readings untouched, including faults
   and the call/create outcome consumers. Split each primitive separately. *)
Theorem asm_primitives_gas_readings_append[local]:
  !f. MEM f [asm_binop bin; asm_unop un; asm_ternop tern;
             asm_push_val v; asm_pop; asm_dup n; asm_swap n;
             asm_mload; asm_mstore; asm_mstore8; asm_sload; asm_sstore;
             asm_tload; asm_tstore; asm_jump pc; asm_jumpi pc;
             asm_return_op; asm_revert_op; asm_log n; asm_sha3;
             asm_copy_to_mem bytes; asm_returndatacopy; asm_extcodecopy;
             asm_mcopy; asm_selfdestruct; asm_exec_call static;
             asm_exec_staticcall; asm_exec_delegatecall;
             asm_exec_create; asm_exec_create2] ==>
  f (a with as_gas_readings := a.as_gas_readings ++ tail) =
  case f a of
    AsmOK b => AsmOK (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmHalt b => AsmHalt (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmRevert b => AsmRevert (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmFault b => AsmFault (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmError err => AsmError err
Proof
  rw[MEM] >>
  simp[asm_binop_def, asm_unop_def, asm_ternop_def, asm_push_val_def,
       asm_pop_def, asm_dup_def, asm_swap_def, asm_next_def,
       asm_mload_def, asm_mstore_def, asm_mstore8_def, asm_sload_def,
       asm_sstore_def, asm_tload_def, asm_tstore_def, asm_jump_def,
       asm_jumpi_def, asm_return_op_def, asm_revert_op_def, asm_log_def,
       asm_sha3_def, asm_copy_to_mem_def, asm_returndatacopy_def,
       asm_extcodecopy_def, asm_mcopy_def, asm_selfdestruct_def,
       asm_exec_call_def, asm_exec_staticcall_def, asm_exec_delegatecall_def,
       asm_exec_create_def, asm_exec_create2_def, asm_call_request_def,
       asm_create_request_def, asm_consume_call_outcome_def,
       asm_consume_create_outcome_def] >>
  let
    val append_readings = ``\r. case r of
      AsmOK b => AsmOK (b with as_gas_readings := b.as_gas_readings ++ tail)
    | AsmHalt b => AsmHalt (b with as_gas_readings := b.as_gas_readings ++ tail)
    | AsmRevert b => AsmRevert (b with as_gas_readings := b.as_gas_readings ++ tail)
    | AsmFault b => AsmFault (b with as_gas_readings := b.as_gas_readings ++ tail)
    | AsmError e => AsmError e``
    val commute_append = map (BETA_RULE o ISPEC append_readings)
      (COND_RAND :: map TypeBase.case_rand_of
        [``:'a list``, ``:'a option``, ``:'a # 'b``])
  in
    simp[asm_result_case_def, asm_state_component_equality,
         pairTheory.ELIM_UNCURRY, LET_THM] >>
    simp (commute_append @ [asm_result_case_def, LET_THM])
  end >>
  rpt CASE_TAC >> gvs[asm_state_component_equality]
QED

Theorem asm_groups_gas_readings_append[local]:
  !step. MEM step [asm_step_arith; asm_step_compare; asm_step_bitwise;
                  asm_step_memory; asm_step_control pc; asm_step_copy;
                  asm_step_extcall] ==>
  step name (a with as_gas_readings := a.as_gas_readings ++ tail) =
  OPTION_MAP (\r. case r of
    AsmOK b => AsmOK (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmHalt b => AsmHalt (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmRevert b => AsmRevert (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmFault b => AsmFault (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmError err => AsmError err) (step name a)
Proof
  rw[MEM] >>
  rw[asm_step_arith_def, asm_step_compare_def, asm_step_bitwise_def,
     asm_step_memory_def, asm_step_control_def, asm_step_copy_def,
     asm_step_extcall_def] >>
  simp[asm_next_def, asm_state_component_equality] >>
  irule asm_primitives_gas_readings_append >> simp[MEM] >> metis_tac[]
QED

Theorem asm_push_val_gas_readings_append[local]:
  asm_push_val v (a with as_gas_readings := a.as_gas_readings ++ tail) =
  case asm_push_val v a of
    AsmOK b => AsmOK (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmHalt b => AsmHalt (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmRevert b => AsmRevert (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmFault b => AsmFault (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmError err => AsmError err
Proof
  irule asm_primitives_gas_readings_append >> simp[MEM] >> metis_tac[]
QED

Theorem asm_state_unop_gas_readings_append[local]:
  (!x. f x (a with as_gas_readings := a.as_gas_readings ++ tail) = f x a) ==>
  asm_state_unop f (a with as_gas_readings := a.as_gas_readings ++ tail) =
  case asm_state_unop f a of
    AsmOK b => AsmOK (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmHalt b => AsmHalt (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmRevert b => AsmRevert (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmFault b => AsmFault (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmError err => AsmError err
Proof
  strip_tac >> Cases_on `a.as_stack` >>
  simp[asm_state_unop_def, asm_next_def, asm_state_component_equality]
QED

Theorem asm_context_gas_readings_append[local]:
  name <> "GAS" \/ a.as_gas_readings <> [] ==>
  asm_step_context name (a with as_gas_readings := a.as_gas_readings ++ tail) =
  OPTION_MAP (\r. case r of
    AsmOK b => AsmOK (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmHalt b => AsmHalt (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmRevert b => AsmRevert (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmFault b => AsmFault (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmError err => AsmError err) (asm_step_context name a)
Proof
  Cases_on `name = "GAS"`
  >- (gvs[asm_step_context_def] >> Cases_on `a.as_gas_readings` >>
      gvs[asm_gas_def, asm_push_val_def, asm_next_def,
          asm_state_component_equality]) >>
  disch_then kall_tac >>
  pure_rewrite_tac[asm_step_context_def,
                   Q.ISPEC `OPTION_MAP h` COND_RAND] >>
  simp[asm_push_val_gas_readings_append, asm_state_unop_gas_readings_append]
QED

Theorem asm_op_gas_readings_append[local]:
  name <> "GAS" \/ a.as_gas_readings <> [] ==>
  asm_step_op pc name (a with as_gas_readings := a.as_gas_readings ++ tail) =
  case asm_step_op pc name a of
    AsmOK b => AsmOK (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmHalt b => AsmHalt (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmRevert b => AsmRevert (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmFault b => AsmFault (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmError err => AsmError err
Proof
  disch_tac >>
  mp_tac asm_groups_gas_readings_append >>
  simp[MEM, DISJ_IMP_THM, FORALL_AND_THM] >> strip_tac >>
  drule asm_context_gas_readings_append >> strip_tac >>
  simp[asm_step_op_def] >>
  Cases_on `asm_step_arith name a` >> simp[] >>
  Cases_on `asm_step_compare name a` >> simp[] >>
  Cases_on `asm_step_bitwise name a` >> simp[] >>
  Cases_on `asm_step_memory name a` >> simp[] >>
  Cases_on `asm_step_control pc name a` >> simp[] >>
  Cases_on `asm_step_extcall name a` >> simp[] >>
  Cases_on `asm_step_copy name a` >> simp[] >>
  Cases_on `asm_step_context name a` >> simp[] >>
  Cases_on `ALOOKUP dup_table name` >> simp[] >>
  Cases_on `ALOOKUP swap_table name` >> simp[] >>
  Cases_on `ALOOKUP log_table name` >> simp[] >>
  irule asm_primitives_gas_readings_append >> simp[MEM] >> metis_tac[]
QED

(* Padding stays unread until GAS consumes the recorded prefix. *)
Theorem asm_step_gas_readings_append:
  inst <> AsmOp "GAS" \/ a.as_gas_readings <> [] ==>
  asm_step labels pc inst
    (a with as_gas_readings := a.as_gas_readings ++ tail) =
  case asm_step labels pc inst a of
    AsmOK b => AsmOK (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmHalt b => AsmHalt (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmRevert b => AsmRevert (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmFault b => AsmFault (b with as_gas_readings := b.as_gas_readings ++ tail)
  | AsmError err => AsmError err
Proof
  Cases_on `inst` >>
  simp[asm_step_def, asm_next_def, asm_state_component_equality]
  >- (strip_tac >> irule asm_op_gas_readings_append >> metis_tac[]) >>
  rpt CASE_TAC >> simp[asm_state_component_equality]
QED

(* Terminal primitives never consume a GAS observation. *)
Theorem asm_primitives_terminal_gas_readings[local]:
  !f. MEM f [asm_binop bin; asm_unop un; asm_ternop tern;
             asm_push_val v; asm_pop; asm_dup n; asm_swap n;
             asm_mload; asm_mstore; asm_mstore8; asm_sload; asm_sstore;
             asm_tload; asm_tstore; asm_jump pc; asm_jumpi pc;
             asm_return_op; asm_revert_op; asm_log n; asm_sha3;
             asm_copy_to_mem bytes; asm_returndatacopy; asm_extcodecopy;
             asm_mcopy; asm_selfdestruct; asm_exec_call static;
             asm_exec_staticcall; asm_exec_delegatecall;
             asm_exec_create; asm_exec_create2] ==>
  (f a = AsmHalt b \/ f a = AsmRevert b \/ f a = AsmFault b) ==>
  b.as_gas_readings = a.as_gas_readings
Proof
  gen_tac >> strip_tac >>
  `case f a of
     AsmHalt s => s.as_gas_readings = a.as_gas_readings
   | AsmRevert s => s.as_gas_readings = a.as_gas_readings
   | AsmFault s => s.as_gas_readings = a.as_gas_readings
   | _ => T` suffices_by
    (qpat_x_assum `MEM _ _` kall_tac >>
     Cases_on `f a` >> simp[] >> rpt strip_tac >> gvs[]) >>
  gvs[MEM] >>
  simp[asm_binop_def, asm_unop_def, asm_ternop_def, asm_push_val_def,
       asm_pop_def, asm_dup_def, asm_swap_def, asm_next_def,
       asm_mload_def, asm_mstore_def, asm_mstore8_def, asm_sload_def,
       asm_sstore_def, asm_tload_def, asm_tstore_def, asm_jump_def,
       asm_jumpi_def, asm_return_op_def, asm_revert_op_def, asm_log_def,
       asm_sha3_def, asm_copy_to_mem_def, asm_returndatacopy_def,
       asm_extcodecopy_def, asm_mcopy_def, asm_selfdestruct_def,
       asm_exec_call_def, asm_exec_staticcall_def, asm_exec_delegatecall_def,
       asm_exec_create_def, asm_exec_create2_def, asm_call_request_def,
       asm_create_request_def, asm_consume_call_outcome_def,
       asm_consume_create_outcome_def] >>
  let
    val terminal_readings = ``\r. case r of
      AsmHalt s => s.as_gas_readings = a.as_gas_readings
    | AsmRevert s => s.as_gas_readings = a.as_gas_readings
    | AsmFault s => s.as_gas_readings = a.as_gas_readings
    | _ => T``
    val shapes = [``:'a list``, ``:'a option``, ``:'a # 'b``]
    val commute_terminal = map (BETA_RULE o ISPEC terminal_readings)
      (COND_RAND :: map TypeBase.case_rand_of shapes)
    fun case_const ty = Prim_rec.prove_case_const_thm
      {case_def = TypeBase.case_def_of ty, nchotomy = TypeBase.nchotomy_of ty}
  in
    simp (commute_terminal @ map case_const shapes @
      [asm_result_case_def, pairTheory.ELIM_UNCURRY, LET_THM])
  end
QED

Theorem asm_groups_terminal_gas_readings[local]:
  !step. MEM step [asm_step_arith; asm_step_compare; asm_step_bitwise;
                  asm_step_memory; asm_step_control pc; asm_step_copy;
                  asm_step_extcall] ==>
  (step name a = SOME (AsmHalt b) \/
   step name a = SOME (AsmRevert b) \/
   step name a = SOME (AsmFault b)) ==>
  b.as_gas_readings = a.as_gas_readings
Proof
  rw[MEM] >>
  gvs[asm_step_arith_def, asm_step_compare_def, asm_step_bitwise_def,
      asm_step_memory_def, asm_step_control_def, asm_step_copy_def,
      asm_step_extcall_def, AllCaseEqs()] >>
  irule asm_primitives_terminal_gas_readings >> simp[MEM] >> metis_tac[]
QED

Theorem asm_context_not_terminal:
  asm_step_context name a <> SOME (AsmHalt b) /\
  asm_step_context name a <> SOME (AsmRevert b) /\
  asm_step_context name a <> SOME (AsmFault b)
Proof
  rw[asm_step_context_def] >>
  gvs[asm_push_val_def, asm_next_def, asm_state_unop_def, asm_gas_def,
      AllCaseEqs()]
QED

Theorem asm_op_terminal_gas_readings[local]:
  (asm_step_op pc name a = AsmHalt b \/
   asm_step_op pc name a = AsmRevert b \/
   asm_step_op pc name a = AsmFault b) ==>
  b.as_gas_readings = a.as_gas_readings
Proof
  mp_tac asm_groups_terminal_gas_readings >>
  simp[MEM, DISJ_IMP_THM, FORALL_AND_THM] >> strip_tac >>
  simp[asm_step_op_def] >>
  Cases_on `asm_step_arith name a` >> simp[]
  >- (Cases_on `asm_step_compare name a` >> simp[]
      >- (Cases_on `asm_step_bitwise name a` >> simp[]
          >- (Cases_on `asm_step_memory name a` >> simp[]
              >- (Cases_on `asm_step_control pc name a` >> simp[]
                  >- (Cases_on `asm_step_extcall name a` >> simp[]
                      >- (Cases_on `asm_step_copy name a` >> simp[]
                          >- (Cases_on `asm_step_context name a` >> simp[]
                              >- (Cases_on `ALOOKUP dup_table name` >> simp[]
                                  >- (Cases_on `ALOOKUP swap_table name` >> simp[]
                                      >- (Cases_on `ALOOKUP log_table name` >> simp[] >>
                                          gvs[asm_log_def, asm_dup_def, asm_swap_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
                                      gvs[asm_log_def, asm_dup_def, asm_swap_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
                                  gvs[asm_log_def, asm_dup_def, asm_swap_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
                              metis_tac[asm_context_not_terminal]) >> metis_tac[]) >>
                      metis_tac[]) >> metis_tac[]) >> metis_tac[]) >> metis_tac[]) >>
      metis_tac[]) >> metis_tac[]
QED

Theorem asm_step_terminal_gas_readings:
  (asm_step labels pc inst a = AsmHalt b \/
   asm_step labels pc inst a = AsmRevert b \/
   asm_step labels pc inst a = AsmFault b) ==>
  b.as_gas_readings = a.as_gas_readings
Proof
  Cases_on `inst` >> simp[asm_step_def]
  >- metis_tac[asm_op_terminal_gas_readings] >>
  rpt CASE_TAC >> simp[]
QED

(* GAS consumes one real reading before the unread assembly suffix. *)
Theorem asm_frame_gas_step_tail:
  asm_frame_prog_ok prog /\ asm_frame_rel_tail tail prog data es0 a es /\
  a.as_pc < LENGTH prog /\ ~is_data_inst (EL a.as_pc prog) /\
  EL a.as_pc prog = AsmOp "GAS" ==>
  (?r final. run_call es = SOME (r,final) /\
    frame_resource_starved es0 r final /\ call_requests es = []) \/
  ?es1 w a1.
    step es = (INL (),es1) /\ run_call es1 = run_call es /\
    gas_readings es = w::gas_readings es1 /\
    asm_step (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
      (AsmOp "GAS") a = AsmOK a1 /\
    asm_frame_rel_tail tail prog data es0 a1 es1
Proof
  strip_tac >>
  qabbrev_tac `b = a with as_gas_readings := gas_readings es` >>
  `asm_frame_rel prog data es0 b es /\ b.as_pc = a.as_pc /\
   a.as_gas_readings = gas_readings es ++ tail` by
    fs[asm_frame_rel_tail_def, Abbr `b`] >>
  `b.as_pc < LENGTH prog /\ ~is_data_inst (EL b.as_pc prog) /\
   EL b.as_pc prog = AsmOp "GAS"` by simp[is_data_inst_def] >>
  `EL b.as_pc prog <> AsmOp "CALL" /\
   EL b.as_pc prog <> AsmOp "STATICCALL" /\
   EL b.as_pc prog <> AsmOp "DELEGATECALL" /\
   EL b.as_pc prog <> AsmOp "CREATE" /\
   EL b.as_pc prog <> AsmOp "CREATE2" /\
   EL b.as_pc prog <> AsmOp "SELFDESTRUCT"` by simp[] >>
  `?c rb rest. es.contexts = (c,rb)::rest` by gvs[asm_frame_rel_def] >>
  `asm_evm_rel (prog ++ [AsmDataItem data]) b es /\ wf_state es` by
    gvs[asm_frame_rel_def] >>
  drule_all frame_local_opcode >> strip_tac >>
  `asm_evm_rel (prog ++ [AsmDataItem data]) b
    (es with contexts := [(c,rb)])` by metis_tac[frame_rel_singleton] >>
  `asm_encoding_wf prog /\ (!j. j <= b.as_pc ==>
    ~is_data_inst (EL j prog))` by metis_tac[frame_local_instruction] >>
  `LENGTH (es with contexts := [(c,rb)]).contexts = 1` by simp[] >>
  drule_all asm_evm_gas_step >> strip_tac
  >- (disj1_tac >> drule (SRULE [MEM] frame_starved_lift) >>
      disch_then drule >> simp[] >>
      impl_tac >- gvs[MEM] >> metis_tac[])
  >- (disj1_tac >> drule (SRULE [MEM] frame_starved_lift) >>
      disch_then drule >> simp[] >>
      impl_tac >- gvs[MEM] >> metis_tac[]) >>
  rename1 `step (es with contexts := [(c,rb)]) = (INL (),t)` >>
  drule_all frame_continue_transplant >> strip_tac >>
  `LENGTH es1.contexts = LENGTH es.contexts /\
   next_opcode (FST (HD es.contexts)) = SOME Gas` by simp[] >>
  drule_all frame_obs_gas_step >> strip_tac >>
  `HD (FST (HD es1.contexts)).stack = w` by
    (qpat_x_assum `asm_evm_rel _ _ es1` mp_tac >>
     simp[asm_evm_rel_def] >> Cases_on `es1.contexts` >> simp[] >>
     PairCases_on `h` >> simp[] >> strip_tac >> gvs[]) >>
  `b.as_gas_readings = w::gas_readings es1` by gvs[asm_frame_rel_def] >>
  drule frame_gas_asm_step >> strip_tac >>
  `asm_frame_rel prog data es0
     (b with <|as_stack := w::b.as_stack; as_pc := b.as_pc + 1;
               as_gas_readings := gas_readings es1|>) es1` by
    (irule frame_continue_rel >> simp[] >>
     conj_tac >- gvs[asm_frame_rel_def] >>
     conj_tac
     >- (drule frame_rel_readings_update >>
         disch_then (qspec_then `gas_readings es1` mp_tac) >> simp[]) >>
     qexistsl_tac [`b`,`es`] >> simp[]) >>
  `a with <|as_stack := w::a.as_stack; as_pc := a.as_pc + 1;
             as_gas_readings := gas_readings es1|> =
   b with <|as_stack := w::b.as_stack; as_pc := b.as_pc + 1;
             as_gas_readings := gas_readings es1|>` by
    simp[Abbr `b`, asm_state_component_equality] >>
  disj2_tac >> qexistsl_tac [`es1`,`w`,
    `a with <|as_stack := w::a.as_stack; as_pc := a.as_pc + 1;
               as_gas_readings := gas_readings es1 ++ tail|>`] >>
  simp[asm_frame_rel_tail_def] >>
  conj_tac >- (irule frame_gas_asm_step >> simp[]) >>
  qpat_x_assum `asm_frame_rel prog data es0
    (b with <|as_stack := w::b.as_stack; as_pc := b.as_pc + 1;
              as_gas_readings := gas_readings es1|>) es1`
    (fn th => qpat_x_assum `b.as_pc = a.as_pc`
      (fn eq => ACCEPT_TAC (REWRITE_RULE [eq] th)))
QED

Theorem frame_plain_success_not_last:
  asm_frame_prog_ok prog /\ asm_frame_rel prog data es0 a es /\
  a.as_pc < LENGTH prog /\ ~is_data_inst (EL a.as_pc prog) /\
  EL a.as_pc prog <> AsmOp "CALL" /\
  EL a.as_pc prog <> AsmOp "STATICCALL" /\
  EL a.as_pc prog <> AsmOp "DELEGATECALL" /\
  EL a.as_pc prog <> AsmOp "CREATE" /\
  EL a.as_pc prog <> AsmOp "CREATE2" /\
  EL a.as_pc prog <> AsmOp "SELFDESTRUCT" /\
  EL a.as_pc prog <> AsmOp "GAS" /\
  run_call es = SOME (r,t) /\ ~frame_resource_starved es0 r t /\
  asm_step (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
    (EL a.as_pc prog) a = AsmOK a1 ==>
  ~frame_last es
Proof
  strip_tac >>
  `?c rb rest. es.contexts = (c,rb)::rest` by gvs[asm_frame_rel_def] >>
  `asm_evm_rel (prog ++ [AsmDataItem data]) a es /\ wf_state es` by
    gvs[asm_frame_rel_def] >>
  drule_all frame_local_opcode >> strip_tac >>
  drule_all frame_plain_singleton_sim >> simp[] >> strip_tac
  >- (drule (SRULE [MEM] frame_starved_lift) >>
      disch_then drule >> simp[] >> strip_tac >> gvs[])
  >- (drule (SRULE [MEM] frame_starved_lift) >>
      disch_then drule >> simp[] >> strip_tac >> gvs[]) >>
  drule_all frame_continue_transplant >> disch_then strip_assume_tac >>
  fs[frame_last_def]
QED
