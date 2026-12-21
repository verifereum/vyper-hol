Theory functionInlinerSiteReplayReturnFrames
Ancestors
  venomExecProofs[qualified,ignore_grammar]
  functionInlinerSiteGuard
  functionInlinerContract frameRawProjection frameExecutionPrefix ptrDiscipline
  contextCodegenRel contextRawReachable lowerDloadSafetyPhiEffects
  o1PassContract unitMemInv unitTransformDefs taintAgree ctxLookupAgreeHelpers
  o1LowerDloadJointRestore venomRetProps venomInstProofs venomInstProofs1
  venomExecSemantics venomState venomInst venomWf callLayoutDefs arithmetic words list venomLayout

(* Stable environment, independent of parameters, control and the heap. *)
Definition inl_replay_env_def:
  inl_replay_env s = (s.vs_initial_fmp, s.vs_call_ctx, s.vs_tx_ctx,
    s.vs_block_ctx, s.vs_data_section, s.vs_labels, s.vs_code, s.vs_prev_hashes)
End

Theorem inl_replay_enter_fields:
  enters_block fn s p ==>
  p.vs_fmp = s.vs_fmp /\ p.vs_params = s.vs_params /\ p.vs_halted = s.vs_halted /\
  inl_replay_env p = inl_replay_env s
Proof
  rw[enters_block_def] >>
  drule_then (fn th => once_rewrite_tac[th]) ld_phis_only_vars >>
  simp[inl_replay_env_def]
QED

Theorem inl_replay_term_fields:
  step_inst k C i s = OK p /\ is_terminator i.inst_opcode ==>
  p.vs_params = s.vs_params /\ inl_replay_env p = inl_replay_env s
Proof
  Cases_on `i.inst_opcode` >> simp[is_terminator_def] >>
  strip_tac >> gvs[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  gvs[AllCaseEqs(), jump_to_def, inl_replay_env_def] >> pairarg_tac >> gvs[]
QED

Theorem inl_replay_noninvoke_env:
  step_inst k C i s = OK p /\ i.inst_opcode <> INVOKE ==>
  inl_replay_env p = inl_replay_env s
Proof
  strip_tac >> Cases_on `is_terminator i.inst_opcode`
  >- (drule_all inl_replay_term_fields >> simp[]) >>
  fs[step_inst_non_invoke] >> drule_all step_inst_base_preserves_all >>
  simp[inl_replay_env_def]
QED

Theorem inl_replay_return_env:
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state caller callee)) = SOME p ==>
  inl_replay_env (p with vs_inst_idx := j) = inl_replay_env caller
Proof
  strip_tac >> drule_then (fn th => once_rewrite_tac[th]) ld_bind_outputs_vars_only >>
  Cases_on `ret.iret_adopt_fmp` >>
  simp[inl_replay_env_def, adopt_return_fmp_def, merge_callee_state_def]
QED

Theorem inl_replay_reachable_env:
  !vs C stk PG G tn fn i s. frame_reachable F vs C stk PG G tn fn i s ==>
  inl_replay_env s = inl_replay_env vs /\
  EVERY (\cf. inl_replay_env cf.cf_state = inl_replay_env vs) stk
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (drule inl_replay_enter_fields >> simp[inl_replay_env_def])
  >- (drule_all inl_replay_noninvoke_env >> simp[inl_replay_env_def])
  >- metis_tac[inl_replay_term_fields, inl_replay_enter_fields]
  >- (drule inl_replay_enter_fields >> gvs[setup_callee_def, AllCaseEqs(), inl_replay_env_def]) >>
  drule inl_replay_return_env >> fs[]
QED
