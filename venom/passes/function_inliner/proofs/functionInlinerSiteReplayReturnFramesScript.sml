Theory functionInlinerSiteReplayReturnFrames
Ancestors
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
  p.vs_fmp = s.vs_fmp /\ p.vs_params = s.vs_params /\ inl_replay_env p = inl_replay_env s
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

Theorem inl_replay_prefix_params:
  !C fn entry i s. execution_prefix C fn entry i s ==>
  s.vs_params = entry.vs_params
Proof
  ho_match_mp_tac execution_prefix_ind >> rpt conj_tac >> rpt strip_tac
  >- metis_tac[inl_replay_enter_fields]
  >- (simp[] >> metis_tac[step_preserves_params]) >>
  metis_tac[inl_replay_enter_fields, inl_replay_term_fields]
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
  !vs C stk PG G tn fn i s. frame_reachable vs C stk PG G tn fn i s ==>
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

Triviality inl_replay_word_advance:
  w2n (p:256 word) + z < dimword (:256) ==> w2n p <= w2n (p + n2w z)
Proof
  strip_tac >> `z < dimword (:256)` by (gvs[dimword_def] >> decide_tac) >>
  gvs[word_add_def, w2n_n2w]
QED

Theorem inl_replay_noninvoke_fmp:
  step_inst k C i s = OK p /\ i.inst_opcode <> INVOKE /\
  pre_fmp_opcode i.inst_opcode /\ dalloca_no_wrap i s ==>
  w2n s.vs_fmp <= w2n p.vs_fmp
Proof
  strip_tac >> fs[step_inst_non_invoke] >> Cases_on `i.inst_opcode = DALLOCA`
  >- (qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
      simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> rpt strip_tac >>
      gvs[dalloca_no_wrap_def, update_var_def] >>
      irule inl_replay_word_advance >> once_rewrite_tac[ADD_COMM] >> first_assum ACCEPT_TAC) >>
  `i.inst_opcode <> SETFMP /\ i.inst_opcode <> DRET` by fs[pre_fmp_opcode_def] >>
  drule_all step_inst_base_OK_fmp_frame >> simp[]
QED

Theorem inl_replay_src_opcode:
  EVERY wf_function C.ctx_functions /\ fmp_free_ctx C /\
  frame_reachable vs C stk PG G tn fn i s ==> pre_fmp_opcode i.inst_opcode
Proof
  strip_tac >> drule_all frame_reachable_raw >>
  disch_then (strip_assume_tac o MATCH_MP raw_reachable_members) >>
  fs[fmp_free_ctx_def, EVERY_MEM, pre_fmp_ops_def] >> metis_tac[]
QED

Theorem inl_replay_src_fmp_step:
  EVERY wf_function C.ctx_functions /\ fmp_free_ctx C /\ mem_inv raw_mem_ok C vs /\
  frame_reachable vs C stk PG G tn fn i s /\ i.inst_opcode <> INVOKE /\
  step_inst k C i s = OK p ==> w2n s.vs_fmp <= w2n p.vs_fmp
Proof
  strip_tac >> drule_all inl_replay_src_opcode >> strip_tac >>
  drule_all frame_reachable_raw >> strip_tac >>
  `dalloca_no_wrap i s` by (fs[mem_inv_raw_reachable, raw_mem_ok_def] >> metis_tac[]) >>
  drule_all inl_replay_noninvoke_fmp >> simp[]
QED

(* Adjacent inequalities suffice: a real return restores the saved FMP,
   whereas flattening a call keeps the FMP of the deeper activation. *)
Definition inl_replay_fmp_stack_def:
  (inl_replay_fmp_stack [] (w:num) <=> T) /\
  (inl_replay_fmp_stack (cf::stk) w <=>
     w2n cf.cf_state.vs_fmp <= w /\ inl_replay_fmp_stack stk (w2n cf.cf_state.vs_fmp))
End

Theorem inl_replay_fmp_stack_mono:
  inl_replay_fmp_stack stk w /\ w <= w' ==> inl_replay_fmp_stack stk w'
Proof
  Cases_on `stk` >> simp[inl_replay_fmp_stack_def] >> decide_tac
QED

Theorem inl_replay_reachable_fmp:
  !vs C stk PG G tn fn i s. frame_reachable vs C stk PG G tn fn i s ==>
  EVERY wf_function C.ctx_functions /\ fmp_free_ctx C /\ mem_inv raw_mem_ok C vs ==>
  inl_replay_fmp_stack stk (w2n s.vs_fmp)
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac
  >- simp[inl_replay_fmp_stack_def]
  >- (rpt strip_tac >> simp[] >>
      drule_all inl_replay_src_fmp_step >> strip_tac >>
      irule inl_replay_fmp_stack_mono >> goal_assum drule >> simp[])
  >- (rpt strip_tac >>
      rename1 `is_terminator i.inst_opcode` >>
      `i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
      drule_all inl_replay_src_fmp_step >> strip_tac >>
      drule inl_replay_enter_fields >> strip_tac >> simp[] >>
      irule inl_replay_fmp_stack_mono >> goal_assum drule >> simp[])
  >- (rpt strip_tac >> drule inl_replay_enter_fields >>
      gvs[setup_callee_def, AllCaseEqs(), inl_replay_fmp_stack_def]) >>
  rpt strip_tac >>
  rename1 `step_inst _ C i s = IntRet ret _` >>
  drule_all inl_replay_src_opcode >> strip_tac >>
  `i.inst_opcode = RET` by
    (drule step_inst_IntRet_opcode >> fs[is_raw_return_opcode_def, pre_fmp_opcode_def]) >>
  `ret.iret_adopt_fmp = NONE` by
    (qpat_x_assum `step_inst _ _ _ _ = IntRet _ _` mp_tac >>
     simp[Once step_inst_def, Once step_inst_base_def] >>
     Cases_on `eval_operands i.inst_operands s` >> simp[] >>
     rename1 `eval_operands _ _ = SOME vals` >> Cases_on `vals` >> simp[] >>
     strip_tac >> gvs[]) >>
  drule_then (fn th => once_rewrite_tac[th]) ld_bind_outputs_vars_only >>
  fs[adopt_return_fmp_def, merge_callee_state_def, inl_replay_fmp_stack_def]
QED
