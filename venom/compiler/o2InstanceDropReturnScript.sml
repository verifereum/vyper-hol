Theory o2InstanceDropReturn
Ancestors
  o2InstanceDropReturnFixture o2TransportDropStutterTrial o2TransportDropTrial
  o2FramePullbackTrial ptrDiscipline decodeAbortDefs contextCodegenRel
  venomState venomInst venomExecSemantics finite_map list

val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
val () = computeLib.add_funs [active_inst_def, lookup_block_def, FIND_thm];

Triviality drop_ret_bogus_active_pop:
  active_inst trial_callee trial_return trial_in_callee /\
  trial_return_guard FEMPTY entry_taint trial_callee trial_return trial_in_callee /\
  active_inst drop_ret_bogus_saved.cf_fn trial_stop
    (trial_initial with vs_inst_idx := SUC drop_ret_bogus_saved.cf_state.vs_inst_idx)
Proof
  `~in_decode_abort_prefix trial_callee trial_in_callee` by
    (simp[in_decode_abort_prefix_def] >>
     EVAL_TAC >> simp[decode_abort_prefix_at_def, pure_decode_run_def, decode_fault_at_def,
       pure_decode_opcode_def, operand_only_opcode_def]) >>
  simp[trial_return_guard_def, decode_stop_def] >> EVAL_TAC >> simp[]
QED

(* The pull-back relation holds at the callee's RET with the bogus target
   frame on the stack: drop_trial_pair sees only the frames' states. *)
Theorem drop_ret_bogus_before_pop:
  !D. pullback_at trial_return_guard trial_initial (trial_context T)
    (drop_trial_pair trial_initial (trial_context T) (trial_context F) 0 D)
    [drop_ret_bogus_saved] [NONE] FEMPTY entry_taint trial_callee trial_return trial_in_callee
Proof
  `drop_ret_bogus_saved.cf_state = (trial_saved F).cf_state` by
    simp[drop_ret_bogus_saved_def, trial_saved_def] >>
  simp[pullback_at_def, drop_trial_pair_def] >>
  mp_tac trial_drop_ret_pullback >> simp[pullback_at_def, drop_trial_pair_def]
QED

(* After the return pops that frame, the relation fails: the resumed target
   function is not in the target context. *)
Theorem drop_ret_bogus_return_fails:
  !D. ~pullback_return_case trial_return_guard (trial_context F)
    (pullback_at trial_return_guard trial_initial (trial_context T)
      (drop_trial_pair trial_initial (trial_context T) (trial_context F) 0 D))
Proof
  gen_tac >> simp[pullback_return_case_def] >>
  qexistsl_tac [`drop_ret_bogus_saved`, `[]`, `[NONE]`, `FEMPTY`, `entry_taint`, `trial_callee`,
    `trial_return`, `trial_in_callee`, `trial_ret`, `trial_in_callee`, `trial_initial`,
    `trial_stop`, `0`] >>
  simp[drop_ret_bogus_before_pop, trial_drop_resume_eval, drop_ret_bogus_active_pop] >>
  simp[drop_ret_bogus_saved_def, trial_saved_def, pullback_at_def, drop_trial_pair_def,
       trial_drop_resume_eval] >>
  EVAL_TAC >> simp[]
QED
