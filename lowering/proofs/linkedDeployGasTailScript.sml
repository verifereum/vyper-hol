(* Shape-independent replay of a constructor's final gas charge. *)
Theory linkedDeployGasTail
Ancestors
  deployFrameReplay e2eDeployFrame frameRunRaises frameGas frameStep
  vfmRunCall vfmExecution vfmState vfmContext vfmRunFrame vfmDecreasesGas
  frameOutcome codegenCorrectness e2eComposition passSimulationDefs arithmetic list pair

Theorem frame_gas_reserve_excludes_raise[local]:
  wf_state sh /\ (!a. (FST (HD sh.contexts)).msgParams.outputTo <> Code a) /\
  (!s op r s'. frame_inst_at sh s op /\ step_inst op s = (r,s') /\
     LENGTH s'.contexts = LENGTH s.contexts ==> r <> INR (SOME OutOfGas)) ==>
  ~frame_raises sh OutOfGas
Proof
  strip_tac >> strip_tac >>
  `?op. frame_inst_raises sh OutOfGas op` by
    (mp_tac (Q.INST [`es` |-> `sh`, `exc` |-> `OutOfGas`]
       frame_raises_inst_raises) >> simp[]) >>
  gvs[frame_inst_raises_def] >>
  `LENGTH s.contexts = LENGTH sh.contexts` by fs[frame_inst_at_step] >>
  first_x_assum drule >> simp[]
QED

Theorem frame_halt_outcome_return_data[local]:
  wf_state sh /\ run_frame sh = SOME (INR NONE,pre) /\
  pre.contexts = (c,rb)::older /\ run_call sh = SOME (r,ghost) /\
  frame_outcome sh r ghost exc out lgs ==>
  exc = NONE /\ out = c.returnData
Proof
  rw[frame_outcome_def] >> Cases_on `rest` >> gvs[] >>
  `~vfm_abort NONE` by simp[vfm_abort_def] >>
  drule_all run_frame_length >> simp[] >> strip_tac >>
  drule_all run_frame_call >>
  simp[handle_exception_def, bind_def, ignore_bind_def, return_def,
       get_num_contexts_def, reraise_def] >> strip_tac >> gvs[]
QED

Theorem deploy_replay_out_of_gas_boundary[local]:
  depth_replay_rel d (Code target) es sh /\ LENGTH es.contexts = SUC d /\
  run_frame sh = SOME (INR err,pre) /\ ~frame_raises sh OutOfGas /\
  frame_raises es OutOfGas ==>
  err = NONE /\
  ?mid. depth_replay_rel d (Code target) mid pre /\
        LENGTH mid.contexts = SUC d /\
        FST (handle_create NONE mid : unit execution_result) = INR (SOME OutOfGas)
Proof
  strip_tac >>
  `err <> SOME OutOfGas` by (strip_tac >> gvs[frame_raises_def]) >>
  drule_all depth_replay_run_frame >>
  gvs[frame_raises_def] >> strip_tac >> gvs[] >>
  Cases_on `err` >> gvs[]
  >- metis_tac[FST] >>
  `mid.contexts <> []` by (strip_tac >> gvs[]) >>
  `handle_create (SOME x) mid = (INR (SOME x),mid) : unit execution_result` by
    simp[vfmHandleStepTheory.handle_create_reraises_when_some, reraise_def] >>
  gvs[]
QED

Theorem deploy_replay_deposit_bound[local]:
  depth_replay_rel d (Code target) mid pre /\ LENGTH mid.contexts = SUC d /\
  FST (handle_create NONE mid : unit execution_result) = INR (SOME OutOfGas) /\
  code_deposit_cost * max_code_size <= frame_gas_left pre ==>
  ?c rb older. pre.contexts = (c,rb)::older /\ max_code_size < LENGTH c.returnData
Proof
  strip_tac >> Cases_on `mid.contexts` >> gvs[] >> PairCases_on `h` >>
  gvs[depth_replay_rel_def, depth_output_to_def, context_at_depth_def,
      shadow_depth_def, shadow_depth_contexts_def, frame_gas_left_def] >>
  `0 < code_deposit_cost * max_code_size` by EVAL_TAC >>
  `h0.gasUsed + code_deposit_cost * max_code_size <= h0.msgParams.gasLimit` by
    decide_tac >>
  metis_tac[deploy_handle_create_out_of_gas]
QED

Theorem deploy_frame_gas_tail_bounded_output:
  es.contexts = (ctxt,rb)::rest /\ ctxt.msgParams.outputTo = Code target /\
  wf_state es /\
  (!s op r s'. frame_inst_at (shadow_head es) s op /\ step_inst op s = (r,s') /\
     LENGTH s'.contexts = LENGTH s.contexts ==>
     r <> INR (SOME OutOfGas) /\
     code_deposit_cost * max_code_size <= frame_gas_left s') /\
  run_call (shadow_head es) = SOME (r,ghost) /\
  frame_outcome (shadow_head es) r ghost exc out lgs /\
  (exc = NONE ==> LENGTH out <= max_len) ==>
  ?r es'. run_call es = SOME (r,es') /\
    (frame_raises es OutOfGas ==> max_code_size < max_len)
Proof
  strip_tac >>
  `?result final. run_call es = SOME (result,final)` by
    (Cases_on `run_call_tr (SUC (LENGTH rest)) (step es)` >> simp[run_call_eq_tr]) >>
  qexistsl_tac [`result`,`final`] >> simp[] >> strip_tac >>
  qabbrev_tac `sh = shadow_head es` >>
  `wf_state sh` by simp[Abbr `sh`, shadow_head_wf_state] >>
  `!a. (FST (HD sh.contexts)).msgParams.outputTo <> Code a` by
    (drule shadow_head_contexts >> simp[Abbr `sh`] >> disch_then (fn th => simp[th])) >>
  `~frame_raises sh OutOfGas` by
    (irule frame_gas_reserve_excludes_raise >> simp[] >> metis_tac[]) >>
  `depth_replay_rel (LENGTH rest) (Code target) es sh /\
   LENGTH es.contexts = SUC (LENGTH rest)` by
    simp[Abbr `sh`, shadow_head_def, depth_replay_rel_def, depth_output_to_def,
         context_at_depth_def] >>
  `?err pre. run_frame sh = SOME (INR err,pre)` by simp[run_frame_terminates] >>
  drule_all deploy_replay_out_of_gas_boundary >> strip_tac >>
  qpat_x_assum `err = NONE` SUBST_ALL_TAC >>
  `code_deposit_cost * max_code_size <= frame_gas_left pre` by
    (drule_all run_frame_halt_at_inst >> strip_tac >> metis_tac[]) >>
  drule_all deploy_replay_deposit_bound >> strip_tac >>
  drule_all frame_halt_outcome_return_data >> strip_tac >> gvs[] >> decide_tac
QED

Theorem venom_frame_bounded_output:
  terminates u /\
  (!p. u = Halt p ==> LENGTH p.vs_returndata <= max_len) /\
  (?r ghost. run_call es = SOME (r,ghost) /\
     (frame_resource_starved es r ghost \/ venom_frame_rel es r ghost u)) ==>
  ?r ghost exc out lgs. run_call es = SOME (r,ghost) /\
    frame_outcome es r ghost exc out lgs /\
    (exc = NONE ==> LENGTH out <= max_len)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac
      (qx_choosel_then [`r`,`ghost`]
        (CONJUNCTS_THEN2 assume_tac (DISJ_CASES_THEN assume_tac)))))
  >- (gvs[frame_resource_starved_def] >>
      goal_assum (drule_at Any) >> simp[]) >>
  namedCases_on `u` ["running","post","abort post","ret post","err"] >>
  fs[terminates_def]
  >- fs[venom_frame_rel_def]
  >- (gvs[venom_frame_rel_def] >>
      qexistsl_tac [`NONE`,`post.vs_returndata`,`post.vs_logs`] >> simp[])
  >- (drule venom_frame_rel_abort_failure >>
      disch_then (qx_choosel_then [`exc`,`out`,`lgs`] assume_tac) >>
      qexistsl_tac [`SOME exc`,`out`,`lgs`] >> simp[]) >>
  fs[venom_frame_rel_def]
QED
