Theory functionInlinerSiteReplayAdvanceCallOrigin
Ancestors
  o1LowerDloadOccurrence o1LowerDloadJointRestore functionInlinerSiteReplayReturnFrames
  frameExecutionPrefix ptrDiscipline venomExecSemantics venomInstProofs venomState list

(* Each current parameter vector and its two provenance vectors come from
   the same actual call.  Record this also for each saved caller, so a return
   can expose its original call without choosing another occurrence history. *)
Definition inl_advance_call_origin_def:
  (inl_advance_call_origin args PG HP [] U <=> U = []) /\
  (inl_advance_call_origin args PG HP (cf::stk) U <=>
     ?u Us nm ops. U = u::Us /\
       active_inst cf.cf_fn cf.cf_inst cf.cf_state /\
       cf.cf_inst.inst_opcode = INVOKE /\
       decode_invoke cf.cf_inst = SOME (nm,ops) /\
       eval_operands ops cf.cf_state = SOME args /\
       PG = MAP (op_prov cf.cf_prov) ops /\
       HP = MAP (op_prov u.of_prov) ops /\
       inl_advance_call_origin cf.cf_state.vs_params cf.cf_params u.of_params stk Us)
End

Triviality inl_advance_return_params:
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state caller callee)) = SOME p ==>
  p.vs_params = caller.vs_params
Proof
  strip_tac >> drule_then (fn th => once_rewrite_tac[th]) ld_bind_outputs_vars_only >>
  Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]
QED

Theorem inl_advance_occ_call_origin:
  !vs C stk PG G tn fn i s n a U B HP H.
    occ_frame_reachable vs C stk PG G tn fn i s n a U B HP H ==>
    inl_advance_call_origin s.vs_params PG HP stk U
Proof
  ho_match_mp_tac occ_frame_reachable_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- simp[inl_advance_call_origin_def]
  >- (simp[] >> metis_tac[step_preserves_params])
  >- metis_tac[inl_replay_enter_fields, inl_replay_term_fields]
  >- (rename1 `enters_block _ cs entered` >>
      `entered.vs_params = args` by
       (drule inl_replay_enter_fields >> gvs[setup_callee_def, AllCaseEqs()]) >>
      simp[inl_advance_call_origin_def] >> metis_tac[]) >>
  drule inl_advance_return_params >> simp[] >>
  fs[inl_advance_call_origin_def]
QED

Theorem inl_advance_saved_call_reachable:
  !vs C stk PG G tn fn i s. frame_reachable vs C stk PG G tn fn i s ==>
  !pre cf post. stk = pre ++ cf::post ==>
    ?old. frame_reachable vs C post cf.cf_params cf.cf_prov old cf.cf_fn cf.cf_inst cf.cf_state /\
          old.t_var = cf.cf_tvar
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  TRY (first_x_assum (qspecl_then [`pre`, `cf`, `post`] mp_tac) >> simp[] >> NO_TAC) >>
  TRY (first_x_assum (qspecl_then [`f::pre`, `cf`, `post`] mp_tac) >> simp[] >> NO_TAC) >>
  Cases_on `pre` >> gvs[] >> metis_tac[]
QED
