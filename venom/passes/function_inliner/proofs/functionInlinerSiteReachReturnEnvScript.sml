Theory functionInlinerSiteReachReturnEnv
Ancestors
  ptrDiscipline contextCodegenRel venomExecProofs venomInstProofs1
  venomExecSemantics venomState venomInst list

Definition inl_reach_return_env_def:
  inl_reach_return_env s =
    (s.vs_initial_fmp, s.vs_call_ctx, s.vs_tx_ctx, s.vs_block_ctx,
     s.vs_data_section, s.vs_labels, s.vs_code, s.vs_prev_hashes)
End

Theorem return_env_entry[local]:
  enters_block fn s t ==> inl_reach_return_env t = inl_reach_return_env s
Proof
  rw[enters_block_def] >> drule eval_phis_only_updates_vs_vars >>
  disch_then (fn th => PURE_ONCE_REWRITE_TAC[th]) >> simp[inl_reach_return_env_def]
QED

Theorem return_env_step[local]:
  inst.inst_opcode <> INVOKE /\ step_inst fuel C inst s = OK t ==>
  inl_reach_return_env t = inl_reach_return_env s
Proof
  strip_tac >> gvs[step_inst_non_invoke] >> Cases_on `is_terminator inst.inst_opcode`
  >- (drule_all step_inst_base_ok_terminator_jump >> strip_tac >>
      gvs[step_inst_base_opcode_eqs, AllCaseEqs(), jump_to_def, inl_reach_return_env_def]) >>
  drule_all step_inst_base_preserves_all >> simp[inl_reach_return_env_def]
QED

Theorem return_env_setup[local]:
  setup_callee fn args s = SOME cs ==> inl_reach_return_env cs = inl_reach_return_env s
Proof
  rw[setup_callee_def, AllCaseEqs(), inl_reach_return_env_def] >> gvs[]
QED

Theorem return_env_bind[local]:
  bind_outputs outs vals (adopt_return_fmp ret (merge_callee_state caller callee)) = SOME post ==>
  inl_reach_return_env post = inl_reach_return_env caller
Proof
  strip_tac >> qspec_then `inl_reach_return_env` mp_tac bind_outputs_preserves >>
  simp[inl_reach_return_env_def, update_var_def] >> disch_then drule >>
  Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]
QED

Theorem inl_reach_return_env_invariant:
  !vs C stk PG G tn fn inst s.
    frame_reachable vs C stk PG G tn fn inst s ==>
    inl_reach_return_env s = inl_reach_return_env vs /\
    EVERY (\cf. inl_reach_return_env cf.cf_state = inl_reach_return_env vs) stk
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac
  >- (rpt strip_tac >> drule return_env_entry >> simp[inl_reach_return_env_def])
  >- (rpt strip_tac >> drule_all return_env_step >>
      simp[inl_reach_return_env_def])
  >- (rpt strip_tac >> `inst.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
      drule_all return_env_step >> drule return_env_entry >> simp[])
  >- (rpt strip_tac >> drule return_env_setup >> drule return_env_entry >> simp[]) >>
  rpt strip_tac >> drule return_env_bind >> fs[] >> simp[inl_reach_return_env_def]
QED
