Theory functionInlinerSiteReachReturnSelect
Ancestors
  functionInlinerSiteReachCalls functionInlinerSiteReachSync
  functionInlinerSiteRun functionInlinerSiteGuard functionInlinerSiteRel
  o1LowerDloadOccurrence ptrDisciplineCallCtx o1LowerDloadJointRelation
  finite_map pred_set list arithmetic venomExecSemantics venomState

(* Expose the fields of the exact restored caller selected by the RET replay. *)
Theorem inl_reach_retained_return_select:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ o1_run_state_ok vs /\
  inliner_guarded_access lo C vs /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  MEM s.rc_fn (reachable_ctx C).ctx_functions /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\ w.rw_coframes = [] /\
  wf_function t.rc_fn /\
  inl_reach_return_snapshot vs C C' lo D site s t w tf tstk cf stk ofr U f fs a suspended dyn /\
  t.rc_inst.inst_opcode = RET /\ step_inst fuel C' t.rc_inst t.rc_state = IntRet ret te /\
  bind_outputs tf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state tf.cf_state te)) = SOME tp /\
  active_inst tf.cf_fn ti (tp with vs_inst_idx := SUC tf.cf_state.vs_inst_idx) ==>
  ?i sp w'.
  inl_reach_aligned vs C C' lo D site (inl_reach_return_cursor s cf stk i sp) (inl_reach_return_cursor t tf tstk ti tp) w' /\
    w'.rw_occ_stack = U /\ w'.rw_suspended = suspended /\ w'.rw_coframes = fs /\
    w'.rw_owner = ofr.of_owner /\ w'.rw_occ_params = ofr.of_params /\
    w'.rw_sites = DRESTRICT w.rw_sites {id | FST id <> w.rw_owner} /\ w'.rw_dyn = dyn /\
    w'.rw_activation.ia_fn = a.ia_fn /\ w'.rw_activation.ia_entry = a.ia_entry /\
    (inl_reach_return_cursor s cf stk i sp).rc_stack = stk /\ (inl_reach_return_cursor s cf stk i sp).rc_params = cf.cf_params /\
    (inl_reach_return_cursor s cf stk i sp).rc_state.vs_params = cf.cf_state.vs_params /\
    (inl_reach_return_cursor t tf tstk ti tp).rc_stack = tstk /\ (inl_reach_return_cursor t tf tstk ti tp).rc_params = tf.cf_params /\
    (inl_reach_return_cursor t tf tstk ti tp).rc_state.vs_params = tf.cf_state.vs_params /\
    (inl_reach_return_cursor t tf tstk ti tp).rc_state.vs_fmp = tf.cf_state.vs_fmp
Proof
  simp[LET_THM] >>
  disch_then (strip_assume_tac o MATCH_MP inl_reach_retained_return_exact) >>
  qexistsl_tac [`i`, `sp`,
    `inl_reach_return_witness w cf sp ti tp ofr U f fs a suspended dyn`] >>
  simp[inl_reach_return_witness_def, inl_reach_return_cursor_def, LET_THM]
QED
