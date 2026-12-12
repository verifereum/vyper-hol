Theory functionInlinerSiteFitRetainedParams
Ancestors
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteRun functionInlinerSiteStep
  lowerDloadNormalDispatch lowerDloadPtrParameters o1LowerDloadOccurrence contextActiveInstProps
  contextCodegenRel allocaFrontierBound o1PassContract
  venomWf venomInst venomExecSemantics pred_set list

(* With no spliced source caller, parameters are read from the paired
   activation's parameter list or its own opaque return-PC token. *)
Theorem inl_fit_retained_param_effect:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f [] a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ wf_function fn /\ inst_wf i /\
  active_inst fn i s /\ is_param_opcode i.inst_opcode /\
  pre_fmp_opcode i.inst_opcode /\ step_inst_base i s = OK post ==>
  a.ia_inst = i /\ inl_effect_outputs f [] i a.ia_inst /\
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f [] HP PG i
    (OK post) (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `i.inst_opcode = PARAM \/ i.inst_opcode = RETPC_PARAM` by
    (Cases_on `i.inst_opcode` >> fs[is_param_opcode_def, fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
  `?idx v. i.inst_operands = [Lit idx] /\ i.inst_outputs = [v]` by
    (irule ld_normal_parameter_shape >> fs[]) >>
  qhdtm_x_assum `inl_site_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `a.ia_inst = i` by
    (irule inl_site_replay_retained_code >> simp[] >>
     qexistsl_tac [`C`,`C'`,`f`,`id`,`ist`,`ist'`,`site`,`vs`] >> simp[]) >>
  `f.if_var = I` by fs[inl_site_frame_position_def] >>
  `inl_effect_outputs f [] i a.ia_inst` by simp[inl_effect_outputs_def, INJ_I] >>
  `i.inst_opcode = RETPC_PARAM ==> retpc_var f.if_fn v` by
    (strip_tac >> irule dload_parameter_retpc_output >>
     qexists_tac `i` >> simp[] >> metis_tac[active_inst_mem_fn_insts]) >>
  simp[] >> irule inl_retained_param_step >> simp[] >> metis_tac[]
QED
