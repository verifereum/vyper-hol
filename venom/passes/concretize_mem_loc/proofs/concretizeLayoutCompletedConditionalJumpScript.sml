Theory concretizeLayoutCompletedConditionalJump
Ancestors concretizeLayoutCutSafe concretizeLayoutCompletedJump concretizeLayoutEntryFlags
  concretizeLayoutLocalConditionalJump concretizeLayoutPhaseOrigin
  frameJointTrace frameJointTransition frameOriginHistory frameOriginReachable
  frameRelocationLocal frameRelocationEnvironment ptrDiscipline
  venomExecSemantics venomState venomInst list

Theorem layout_completed_conditional_jump:
  ~a.lop_pending /\
  layout_ordinary_entry D lo vs0 C C' q0 es qs q a s t /\
  a.lop_config = JointConfig stk PG G tn fn inst s oms om hs h /\
  vs0.vs_allocas = FEMPTY /\ ~vs0.vs_halted /\ layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C q /\
  EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  o1_fn_shape_at ShapeO2 C fn /\ fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  get_instruction a.lop_origin.lbo_source s.vs_inst_idx = SOME inst /\
  get_instruction a.lop_origin.lbo_target t.vs_inst_idx = SOME inst /\
  MEM inst.inst_opcode [JNZ; DJMP] /\
  step_inst_base inst s = OK post ==>
  ?tpost. layout_completed_jump D lo vs0 C C' q0 es qs q a inst inst s t post tpost
Proof
  strip_tac >>
  `gas_cut ncut vs0 s /\ ptr_discipline_upto_of F fn_concretize_ptr_ok lo ncut C vs0` by
    (drule_all layout_ordinary_entry_cut >> simp[]) >>
  drule_all layout_ordinary_entry_nonhalting >> strip_tac >>
  `layout_ordinary_trace vs0 C q0 es qs q a s /\
   layout_ordinary_state D lo C' q0 es qs a s t` by
    fs[layout_ordinary_entry_def] >>
  qpat_x_assum `layout_ordinary_state _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[layout_ordinary_state_def, layout_phase_normalize_def] >> strip_tac >>
  qpat_x_assum `layout_ordinary_trace _ _ _ _ _ _ _ _` mp_tac >>
  simp[layout_ordinary_trace_def] >> strip_tac >>
  `frame_reachable F vs0 C stk PG G tn fn inst s` by
    (drule joint_trace_prefix_reachable >> rewrite_tac[EVERY_EL] >>
     disch_then (qspec_then `a.lop_cursor` mp_tac) >>
     simp[joint_config_reachable_def] >> strip_tac >>
     drule joint_origin_history_erasure >> strip_tac >>
     drule origin_frame_erasure >> simp[]) >>
  `!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
    (rpt strip_tac >> drule_all conditional_jump_operands >> simp[]) >>
  `s.vs_labels = t.vs_labels` by fs[relocation_env_def] >>
  `?lbl. post = jump_to lbl s /\ step_inst_base inst t = OK (jump_to lbl t)` by
    (irule passSharedTransferTheory.step_inst_base_jump_ok_transfer >>
     fs[MEM] >> metis_tac[]) >>
  `is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    gvs[MEM, venomInstTheory.is_terminator_def] >>
  qexists `jump_to lbl t` >>
  simp[layout_completed_jump_def, jump_to_def] >>
  qexists `lbl` >> simp[]
QED

val _ = export_theory();
