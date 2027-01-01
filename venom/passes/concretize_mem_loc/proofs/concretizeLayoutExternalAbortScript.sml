Theory concretizeLayoutExternalAbort
Ancestors concretizeLayoutCutSafe concretizeLayoutPhaseAbort concretizeLayoutExternalCall
  concretizeLayoutExternalCreate concretizeLayoutLocalTerminals
  frameRelocationValues venomExecSemantics venomState ptrDiscipline list
  concretizeLayoutPhaseOrigin frameJointTrace frameJointTransition frameOriginReachable
  frameOriginHistory frameResolvedTrace frameRelocationReachableSupport
  frameRelocationLocal frameRelocationEnvironment
  o1SafeUptoOf concretizePtrRow

Theorem concretize_external_abort_complete:
  o1_fn_shape_at ShapeO2 C fn /\ fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  taint_ok fn tn inst s /\
  (!u. FLOOKUP rv u <> NONE ==> u IN fn_pv P fn) /\
  variable_domains s t /\ s.vs_labels = t.vs_labels /\
  (s.vs_outcomes = [] <=> t.vs_outcomes = []) /\
  s.vs_call_ctx.cc_static = t.vs_call_ctx.cc_static /\
  local_rel (\u. F) (guarded_ptr (retpc_var fn) L rv)
    (guarded_bytes (retpc_var fn) rv tn) R Obs s t /\
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  step_inst_base inst s = Abort a post ==>
  ?tpost. step_inst_base inst t = Abort a tpost /\
    dead_result_rel D (Abort a post) (Abort a tpost)
Proof
  strip_tac >>
  `!op. eval_operand op s = NONE <=> eval_operand op t = NONE` by
    (gen_tac >> irule operand_domain_agreement >> simp[]) >>
  `IS_SOME (eval_operands inst.inst_operands s) <=>
   IS_SOME (eval_operands inst.inst_operands t)` by
    (irule eval_operands_domain_agreement >> simp[]) >>
  qpat_x_assum `MEM inst.inst_opcode _` mp_tac >>
  pure_rewrite_tac[MEM] >> strip_tac >>
  qpat_x_assum `step_inst_base inst s = Abort a post` mp_tac >>
  pure_once_rewrite_tac[step_inst_base_def] >>
  asm_rewrite_tac[venomInstTheory.opcode_case_def] >>
  simp[AllCaseEqs(), exec_create_abort_iff, exec_ext_call_abort_iff,
       exec_delegatecall_abort_iff,
       Excl "consume_create_outcome_eq"] >>
  rpt strip_tac >> gvs[]
  >- (`eval_operand val_op s = eval_operand val_op t` by
        (drule_at (Pat `local_rel _ _ _ _ _ _ _`)
           (GEN_ALL (SRULE [] (Q.INST [`vals` |-> `[val_op]`]
             (SPEC_ALL ext_call_scalar_agreement)))) >>
         disch_then assume_tac >> first_x_assum irule >> simp[] >>
         (conj_tac >- (qexists_tac `P` >> simp[])) >>
         (conj_tac >- (qexists_tac `C` >> simp[])) >>
         goal_assum (drule_at (Pat `_ .inst_operands = _`)) >> simp[]) >>
      qexists_tac `halt_state (set_returndata [] t)` >>
      simp[dead_result_rel_def] >>
      metis_tac[optionTheory.option_nchotomy, optionTheory.NOT_NONE_SOME])
  >> FIRST
  [qpat_assum `t.vs_outcomes = []` kall_tac >>
      qexists_tac `halt_state (set_returndata [] t)` >>
      simp[dead_result_rel_def] >>
      fs[eval_operands_IS_SOME_EVERY, optionTheory.IS_SOME_EXISTS] >>
      metis_tac[],
   qpat_assum `t.vs_call_ctx.cc_static` kall_tac >>
      qexists_tac `halt_state (set_returndata [] t)` >>
      simp[dead_result_rel_def, eval_operands_def],
   gvs[eval_operands_def] >>
  (`eval_operand sz_op s = eval_operand sz_op t` by
     (drule_at (Pat `local_rel _ _ _ _ _ _ _`) create_scalar_agreement >>
      disch_then assume_tac >> first_x_assum irule >> simp[] >>
      (conj_tac >- (qexists_tac `P` >> simp[])) >>
      (conj_tac >- (qexists_tac `C` >> simp[])) >>
      goal_assum (drule_at (Pat `_ .inst_operands = _`)) >> simp[]) >>
   qexists_tac `halt_state (set_returndata [] t)` >>
   simp[dead_result_rel_def] >>
   metis_tac[optionTheory.option_nchotomy, optionTheory.NOT_NONE_SOME])]
QED

Theorem layout_external_abort_step:
  layout_cut_safe D lo ncut vs0 C q /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  ~g.lop_pending /\ layout_ordinary_entry D lo vs0 C C' q0 es qs q g s t /\
  g.lop_config = JointConfig stk PG G tn fn inst s oms om hs h /\
  g.lop_ids = birth::ids /\ g.lop_anns = (rp,rv)::anns /\
  o1_fn_shape_at ShapeO2 C fn /\ fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  step_inst_base inst s = Abort a post ==>
  ?tpost. step_inst_base inst t = Abort a tpost /\
    dead_result_rel D (Abort a post) (Abort a tpost) /\
    layout_scoped_outcome D Ret Entry (INL g) (INL g)
      (Abort a post) (Abort a tpost)
Proof
  strip_tac >>
  `layout_ordinary_trace vs0 C q0 es qs q g s /\
   layout_ordinary_state D lo C' q0 es qs g s t` by
    fs[layout_ordinary_entry_def] >>
  `joint_config_reachable vs0 C g.lop_config` by
    (fs[layout_ordinary_trace_def] >>
     drule joint_trace_prefix_reachable >> pure_rewrite_tac[EVERY_EL] >>
     disch_then (qspec_then `g.lop_cursor` mp_tac) >> simp[]) >>
  `frame_reachable F vs0 C stk PG G tn fn inst s` by
    (gvs[joint_config_reachable_def] >>
     metis_tac[joint_origin_history_erasure, origin_frame_erasure]) >>
  `resolved_config_ok g.lop_config g.lop_ids g.lop_anns` by
    fs[layout_ordinary_trace_def] >>
  `gas_cut ncut vs0 s /\ ptr_discipline_upto F lo ncut C vs0` by
    (drule_all layout_ordinary_entry_cut >> simp[]) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     gvs[listTheory.MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def] >> metis_tac[]) >>
  imp_res_tac ptr_discipline_upto_implies_of >>
  imp_res_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] ptr_discipline_upto_of_mono)
    (Q.GENL [`P`,`fn`] fn_ptr_ok_concretize_ptr_ok)) >>
  `taint_ok fn tn inst s` by metis_tac[ptr_discipline_upto_at] >>
  `!u. FLOOKUP rv u <> NONE ==> u IN fn_pv P fn` by
    (qpat_x_assum `resolved_config_ok _ _ _` mp_tac >>
     asm_rewrite_tac[] >> strip_tac >> drule resolved_config_current >>
     simp[] >> strip_tac >>
     rpt strip_tac >> irule reachable_resolved_support >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> metis_tac[]) >>
  qpat_x_assum `layout_ordinary_state _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[layout_ordinary_state_def] >> strip_tac >> gvs[] >> fs[ETA_AX] >>
  `variable_domains s t /\ s.vs_labels = t.vs_labels /\
   s.vs_call_ctx.cc_static = t.vs_call_ctx.cc_static` by
    (fs[relocation_env_def] >> metis_tac[local_rel_domains]) >>
  `s.vs_outcomes = t.vs_outcomes` by
    fs[concretizeLayoutSupplementTheory.concretize_supplement_def] >>
  drule_at (Pat `local_rel _ _ _ _ _ _ _`) concretize_external_abort_complete >>
  disch_then (drule_at (Pat `step_inst_base _ _ = _`)) >>
  simp[] >> strip_tac >>
  metis_tac[layout_scoped_abort_embedding]
QED
