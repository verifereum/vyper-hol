Theory concretizeLayoutPhaseAffine
Ancestors concretizeLayoutCutSafe concretizeLayoutPhaseOrigin concretizeLayoutPhaseSuccess
  concretizeLayoutLocalAffine concretizeLayoutSupplement concretizeLayoutReaderContext
  frameRelocationScalarSteps frameResolvedOrigins frameOriginUpdates frameResolvedTrace
  venomExecSemantics venomState venomInst ptrDiscipline list
  frameJointTrace frameJointTransition frameOriginHistory frameOriginReachable
  concretizePtrParamSupport concretizeAnalysisAffine
  concretizePtrRow

Theorem layout_affine_trace_step:
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe D lo ncut vs0 C q /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  ~g.lop_pending /\ layout_ordinary_entry D lo vs0 C C' q0 es qs q g s t /\
  g.lop_config = JointConfig stk PG G tn fn inst s oms om hs h /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  g.lop_ids = birth::ids /\ g.lop_anns = (rp,rv)::anns /\
  g.lop_cursor < LENGTH es /\
  EL g.lop_cursor es = SOME (OriginOrdinary fuel post) /\
  (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\ inst.inst_outputs = [v] /\
  o1_fn_shape_at ShapeO2 C fn /\ fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  get_instruction g.lop_origin.lbo_source s.vs_inst_idx = SOME inst /\
  step_inst_base inst s = OK post ==>
  ?k tpost. step_inst_base inst t = OK tpost /\ k.lop_pending /\
    k.lop_cursor = SUC g.lop_cursor /\
    k.lop_origin = g.lop_origin /\ k.lop_ids = g.lop_ids /\
    k.lop_config = EL (SUC g.lop_cursor) (q0::qs) /\
    resolved_annotation_update g.lop_config (EL g.lop_cursor es)
      g.lop_ids g.lop_anns k.lop_anns /\
    layout_phase_ok_abort D lo vs0 C C' q0 es qs q
      (INL g) (INL k) (OK post) (OK tpost)
Proof
  strip_tac >>
  `layout_ordinary_trace vs0 C q0 es qs q g s /\
   layout_ordinary_state D lo C' q0 es qs g s t` by
    fs[layout_ordinary_entry_def] >>
  `joint_trace vs0 C q0 es qs q /\
   EL g.lop_cursor (q0::qs) = g.lop_config /\
   resolved_config_ok g.lop_config g.lop_ids g.lop_anns` by
    fs[layout_ordinary_trace_def] >>
  `joint_config_reachable vs0 C g.lop_config` by
    (fs[layout_ordinary_trace_def] >>
     `LENGTH es = LENGTH qs` by metis_tac[joint_trace_def, joint_chain_length] >>
     drule joint_trace_prefix_reachable >> pure_rewrite_tac[EVERY_EL] >>
     disch_then (qspec_then `g.lop_cursor` mp_tac) >> simp[]) >>
  `frame_reachable F vs0 C stk PG G tn fn inst s` by
    (gvs[joint_config_reachable_def] >>
     metis_tac[joint_origin_history_erasure, origin_frame_erasure]) >>
  imp_res_tac (MATCH_MP listTheory.EVERY_MONOTONIC (Q.GEN `fn` fn_ptr_ok_concretize_ptr_ok)) >>
  imp_res_tac fn_ptr_ok_concretize_ptr_ok >>
  `!u p. FLOOKUP om u = SOME p ==> u IN fn_pv P fn` by
    (drule_all ptr_frame_current_static >> strip_tac >>
     `origin_erase om = G` by
       (qpat_x_assum `resolved_config_ok _ _ _` mp_tac >> simp[] >>
        disch_then (mp_tac o MATCH_MP resolved_config_current) >>
        simp[resolved_frame_ok_def]) >>
     gvs[] >> qpat_x_assum `ptr_static_support _ _ _` mp_tac >>
     simp[ptr_static_support_def, frameOriginUpdatesTheory.origin_erase_lookup] >>
     metis_tac[]) >>
  qpat_x_assum `layout_ordinary_state _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[layout_ordinary_state_def] >> strip_tac >> gvs[] >> fs[ETA_AX] >>
  drule_at (Pat `local_rel _ _ _ _ _ _ _`)
    (REWRITE_RULE[GSYM concretize_local_obs_def, ETA_AX]
      (Q.INST [`D` |-> `<| d_stor := K (K UNIV); d_trans := K (K UNIV);
        d_imm := K UNIV; d_ret := K {} |>`]
        (SPEC_ALL concretize_affine_local_complete))) >>
  disch_then (drule_at (Pat `joint_trace _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `resolved_config_ok _ _ _`)) >>
  disch_then (drule_at (Pat `layout_cut_safe _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `relocation_taint_le _ _ _`)) >>
  disch_then (drule_at (Pat `fn_ptr_ok _ _`)) >> simp[] >> strip_tac >>
  `scalar_binary_opcode inst.inst_opcode` by simp[scalar_binary_opcode_def] >>
  `?z. post = update_var v z s` by
    (drule_all scalar_binary_dispatch >> strip_tac >>
     `exec_pure2 f inst s = OK post` by metis_tac[] >>
     gvs[exec_pure2_def, AllCaseEqs()] >> metis_tac[]) >>
  `?w. tpost = update_var v w t` by
    (drule scalar_binary_dispatch >> strip_tac >>
     `exec_pure2 f inst t = OK tpost` by metis_tac[] >>
     gvs[exec_pure2_def, AllCaseEqs()] >> metis_tac[]) >>
  `concretize_supplement D (step_taint inst s post tn) post tpost` by
    (gvs[] >> irule concretize_supplement_fields >>
     goal_assum (drule_at (Pat `concretize_supplement _ _ _ _`)) >>
     gvs[] >> simp[update_var_def, step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def]) >>
  `resolved_out birth post.vs_allocas rp (origin_out PG om inst post) =
    (case resolved_op rv a of NONE => resolved_op rv b | SOME x => SOME x)` by
    (drule resolved_config_current >> simp[] >>
     simp[resolved_frame_ok_def] >> strip_tac >>
     drule resolution_operand >> disch_then (qspec_then `a` mp_tac) >>
     drule resolution_operand >> disch_then (qspec_then `b` mp_tac) >>
     Cases_on `origin_op om a`
     >- (Cases_on `origin_op om b`
         >- (gvs[origin_out_def, origin_first_def, resolved_out_def]) >>
         PairCases_on `x` >>
         gvs[origin_out_def, origin_first_def, resolved_out_def, update_var_def] >> metis_tac[]) >>
     PairCases_on `x` >>
     gvs[origin_out_def, origin_first_def, resolved_out_def, update_var_def] >>
     strip_tac >> strip_tac >> gvs[] >>
     Cases_on `resolve_tag (resolved_cache birth s.vs_allocas) rp x0 (x1,x2)` >>
     simp[] >> Cases_on `origin_op om b` >> gvs[] >>
     `F` suffices_by simp[] >>
     gvs[frameOriginUpdatesTheory.origin_op_some] >>
     metis_tac[fn_ptr_ok_add_exclusion, fn_ptr_ok_sub_exclusion]) >>
  `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> DALLOCA /\
   ~is_terminator inst.inst_opcode` by (gvs[] >> simp[is_terminator_def]) >>
  `step_inst fuel C inst s = OK post` by simp[step_inst_non_invoke] >>
  drule_at (Pat `layout_ordinary_entry _ _ _ _ _ _ _ _ _ _ _ _`)
    layout_ordinary_success_phase >>
  disch_then (drule_at (Pat `step_inst _ _ _ _ = OK _`)) >>
  disch_then (drule_at (Pat `relocation_taint_le _ _ _`)) >> simp[ETA_AX] >>
  disch_then (qspec_then `tpost` mp_tac) >> gvs[update_var_def] >> metis_tac[]
QED
