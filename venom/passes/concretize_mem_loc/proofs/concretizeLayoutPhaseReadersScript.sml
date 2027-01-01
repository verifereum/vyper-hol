Theory concretizeLayoutPhaseReaders
Ancestors concretizePtrRow
  o2ConcretizeSharedPilotScratch[qualified]
  concretizeLayoutCutSafe concretizeLayoutPhaseBindings concretizeLayoutPhaseCompose
  concretizeLayoutPhaseOrigin concretizeLayoutPhaseSuccess
  concretizeLayoutLocalCalldataReaders concretizeLayoutSupplement
  frameRelocationEnvironment venomExecSemantics venomState
  frameOriginUpdates frameResolvedTrace venomInst

Theorem calldata_reader_result_update[local]:
  calldata_reader_shape inst /\ inst.inst_outputs = [v] /\
  step_inst_base inst s = OK post ==>
  ?z. post = update_var v z s
Proof
  strip_tac >>
  `relocation_env s s` by simp[relocation_env_def] >>
  drule calldata_reader_execution >>
  disch_then (qspecl_then [`v`, `s`, `s`, `post`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem layout_calldata_reader_trace_step:
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C q /\
  EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  ~g.lop_pending /\ layout_ordinary_entry D lo vs0 C C' q0 es qs q g s t /\
  g.lop_config = JointConfig stk PG G tn fn inst s oms om hs h /\
  g.lop_ids = birth::ids /\ g.lop_anns = (rp,rv)::anns /\
  g.lop_cursor < LENGTH es /\
  EL g.lop_cursor es = SOME (OriginOrdinary fuel post) /\
  calldata_reader_shape inst /\ inst.inst_outputs = [v] /\
  o1_fn_shape_at ShapeO2 C fn /\ fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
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
   terminal_call_prefix C g.lop_origin.lbo_source g.lop_origin.lbo_entry s` by
    gvs[layout_ordinary_entry_def] >>
  `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> DALLOCA /\
   ~is_terminator inst.inst_opcode /\ origin_out PG om inst post = NONE` by
    (gvs[calldata_reader_shape_def] >> simp[is_terminator_def, origin_out_def]) >>
  `?z. post = update_var v z s` by metis_tac[calldata_reader_result_update] >>
  `post.vs_inst_idx = s.vs_inst_idx` by simp[update_var_def] >>
  `step_inst fuel C inst s = OK post` by simp[step_inst_non_invoke] >>
  `resolved_config_ok g.lop_config g.lop_ids g.lop_anns /\
   joint_trace vs0 C q0 es qs q /\
   EL g.lop_cursor (q0::qs) = g.lop_config` by
    fs[layout_ordinary_trace_def] >>
  `layout_ordinary_state D lo C' q0 es qs g s t` by
    fs[layout_ordinary_entry_def] >>
  qpat_x_assum `layout_ordinary_state _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[layout_ordinary_state_def] >> strip_tac >> gvs[] >>
  fs[ETA_AX] >>
  drule_at (Pat `local_rel _ _ _ _ _ _ _`)
    (REWRITE_RULE[GSYM concretize_local_obs_def, ETA_AX]
      (Q.INST [`D` |-> `<| d_stor := K (K UNIV); d_trans := K (K UNIV);
        d_imm := K UNIV; d_ret := K {} |>`] (SPEC_ALL concretize_calldata_reader_local_complete))) >>
  disch_then (drule_at (Pat `step_inst_base _ _ = OK _`)) >>
  disch_then (drule_at (Pat `relocation_taint_le _ _ _`)) >>
  disch_then (drule_at (Pat `joint_trace _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `resolved_config_ok _ _ _`)) >>
  disch_then (drule_at (Pat `layout_cut_safe_of fn_concretize_ptr_ok _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `fn_concretize_ptr_ok _ _`)) >>
  simp[] >> strip_tac >>
  `?y. tpost = update_var v y t` by metis_tac[calldata_reader_result_update] >>
  `concretize_supplement D (step_taint inst s (update_var v z s) tn)
     (update_var v z s) tpost` by
    (gvs[] >> simp[calldata_reader_ghosts] >>
     irule concretize_supplement_fields >>
     goal_assum (drule_at Any) >> simp[update_var_def]) >>
  `(update_var v z s).vs_inst_idx = s.vs_inst_idx` by simp[update_var_def] >>
  drule_at (Pat `layout_ordinary_entry _ _ _ _ _ _ _ _ _ _ _ _`)
    layout_ordinary_success_phase >>
  disch_then (drule_at (Pat `step_inst _ _ _ _ = OK _`)) >>
  disch_then (drule_at (Pat `relocation_taint_le _ _ _`)) >>
  simp[resolved_out_def, ETA_AX] >>
  disch_then (qspec_then `tpost` mp_tac) >>
  gvs[] >> simp[update_var_def] >> metis_tac[]
QED

Theorem layout_pending_calldata_reader_trace_step:
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe D lo ncut vs0 C q /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  g.lop_pending /\ layout_ordinary_entry D lo vs0 C C' q0 es qs q g s t /\
  sn = layout_phase_normalize T s /\ tnxt = layout_phase_normalize T t /\
  g.lop_config = JointConfig stk PG G tn fn inst sn oms om hs h /\
  g.lop_ids = birth::ids /\ g.lop_anns = (rp,rv)::anns /\
  g.lop_cursor < LENGTH es /\
  EL g.lop_cursor es = SOME (OriginOrdinary fuel post) /\
  calldata_reader_shape inst /\ inst.inst_outputs = [v] /\
  o1_fn_shape C fn /\ fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  get_instruction g.lop_origin.lbo_source sn.vs_inst_idx = SOME inst /\
  step_inst_base inst sn = OK post ==>
  ?k tpost. step_inst_base inst tnxt = OK tpost /\ k.lop_pending /\
    k.lop_cursor = SUC g.lop_cursor /\
    k.lop_origin = g.lop_origin /\ k.lop_ids = g.lop_ids /\
    k.lop_config = EL (SUC g.lop_cursor) (q0::qs) /\
    resolved_annotation_update g.lop_config (EL g.lop_cursor es)
      g.lop_ids g.lop_anns k.lop_anns /\
    layout_phase_ok_abort D lo vs0 C C' q0 es qs q
      (layout_phase_ready (INL g)) (INL k) (OK post) (OK tpost)
Proof
  strip_tac >>
  imp_res_tac layout_cut_safe_implies_of >>
  imp_res_tac fn_ptr_ok_concretize_ptr_ok >>
  imp_res_tac (MATCH_MP listTheory.EVERY_MONOTONIC (Q.GEN `fn` fn_ptr_ok_concretize_ptr_ok)) >>
  imp_res_tac o2ConcretizeSharedPilotScratchTheory.o1_fn_shape_implies_o2 >>
  `layout_phase_entry D lo vs0 C C' q0 es qs q (INL g) s t` by
    simp[layout_phase_entry_def] >>
  drule layout_phase_ready_entry >>
  simp[layout_phase_pending_def, layout_phase_ready_def, layout_phase_entry_def] >>
  strip_tac >>
  drule_at (Pat `layout_ordinary_entry _ _ _ _ _ _ _ _ _ _ _ _`)
    layout_calldata_reader_trace_step >>
  simp[layout_phase_ready_def] >> disch_then irule >>
  gvs[] >> metis_tac[]
QED

val _ = export_theory();
