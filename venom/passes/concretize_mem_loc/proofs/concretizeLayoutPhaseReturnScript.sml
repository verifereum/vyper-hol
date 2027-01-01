Theory concretizeLayoutPhaseReturn
Ancestors concretizePtrRow o2ConcretizeSharedPilotScratch[qualified]
  concretizeLayoutCutSafe concretizeLayoutLocalReturn concretizeLayoutPhaseOrigin
  concretizeLayoutScopedPhase frameJointTrace frameJointTransition
  frameOriginHistory frameOriginReachable frameRelocationLocal
  concretizeLayoutReaderContext frameRelocationEnvironment
  venomExecSemantics venomInst list rich_list

Theorem layout_return_halt_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C q /\
  EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  ~g.lop_pending /\ layout_ordinary_entry D lo vs0 C C' q0 es qs q g s t /\
  g.lop_config = JointConfig stk PG G tn fn inst s oms om hs h /\
  o1_fn_shape_at ShapeO2 C fn /\ fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  active_inst fn inst s /\ inst.inst_opcode = RETURN /\
  step_inst fuel C inst s = Halt post ==>
  ?post'. step_inst fuel' C' inst t = Halt post' /\
    dead_result_rel D (Halt post) (Halt post')
Proof
  strip_tac >>
  `gas_cut ncut vs0 s /\ ptr_discipline_upto_of F fn_concretize_ptr_ok lo ncut C vs0` by
    (drule_all layout_ordinary_entry_cut >> simp[]) >>
  `layout_ordinary_trace vs0 C q0 es qs q g s /\
   layout_ordinary_state D lo C' q0 es qs g s t` by
    metis_tac[layout_ordinary_ready] >>
  qpat_x_assum `layout_ordinary_trace _ _ _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `layout_ordinary_state _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[layout_ordinary_trace_def, layout_ordinary_state_def] >> rpt strip_tac >>
  `LENGTH es = LENGTH qs` by metis_tac[joint_trace_def, joint_chain_length] >>
  `g.lop_cursor <= LENGTH es` by fs[] >>
  `joint_config_reachable vs0 C g.lop_config` by
    (drule joint_trace_prefix_reachable >> pure_rewrite_tac[EVERY_EL] >>
     disch_then (qspec_then `g.lop_cursor` mp_tac) >> simp[]) >>
  `frame_reachable F vs0 C stk PG G tn fn inst s` by
    (gvs[joint_config_reachable_def] >>
     metis_tac[joint_origin_history_erasure, origin_frame_erasure]) >>
  `inst.inst_opcode <> INVOKE` by simp[] >>
  `step_inst_base inst s = Halt post` by fs[step_inst_non_invoke] >>
  drule_all return_execution_envelope >> strip_tac >>
  `s.vs_labels = t.vs_labels` by fs[relocation_env_def] >>
  gvs[] >>
  `g.lop_cursor <= LENGTH es` by simp[] >>
  `~ctx_has_dalloca C ==>
   resolved_complete (EL g.lop_cursor (q0::qs)) ((rp,rv)::anns)` by fs[] >>
  (Q.SUBGOAL_THEN `inst.inst_opcode = RETURN \/
    inst.inst_opcode = REVERT /\ ~in_revert_forward fn s` assume_tac
   >- simp[]) >>
  drule_all concretize_return_read_agreement_headroom_static >> strip_tac >>
  `concretize_local_obs s t` by metis_tac[local_rel_def] >>
  `taint_within_upto F D ncut C vs0` by fs[layout_cut_safe_of_def] >>
  drule_all concretize_return_observation >> strip_tac >>
  qexists_tac `post'` >> simp[step_inst_non_invoke]
QED

Theorem layout_return_halt:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  EVERY wf_function C.ctx_functions /\
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe D lo ncut vs0 C q /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  ~g.lop_pending /\ layout_ordinary_entry D lo vs0 C C' q0 es qs q g s t /\
  g.lop_config = JointConfig stk PG G tn fn inst s oms om hs h /\
  o1_fn_shape C fn /\ fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  active_inst fn inst s /\ inst.inst_opcode = RETURN /\
  step_inst fuel C inst s = Halt post ==>
  ?post'. step_inst fuel' C' inst t = Halt post' /\
    dead_result_rel D (Halt post) (Halt post')
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL layout_return_halt_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_fn_shape_implies_o2 >>
  mp_tac (Q.INST [`n` |-> `ncut`] layout_cut_safe_implies_of) >>
  mp_tac fn_ptr_ok_concretize_ptr_ok >>
  mp_tac (Q.INST [`l` |-> `C.ctx_functions`] (MATCH_MP listTheory.EVERY_MONOTONIC (Q.GEN `fn` fn_ptr_ok_concretize_ptr_ok))) >>
  tautLib.TAUT_TAC
QED

val _ = export_theory();
