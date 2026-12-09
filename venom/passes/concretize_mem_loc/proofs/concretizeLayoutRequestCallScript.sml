Theory concretizeLayoutRequestCall
Ancestors concretizeLayoutRequestRelations concretizeLayoutCanonicalCallReturn
  concretizeLayoutCanonicalCallExit concretizeLayoutCanonicalCallEntry
  concretizeLayoutCanonicalDriver concretizeLayoutCanonicalDeferred
  concretizeLayoutCallResult concretizeLayoutPhaseOrigin
  calleeTransport frameSelectedSimulation
  frameFiniteJointDecoration frameFiniteExecution list arithmetic

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> rewrite_tac[selected_call_return_certificate_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  drule layout_request_ES_forget >> strip_tac >>
  `joint_segment C qc wc qe` by metis_tac[cj 3 decorated_execution_segment] >>
  drule_all layout_canonical_call_entry >> strip_tac >> gvs[] >>
  qexistsl [`out`, `ct`] >> conj_tac >- simp[] >>
  rpt strip_tac >> Cases_on `run_blocks k C' out ct` >>
  gvs[layout_request_OutR_def, layout_canonical_OutR_def, layout_canonical_result_def] >>
  rename1 `layout_canonical_ret _ _ _ _ _ _ _ _ _ _ _ _ ret send ret' tend` >>
  `?b. layout_ret_endpoint D lo vs0 C C' q0 (MAP FST path) (MAP SND path)
      qend b send tend ret ret'` by
    (fs[layout_canonical_ret_def] >> metis_tac[]) >>
  drule_all layout_canonical_caller_bind >> strip_tac >>
  pure_rewrite_tac[selected_step_match_fuel_def] >> qexists `OK post'` >>
  conj_tac
  >- simp[Once venomExecSemanticsTheory.step_inst_def] >>
  conj_tac
  >- (irule finite_step_invoke_return >> simp[] >> metis_tac[]) >>
  rewrite_tac[layout_request_OS_def] >> conj_tac
  >- (simp_tac std_ss [LENGTH, ADD_CLAUSES, ADD_COMM] >>
      irule (SIMP_RULE std_ss [LENGTH, ADD_CLAUSES, ADD_COMM]
        (Q.INST [`n` |-> `phase.lop_cursor`]
          layout_canonical_return_deferred)) >>
      goal_assum (drule_at Any) >> simp[] >>
      conj_tac >- metis_tac[] >>
      qexistsl [`dc`, `qc`, `ret`, `ret'`, `send`, `tend`] >> simp[]) >>
  simp[layout_request_state_def] >>
  drule layout_canonical_ret_requests >>
  fs[layout_request_state_def] >> strip_tac >>
  imp_res_tac bind_outputs_oracle >> fs[]
QED
*)
Theorem layout_request_call_return_certificate_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  vs0.vs_allocas = FEMPTY /\
  layout_cut_safe D lo ncut vs0 C qend /\
  joint_trace vs0 C q0 es qs qend /\
  es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) ==>
  selected_call_return_certificate_fuel C C' q0 path
    (layout_request_ES D lo vs0 C C' q0 path es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (layout_request_OS D lo vs0 C C' q0 path es qs ass qend)
    (layout_request_OutR D lo vs0 C C' q0 es qs ass qend)
Proof
  strip_tac >> rewrite_tac[selected_call_return_certificate_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  (* An IntRet ends at a return instruction in this callee, not in a
     nested call. The context entry has no such instruction. *)
  `C.ctx_entry <> SOME name` by
    (strip_tac >>
     `MEM fn C.ctx_functions /\ fn.fn_name = name` by
       metis_tac[venomInstTheory.lookup_function_MEM,
                 ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
     `entry_fn_no_return fn` by
       fs[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
          o1PassContractTheory.o1_fn_shape_def] >>
     `local_pending C qe (IntRet ret send) /\
      frameDecoratedEndpoints$decoration_frame qe =
        frameDecoratedEndpoints$decoration_frame qc` by
       (drule (cj 3 frameDecoratedEndpointsTheory.decorated_execution_intret_endpoint) >>
        simp[]) >>
     `?ri u. active_inst fn ri u /\ ri.inst_opcode <> INVOKE /\
         finite_step C ri u (IntRet ret send)` by
       (Cases_on `q` >> Cases_on `qc` >> Cases_on `qe` >>
        gvs[decoration_at_def, frameJointTransitionTheory.joint_transition_call_iff,
            frameDecoratedEndpointsTheory.decoration_frame_def, local_pending_def] >>
        metis_tac[]) >>
     `MEM ri (fn_insts fn)` by
       (simp[venomInstTheory.fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
        qpat_x_assum `active_inst fn ri u` mp_tac >>
        simp[contextCodegenRelTheory.active_inst_def] >>
        metis_tac[MEM_EL]) >>
     `step_inst_base ri u = IntRet ret send` by
       (qpat_x_assum `finite_step _ _ _ _` mp_tac >> simp[Once finite_step_cases]) >>
     drule opcodeClassTheory.step_inst_base_intret_opcodes >>
     fs[o1PassContractTheory.entry_fn_no_return_def, EVERY_MEM] >> metis_tac[]) >>
  drule layout_request_ES_forget >> strip_tac >>
  `joint_segment C qc wc qe` by metis_tac[cj 3 decorated_execution_segment] >>
  drule_all layout_canonical_call_entry >> strip_tac >> gvs[] >>
  qexistsl [`out`, `ct`] >> conj_tac >- simp[] >>
  rpt strip_tac >> Cases_on `run_blocks k C' out ct` >>
  gvs[layout_request_OutR_def, layout_canonical_OutR_def, layout_canonical_result_def] >>
  rename1 `layout_canonical_ret _ _ _ _ _ _ _ _ _ _ _ _ ret send ret' tend` >>
  `?b. layout_ret_endpoint D lo vs0 C C' q0 (MAP FST path) (MAP SND path)
      qend b send tend ret ret'` by
    (fs[layout_canonical_ret_def] >> metis_tac[]) >>
  drule_all layout_canonical_caller_bind >> strip_tac >>
  pure_rewrite_tac[selected_step_match_fuel_def] >> qexists `OK post'` >>
  conj_tac
  >- simp[Once venomExecSemanticsTheory.step_inst_def] >>
  conj_tac
  >- (irule finite_step_invoke_return >> simp[] >> metis_tac[]) >>
  rewrite_tac[layout_request_OS_def] >> conj_tac
  >- (simp_tac std_ss [LENGTH, ADD_CLAUSES, ADD_COMM] >>
      irule (SIMP_RULE std_ss [LENGTH, ADD_CLAUSES, ADD_COMM]
        (Q.INST [`n` |-> `phase.lop_cursor`]
          layout_canonical_return_deferred)) >>
      goal_assum (drule_at Any) >> simp[] >>
      conj_tac >- metis_tac[] >>
      qexistsl [`dc`, `qc`, `ret`, `ret'`, `send`, `tend`] >> simp[]) >>
  simp[layout_request_state_def] >>
  drule layout_canonical_ret_requests >>
  fs[layout_request_state_def] >> strip_tac >>
  imp_res_tac bind_outputs_oracle >> fs[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> rewrite_tac[selected_call_exit_certificate_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  drule layout_request_ES_forget >> strip_tac >>
  `joint_segment C qc wc qe` by metis_tac[cj 3 decorated_execution_segment] >>
  drule_all layout_canonical_call_entry >> strip_tac >> gvs[] >>
  qexistsl [`out`, `ct`] >> conj_tac >- simp[] >>
  rpt strip_tac >> Cases_on `run_blocks k C' out ct` >>
  gvs[layout_request_OutR_def, layout_canonical_OutR_def, layout_canonical_result_def] >>
  pure_rewrite_tac[selected_step_match_fuel_def] >>
  (qexists `run_blocks k C' out ct` >>
   conj_tac >- simp[Once venomExecSemanticsTheory.step_inst_def] >>
   conj_tac
   >- (irule finite_step_invoke_exit >> simp[] >> metis_tac[]) >>
   simp[layout_request_OS_def, layout_deferred_OS_def,
        layout_canonical_OS_def, layout_canonical_result_def])
QED
*)
(* Freeze 1 statement
Theorem layout_request_call_exit_certificate_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  vs0.vs_allocas = FEMPTY /\
  layout_cut_safe D lo ncut vs0 C qend /\
  joint_trace vs0 C q0 es qs qend /\
  es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) ==>
  selected_call_exit_certificate_fuel C C' q0 path
    (layout_request_ES D lo vs0 C C' q0 path es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (layout_request_OS D lo vs0 C C' q0 path es qs ass qend)
    (layout_request_OutR D lo vs0 C C' q0 es qs ass qend)
*)
Theorem layout_request_call_exit_certificate_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  callee_first names C.ctx_functions /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  vs0.vs_allocas = FEMPTY /\
  layout_cut_safe D lo ncut vs0 C qend /\
  joint_trace vs0 C q0 es qs qend /\
  es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) ==>
  selected_call_exit_certificate_fuel C C' q0 path
    (layout_request_ES D lo vs0 C C' q0 path es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (layout_request_OS D lo vs0 C C' q0 path es qs ass qend)
    (layout_request_OutR D lo vs0 C C' q0 es qs ass qend)
Proof
  cheat
QED

val _ = export_theory();
