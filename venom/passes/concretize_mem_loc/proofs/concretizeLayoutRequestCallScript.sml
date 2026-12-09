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
  strip_tac >> rewrite_tac[selected_call_exit_certificate_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  drule layout_request_ES_forget >> strip_tac >>
  `!K f ivk u nm operands order.
     callee_first order K.ctx_functions /\ MEM f K.ctx_functions /\
     active_inst f ivk u /\ ivk.inst_opcode = INVOKE /\
     decode_invoke ivk = SOME (nm,operands) ==>
     list_precedes nm f.fn_name order` by
    (rpt strip_tac >>
     `MEM ivk (fn_insts f)` by
       (fs[contextCodegenRelTheory.active_inst_def, venomInstTheory.fn_insts_def,
           o1PassContractTheory.fn_insts_blocks_MEM] >> metis_tac[listTheory.MEM_EL]) >>
     `MEM nm (fn_invoke_targets f)` by
       (gvs[venomExecSemanticsTheory.decode_invoke_def, AllCaseEqs(),
            venomFnScheduleRunnerTheory.fn_invoke_targets_def,
            fcgDefsTheory.fcg_scan_function_def, fcgBridgeTheory.mem_get_invoke_targets] >>
        metis_tac[]) >>
     fs[o1PassContractTheory.callee_first_def]) >>
  `!x y z. list_precedes x y names /\ list_precedes y z names ==>
    list_precedes x z names` by
    (simp[fcgDefsTheory.list_precedes_iff] >> rpt strip_tac >> gvs[] >>
     metis_tac[arithmeticTheory.LESS_TRANS]) >>
  (* Every reachable caller is the entry or precedes it in the call order. *)
  `!v K stk PG G tn f inv u.
     frame_reachable v K stk PG G tn f inv u ==>
     !entry. callee_first names K.ctx_functions /\ K.ctx_entry = SOME entry ==>
       EVERY (\g. MEM g K.ctx_functions /\
         (g.fn_name = entry \/ list_precedes g.fn_name entry names))
         (f::MAP (\c. c.cf_fn) stk)` by
    (ho_match_mp_tac ptrDisciplineTheory.frame_reachable_ind >> rpt conj_tac
     >- (rpt strip_tac >> gvs[] >>
         metis_tac[venomInstTheory.lookup_function_MEM,
                   ctxLookupAgreeHelpersTheory.lookup_function_selected_name])
     >- metis_tac[]
     >- metis_tac[]
     >- (rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
         first_x_assum drule >> strip_tac >> gvs[] >>
         metis_tac[venomInstTheory.lookup_function_MEM,
                   ctxLookupAgreeHelpersTheory.lookup_function_selected_name])
     >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
     first_x_assum drule >> simp[]) >>
  `C.ctx_entry <> SOME name` by
    (strip_tac >>
     `joint_config_reachable vs0 C q` by
       (drule frameSelectedDecorationTheory.selected_segment_indices >> simp[] >> strip_tac >>
        drule frameJointTraceTheory.joint_trace_prefix_reachable >>
        pure_rewrite_tac[listTheory.EVERY_EL] >>
        disch_then (qspec_then `n` mp_tac) >> simp[]) >>
     Cases_on `q` >> gvs[decoration_at_def, frameJointTransitionTheory.joint_config_reachable_def] >>
     drule frameOriginHistoryTheory.joint_origin_history_erasure >>
     disch_then (assume_tac o MATCH_MP frameOriginReachableTheory.origin_frame_erasure) >>
     `MEM caller C.ctx_functions /\
      (caller.fn_name = name \/ list_precedes caller.fn_name name names)` by
       (first_x_assum drule >> disch_then (qspec_then `name` mp_tac) >> simp[]) >>
     `list_precedes name caller.fn_name names` by metis_tac[] >>
     `list_precedes name name names` by metis_tac[] >>
     qpat_x_assum `list_precedes name name names` mp_tac >>
     simp[fcgDefsTheory.list_precedes_iff] >> rpt strip_tac >> gvs[]) >>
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

val _ = export_theory();
