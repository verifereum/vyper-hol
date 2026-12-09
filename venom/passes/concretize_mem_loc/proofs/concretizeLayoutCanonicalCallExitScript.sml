Theory concretizeLayoutCanonicalCallExit
Ancestors concretizeLayoutCutSafe frameGasEvents concretizeLayoutCanonicalCallEntry concretizeLayoutCanonicalDriver frameSelectedSimulation
  frameFiniteJointDecoration frameFiniteExecution list arithmetic



(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> rewrite_tac[selected_call_exit_certificate_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  `joint_segment C qc wc qe` by metis_tac[cj 3 decorated_execution_segment] >>
  drule_all layout_canonical_call_entry >> strip_tac >> gvs[] >>
  (qexistsl [`out`, `ct`] >> conj_tac >- simp[] >>
  rpt strip_tac >>
  qpat_x_assum `events_OutR _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [events_OutR_def]) >>
  Cases_on `run_blocks k C' out ct` >>
  gvs[layout_canonical_OutR_def, layout_canonical_result_def] >>
  rewrite_tac[selected_step_match_fuel_def] >>
  (qexists `run_blocks k C' out ct` >>
   conj_tac >- simp[Once venomExecSemanticsTheory.step_inst_def] >>
   conj_tac
   >- (irule finite_step_invoke_exit >> simp[] >> metis_tac[]) >>
   simp[events_OS_def, layout_canonical_OS_def, layout_canonical_result_def] >>
   irule step_events_agree_invoke >> simp[] >>
   metis_tac[cj 3 decorated_execution_erases]))
QED
*)
(* Freeze 1 statement
Theorem layout_canonical_call_exit_certificate_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\ vs0.vs_allocas = FEMPTY /\
  joint_trace vs0 C q0 es qs qend /\
  es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) ==>
  selected_call_exit_certificate_fuel C C' q0 path
    (layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (events_OS C C' (layout_canonical_OS D lo vs0 C C' q0 es qs ass qend))
    (events_OutR C C' (layout_canonical_OutR D lo vs0 C C' q0 es qs ass qend))
*)
Theorem layout_canonical_call_exit_certificate_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  callee_first names C.ctx_functions /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\ vs0.vs_allocas = FEMPTY /\
  joint_trace vs0 C q0 es qs qend /\
  es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) ==>
  selected_call_exit_certificate_fuel C C' q0 path
    (layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (events_OS C C' (layout_canonical_OS D lo vs0 C C' q0 es qs ass qend))
    (events_OutR C C' (layout_canonical_OutR D lo vs0 C C' q0 es qs ass qend))
Proof
  strip_tac >> rewrite_tac[selected_call_exit_certificate_fuel_def] >>
  rpt gen_tac >> strip_tac >>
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
  (qexistsl [`out`, `ct`] >> conj_tac >- simp[] >>
  rpt strip_tac >>
  qpat_x_assum `events_OutR _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [events_OutR_def]) >>
  Cases_on `run_blocks k C' out ct` >>
  gvs[layout_canonical_OutR_def, layout_canonical_result_def] >>
  rewrite_tac[selected_step_match_fuel_def] >>
  (qexists `run_blocks k C' out ct` >>
   conj_tac >- simp[Once venomExecSemanticsTheory.step_inst_def] >>
   conj_tac
   >- (irule finite_step_invoke_exit >> simp[] >> metis_tac[]) >>
   simp[events_OS_def, layout_canonical_OS_def, layout_canonical_result_def] >>
   irule step_events_agree_invoke >> simp[] >>
   metis_tac[cj 3 decorated_execution_erases]))
QED

val _ = export_theory();
