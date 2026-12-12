(* The prefix certificates of the selected simulation for the canonical
   layout relations: the entry halves of the next and run-next
   certificates, a run's entry, a call's entry, and the instruction a
   prefix ends on. *)
Theory concretizeLayoutCanonicalPrefix
Ancestors concretizeLayoutCanonicalContract concretizeLayoutCanonicalRunNext
  concretizeLayoutCanonicalCallEntry concretizeLayoutCanonicalBlock
  concretizeLayoutCanonicalDriver concretizeLayoutSelectedBaseInterface
  concretizeLayoutCanonicalBaseCertificate concretizeStepStructure
  frameSelectedPrefix frameSelectedSimulation
  frameSelectedDecoration frameFiniteJointDecoration

Theorem layout_canonical_run_entry_certificate:
  EVERY wf_function C.ctx_functions ==>
  selected_run_entry_certificate C C' q0 path
    (layout_canonical_EB D lo vs0 C C' q0 es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
Proof
  rewrite_tac[selected_run_entry_certificate_def] >> rpt strip_tac
  >- metis_tac[layout_canonical_run_fn_name] >>
  drule_all layout_canonical_run_block_entry >> strip_tac >>
  qexistsl [`bb'`, `phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[target_block_entry_def] >> metis_tac[]
QED

Theorem layout_canonical_call_entry_certificate:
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
  selected_call_entry_certificate C C' q0 path
    (layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
Proof
  strip_tac >> rewrite_tac[selected_call_entry_certificate_def] >>
  rpt strip_tac >>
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
       (drule selected_segment_indices >> simp[] >> strip_tac >>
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
  `joint_segment C qc [] qc` by simp[joint_segment_def] >>
  drule_all layout_canonical_call_entry >> strip_tac >>
  qexistsl [`name`, `ops`, `out`, `args'`, `ct`] >> gvs[]
QED

Theorem layout_canonical_prefix_end_certificate:
  selected_prefix_end_certificate C C' q0 path
    (layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend)
    (layout_canonical_EB D lo vs0 C C' q0 es qs ass qend)
Proof
  rewrite_tac[selected_prefix_end_certificate_def, layout_canonical_EB_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `(?a. _) \/ layout_canonical_decode_entry _ _ _ _ _` strip_assume_tac
  >| [
    ALL_TAC,
    fs[layout_canonical_decode_entry_def] >>
    drule_all decodeStopReachTheory.decode_abort_prefix_step >> simp[]
  ] >>
  `~layout_decode_stop_config q` by
    (irule layout_canonical_nonwindow_no_stop >>
     goal_assum (drule_at Any) >>
     gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `i.inst_opcode <> NOP` by (strip_tac >> gvs[]) >>
  mp_tac layout_canonical_block_witness_step >> simp[] >> strip_tac >>
  `get_instruction bb' t.vs_inst_idx = SOME j` by metis_tac[] >>
  qexists `j` >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (strip_tac >> drule layout_canonical_step_witness_gas >> gvs[]) >>
  strip_tac >> simp[layout_canonical_ES_def, layout_base_lookahead_def] >>
  metis_tac[]
QED

(* The five certificates for one selected prefix, without a nonstatic
   premise at the root. *)
Theorem layout_canonical_prefix_certificates_bounded:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0 /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\ es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 /\
  joint_trace vs0 C q0 es qs qend ==>
  selected_prefix_certificates C C' q0 path
    (layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend)
    (layout_canonical_EB D lo vs0 C C' q0 es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (events_OS C C' (layout_deferred_OS D lo vs0 C C' q0 path es qs ass qend))
    (events_OB C C' (layout_canonical_OB D lo vs0 C C' q0 es qs ass qend))
Proof
  strip_tac >> drule_all layout_stage_eom_defined >> strip_tac >>
  rewrite_tac[selected_prefix_certificates_def] >>
  rpt conj_tac
  >- (irule layout_canonical_next_entry_certificate >> metis_tac[])
  >- (irule layout_canonical_run_next_entry_certificate_bounded >> metis_tac[])
  >- (irule layout_canonical_run_entry_certificate >> simp[])
  >- (irule layout_canonical_call_entry_certificate >> metis_tac[])
  >> simp[layout_canonical_prefix_end_certificate]
QED

Theorem layout_canonical_prefix_certificates:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\ es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 /\
  joint_trace vs0 C q0 es qs qend ==>
  selected_prefix_certificates C C' q0 path
    (layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend)
    (layout_canonical_EB D lo vs0 C C' q0 es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (events_OS C C' (layout_deferred_OS D lo vs0 C C' q0 path es qs ass qend))
    (events_OB C C' (layout_canonical_OB D lo vs0 C C' q0 es qs ass qend))
Proof
  fs[o1PassContractTheory.o1_run_state_ok_def] >> strip_tac >>
  irule layout_canonical_prefix_certificates_bounded >> simp[] >> metis_tac[]
QED

val _ = export_theory();
