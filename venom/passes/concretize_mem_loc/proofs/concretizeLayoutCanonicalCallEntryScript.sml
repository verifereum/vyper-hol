Theory concretizeLayoutCanonicalCallEntry
Ancestors
  o2PassContract[qualified]
  ptrSafeRun[qualified] concretizeLayoutCutSafe o1SafeUpto concretizeLayoutCanonicalDriver concretizeLayoutCallRunEntry
  concretizeLayoutPairedEntry concretizeLayoutAlignedControl
  concretizeLayoutPhaseCorridor concretizeLayoutPhaseOrigin
  frameRankedTerminalCorridor concretizeStepStructure
  frameSelectedSimulation frameFiniteJointDecoration frameSelectedDecoration frameFiniteExecution
  frameJointTrace frameJointTransition frameOriginHistory frameOriginReachable
  frameAllocationOwnership contextCodegenRel frameRelocationEnvironment
  concretizeLayoutStagePairing concretizeLayoutCanonicalIndex concretizeMemLocDefs
  ptrDiscipline o1PassContract venomWf venomInstProofs1 venomExecProofs
  frameControlAgreement frameResolvedCoherent frameActivationLifetime
  venomInst list arithmetic
  o1SafeUptoOf concretizePtrRow

Theorem layout_canonical_invoke_witness:
  layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend q n i s j t /\
  i.inst_opcode = INVOKE ==>
  j = i /\ ?a. layout_driver_indexed es ass a /\
    ~a.lop_pending /\ a.lop_config = q /\ a.lop_cursor = n /\
    layout_aligned_entry D lo vs0 C C' q0 es qs qend a s t
Proof
  simp[layout_canonical_ES_def, layout_canonical_step_witness_def] >>
  reverse strip_tac
  >- (drule_all decodeStopReachTheory.decode_abort_prefix_step >> simp[]) >>
  Cases_on `a`
  >- (gvs[layout_canonical_block_witness_def, layout_paired_ordinary_def,
          concretize_positions_unchanged] >> metis_tac[]) >>
  gvs[layout_canonical_block_witness_def, layout_corridor_entry_def,
      ranked_terminal_entry_def, layout_phase_normalize_def] >>
  Cases_on `y.ltp_remaining`
  >- gvs[ranked_terminal_corridor_def] >>
  fs[ranked_terminal_corridor_def] >>
  first_x_assum (qspec_then `0` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem layout_selected_invoke_not_entry:
  callee_first names C.ctx_functions /\
  joint_trace vs0 C q0 es qs qend /\
  es = MAP FST path /\ qs = MAP SND path /\
  selected_segment C q0 path n q w qe /\
  decoration_at caller i s q /\ i.inst_opcode = INVOKE /\
  decode_invoke i = SOME (name,ops) ==>
  C.ctx_entry <> SOME name
Proof
  strip_tac >>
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
     frame_reachable F v K stk PG G tn f inv u ==>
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
  strip_tac >>
  `joint_config_reachable vs0 C q` by
    (drule frameSelectedDecorationTheory.selected_segment_indices >> simp[] >> strip_tac >>
     drule frameJointTraceTheory.joint_trace_reachable_at >>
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
  simp[fcgDefsTheory.list_precedes_iff] >> rpt strip_tac >> gvs[]
QED

Theorem layout_canonical_call_entry:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\ vs0.vs_allocas = FEMPTY /\
  joint_trace vs0 C q0 es qs qend /\
  es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  decoration_at caller i s q /\ i.inst_opcode = INVOKE /\
  decode_invoke i = SOME (name,ops) /\
  C.ctx_entry <> SOME name /\
  lookup_function name C.ctx_functions = SOME fn /\
  eval_operands ops s = SOME args /\ setup_callee fn args s = SOME cs /\
  joint_transition C q NONE qc /\ joint_segment C qc wc qe /\
  selected_segment C q0 path n q ((NONE,qc)::wc) qe /\
  layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend q n i s j t ==>
  j = i /\ ?out ct phase.
    lookup_function name C'.ctx_functions = SOME out /\
    (?args'. eval_operands ops t = SOME args' /\ setup_callee out args' t = SOME ct) /\
    layout_canonical_run D lo vs0 C C' q0 es qs ass qend qc (n+1) fn cs out ct /\
    layout_driver_indexed es ass phase /\ ~phase.lop_pending /\
    phase.lop_config = q /\ phase.lop_cursor = n /\
    layout_ordinary_entry D lo vs0 C C' q0 es qs qend phase s t /\ control_agree s t
Proof
  strip_tac >>
  drule_all layout_canonical_invoke_witness >> strip_tac >> gvs[] >>
  rename1 `layout_driver_indexed _ _ phase` >>
  Cases_on `phase.lop_config` >>
  gvs[decoration_at_def] >>
  rename1 `phase.lop_config = JointConfig stk PG G tn caller i s oms om hs hist` >>
  `layout_ordinary_entry D lo vs0 C C' q0 (MAP FST path) (MAP SND path)
      qend phase s t /\ control_agree s t` by fs[layout_aligned_entry_def] >>
  `phase.lop_ids = EL phase.lop_cursor (lifetime_annotations 0 [0] (MAP FST path)) /\
   phase.lop_anns = EL phase.lop_cursor ass` by
    fs[layout_driver_indexed_def, layout_phase_canonical_def] >>
  `selected_segment C q0 path phase.lop_cursor phase.lop_config [(NONE,qc)] qc` by
    (irule (cj 1 selected_segment_parts) >>
     conj_tac >- gvs[joint_segment_def] >>
     qexistsl [`qe`, `wc`] >> gvs[joint_segment_def]) >>
  drule selected_singleton_event >> strip_tac >>
  drule selected_segment_indices >> strip_tac >>
  `phase.lop_cursor < LENGTH path` by fs[] >>
  `qc = EL (SUC phase.lop_cursor) (q0::MAP SND path)` by gvs[GSYM ADD1] >>
  `resolved_annotation_edge C phase.lop_cursor phase.lop_config NONE qc
    phase.lop_ids phase.lop_anns
    (EL (SUC phase.lop_cursor) (lifetime_annotations 0 [0] (MAP FST path)))
    (EL (SUC phase.lop_cursor) ass)` by
    (qpat_x_assum `!k. _ ==> resolved_annotation_edge _ _ _ _ _ _ _ _ _`
       (qspec_then `phase.lop_cursor` mp_tac) >>
     fs[EL_MAP] >> gvs[]) >>
  `joint_config_reachable vs0 C phase.lop_config` by
    (drule joint_trace_prefix_reachable >>
     pure_rewrite_tac[EVERY_EL] >>
     disch_then (qspec_then `phase.lop_cursor` mp_tac) >> gvs[]) >>
  `frame_reachable F vs0 C stk PG G tn caller i s` by
    (qpat_x_assum `joint_config_reachable _ _ _` mp_tac >>
     asm_rewrite_tac[joint_config_reachable_def] >>
     metis_tac[joint_origin_history_erasure, origin_frame_erasure]) >>
  `MEM caller C.ctx_functions` by metis_tac[ptrSafeRunTheory.frame_reachable_functions_member] >>
  `MEM fn C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `o1_fn_shape_at ShapeO2 C caller /\ o1_fn_shape_at ShapeO2 C fn /\ fn.fn_eom = NONE` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def, EVERY_MEM] >>
  `?P. fn_ptr_ok P caller` by
    (fs[layout_cut_safe_def, ptr_discipline_upto_def, EVERY_MEM] >> metis_tac[]) >>
  `gas_cut ncut vs0 s /\ ptr_discipline_upto F lo ncut C vs0` by
    (drule_all layout_ordinary_entry_cut >> simp[]) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
     vs0 C stk PG G tn caller i s /\ ~decode_stop G tn caller s` by
    (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     fs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def]) >>
  imp_res_tac ptr_discipline_upto_implies_of >>
  imp_res_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] ptr_discipline_upto_of_mono)
    (Q.GENL [`P`,`fn`] fn_ptr_ok_concretize_ptr_ok)) >>
  `taint_ok caller tn i s` by (drule_all ptr_discipline_upto_at >> simp[]) >>
  `MEM i (fn_insts caller)` by
    (fs[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[MEM_EL]) >>
  `fn.fn_name = name` by
    metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  (* Invert the scheduled step itself to keep the entry selector of its
     observed context. The walk view alone does not constrain that field. *)
  `?out layout ctx. lookup_function name C'.ctx_functions = SOME out /\
      layout_stage_row ctx ctx.ctx_global_reserved fn out layout` by
    (drule_all concretizeStageLookupTheory.ctx_pass_stage_lookup >> strip_tac >>
     `concretize_function_fuel_in_context (concretize_memloc_fuel fn)
       observed.cu_context observed.cu_context.ctx_global_reserved fn = SOME fn'` by
       gvs[fn_pass_step_def, AllCaseEqs()] >>
     qexists `fn'` >> simp[] >>
     qpat_x_assum `concretize_function_fuel_in_context _ _ _ _ = _` mp_tac >>
     simp[concretize_function_fuel_in_context_def, fn_has_static_layout_def] >>
     qmatch_goalsub_abbrev_tac `option_CASE chosen NONE _` >>
     Cases_on `chosen` >> simp[] >> strip_tac >>
     rename1 `Abbrev (SOME layout = _)` >>
     qexistsl [`layout`, `observed.cu_context`] >>
     simp[layout_stage_row_def] >>
     qpat_x_assum `Abbrev _` mp_tac >>
     simp[markerTheory.Abbrev_def, AllCaseEqs()] >>
     strip_tac
     >- (disj1_tac >> qexists `concretize_memloc_fuel fn` >> simp[]) >>
     simp[]) >>
  `out.fn_blocks = (concretize_function_with_positions layout.cl_positions fn).fn_blocks` by
    fs[layout_stage_row_def, apply_context_concretize_layout_def, apply_concretize_layout_def] >>
  `EVERY bb_well_formed fn.fn_blocks /\ ~NULL out.fn_blocks` by
    fs[o2PassContractTheory.o1_fn_shape_at_components, wf_function_def, EVERY_MEM,
       fn_has_entry_def, concretize_positions_blocks, NULL_EQ] >>
  `s.vs_labels = t.vs_labels` by
    (qpat_x_assum `phase.lop_config = _` (fn th =>
       fs[layout_ordinary_entry_def, layout_ordinary_state_def, th, relocation_env_def])) >>
  `?birth ids rp rv anns. phase.lop_ids = birth::ids /\ phase.lop_anns = (rp,rv)::anns` by
    (qpat_x_assum `layout_ordinary_entry _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[layout_ordinary_entry_def, layout_ordinary_state_def] >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `phase.lop_cursor < LENGTH (MAP FST path)` by simp[] >>
  `layout_driver_row C' fn out layout.cl_positions` by
    (simp[layout_driver_row_def] >> metis_tac[]) >>
  gvs[] >>
  drule layout_selected_call_scoped_run >> simp[] >>
  qpat_x_assum `birth::ids = _` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `(rp,rv)::anns = _` (SUBST_ALL_TAC o SYM) >>
  simp[NoAsms] >>
  `~NULL out.fn_blocks` by simp[] >>
  disch_then (qspec_then `INL phase` mp_tac) >>
  disch_then drule_all >> strip_tac >>
  qexistsl [`ct`, `phase`] >> simp[GSYM ADD1] >>
  first_x_assum irule >> simp[]
QED

val _ = export_theory();
