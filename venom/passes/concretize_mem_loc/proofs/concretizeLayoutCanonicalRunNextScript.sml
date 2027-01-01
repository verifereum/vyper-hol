Theory concretizeLayoutCanonicalRunNext
Ancestors concretizePtrRow o2ConcretizeSharedPilotScratch[qualified]
  concretizeLayoutCutSafe frameGasEvents concretizeLayoutCanonicalBlock concretizeLayoutCanonicalDriver
  concretizeLayoutCanonicalDeferred frameSelectedPrefix frameSelectedSimulation
  concretizeLayoutScopedPhase concretizeLayoutPhaseOrigin concretizeLayoutPairedEntry
  concretizeLayoutStagePairing concretizeLayoutBlockPairing concretizeMemLocDefs
  concretizeStepStructure passSimulationProofs concretizeLayoutCompletedJump
  concretizeLayoutRunState frameControlAgreement frameJointTransition
  frameResolvedCoherent concretizeLayoutCanonicalIndex frameSelectedDecoration
  arithmetic frameFiniteExecution unitShapeDefs
  passSharedDefs venomExecSemantics venomExecProofs venomWf venomInst list
  concretizeLayoutCanonicalBaseCorridor
  decodeAbortBlock[qualified]

Theorem layout_decode_entry_cannot_finish_block:
  layout_canonical_decode_entry q bb s bb' t /\
  decorated_block C bb s (OK post) q n wb qm db ==> F
Proof
  strip_tac >> fs[layout_canonical_decode_entry_def] >>
  `finite_block C bb s (OK post)` by
    metis_tac[cj 2 frameFiniteJointDecorationTheory.decorated_execution_erases] >>
  `?end_state. finite_block C bb s (Abort Revert_abort end_state)` by
    (mp_tac decodeAbortBlockTheory.decode_abort_block_observations >>
     simp[] >> strip_tac >>
     simp[finite_block_iff] >> qexists_tac `post'` >>
     qexists_tac `fuel` >> simp[]) >>
  metis_tac[finite_block_deterministic, venomExecSemanticsTheory.exec_result_distinct]
QED

Theorem layout_canonical_run_block_entry_prefix:
  layout_canonical_run D lo vs0 C C' q0 es qs ass qend q n fn s fn' t /\
  EVERY wf_function C.ctx_functions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK phi /\
  decoration_entry fn (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) q ==>
  ?bb' phi' a. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    eval_phis t bb'.bb_instructions = OK phi' /\
    layout_canonical_EB D lo vs0 C C' q0 es qs ass qend q n bb
      (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) bb'
      (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions) /\
    layout_canonical_block_witness D lo vs0 C C' q0 es qs ass qend q n bb
      (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) bb'
      (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions) (INL a) /\
    layout_paired_prefix_alias bb
      (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) bb'
      (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
Proof
  strip_tac >> drule layout_canonical_run_phi >>
  disch_then (qspec_then `ARB` strip_assume_tac) >> gvs[] >>
  rename1 `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` >>
  rename1 `eval_phis t bb'.bb_instructions = OK phi'` >>
  fs[layout_canonical_run_def] >>
  rename1 `layout_driver_row C' fn fn' positions` >>
  `bb_well_formed bb` by
    (fs[EVERY_MEM, venomWfTheory.wf_function_def] >>
     fs[lookup_block_def] >> metis_tac[FIND_MEM]) >>
  fs[layout_driver_row_def] >>
  `s.vs_current_bb = t.vs_current_bb` by
    (fs[contextCodegenRelTheory.enters_block_def, frameControlAgreementTheory.control_agree_def] >>
     gvs[] >> imp_res_tac eval_phis_preserves_current_bb >> gvs[]) >>
  `layout_block_pair layout.cl_positions bb bb'
     (phi_prefix_length bb.bb_instructions)
     (phi_prefix_length bb'.bb_instructions)` by
    (irule layout_block_pair_phi_entry >> simp[] >>
     qpat_x_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` mp_tac >>
     fs[layout_stage_row_def, apply_context_concretize_layout_def,
        apply_concretize_layout_def] >>
     simp[concretize_positions_blocks, lookup_block_map_proof,
          concretize_positions_block_label] >>
     gvs[]) >>
  `MEM bb fn.fn_blocks` by
    (fs[lookup_block_def] >> metis_tac[FIND_MEM]) >>
  `layout_driver_row C' fn fn' layout.cl_positions` by
    (simp[layout_driver_row_def] >> metis_tac[]) >>
  `layout_canonical_block_witness D lo vs0 C C' q0 es qs ass qend q n bb
    (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) bb'
    (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions) (INL b) /\
   layout_paired_prefix_alias bb
    (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) bb'
    (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions)` by
    (irule layout_canonical_prefix_initialize >>
     gvs[layout_canonical_entry_def, layout_canonical_ready_def,
         layout_scoped_phi_link_def, layout_phase_begins_def,
         layout_phase_origin_def, layout_block_pair_def] >>
     imp_res_tac eval_phis_preserves_current_bb >> gvs[] >> metis_tac[]) >>
  qexists `b` >> simp[layout_canonical_EB_def] >>
  metis_tac[]
QED

Theorem layout_canonical_run_block_entry:
  layout_canonical_run D lo vs0 C C' q0 es qs ass qend q n fn s fn' t /\
  EVERY wf_function C.ctx_functions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK phi /\
  decoration_entry fn (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) q ==>
  ?bb' phi'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    eval_phis t bb'.bb_instructions = OK phi' /\
    layout_canonical_EB D lo vs0 C C' q0 es qs ass qend q n bb
      (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) bb'
      (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
Proof
  metis_tac[layout_canonical_run_block_entry_prefix]
QED

Theorem layout_canonical_jump_continue[local]:
  layout_completed_jump D lo vs0 C C' q0 es qs qend a inst j s t post tpost /\
  layout_driver_indexed es ass a /\ vs0.vs_allocas = FEMPTY /\
  MEM fn C.ctx_functions /\ layout_driver_row C' fn fn' positions /\
  a.lop_config = JointConfig stk PG G tn fn ci s oms om hs h /\
  a.lop_ids = birth::ids /\ a.lop_anns = (rp,rv)::saved /\
  a.lop_cursor < LENGTH es /\
  EL a.lop_cursor es = SOME (OriginBlock fuel post) /\
  EL (SUC a.lop_cursor) (q0::qs) =
    JointConfig stk PG G' tn' fn inst' sentry oms om' hs h' /\
  joint_transition C (JointConfig stk PG G tn fn ci s oms om hs h)
    (SOME (OriginBlock fuel post))
    (JointConfig stk PG G' tn' fn inst' sentry oms om' hs h') /\
  resolved_annotation_edge C a.lop_cursor a.lop_config (EL a.lop_cursor es)
    (EL (SUC a.lop_cursor) (q0::qs)) a.lop_ids a.lop_anns
    (EL (SUC a.lop_cursor) (lifetime_annotations 0 [0] es))
    (EL (SUC a.lop_cursor) ass) /\
  EVERY bb_well_formed fn.fn_blocks /\
  (!bb. MEM bb fn.fn_blocks ==>
    EVERY (\i. MEM i (fn_insts fn)) bb.bb_instructions) /\
  control_agree post tpost ==>
  layout_canonical_run D lo vs0 C C' q0 es qs ass qend
    (JointConfig stk PG G' tn' fn inst' sentry oms om' hs h')
    (SUC a.lop_cursor) fn post fn' tpost
Proof
  strip_tac >> drule layout_completed_jump_local >> strip_tac >>
  `layout_ordinary_trace vs0 C q0 es qs qend a s` by
    fs[layout_completed_jump_def, layout_ordinary_entry_def] >>
  qpat_x_assum `layout_ordinary_state _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[layout_jump_view_def, layout_ordinary_state_def] >> strip_tac >>
  fs[control_agree_def] >>
  drule_all (SRULE[] layout_run_block_state) >>
  disch_then (qspec_then `positions` strip_assume_tac) >>
  `enters_block fn post sentry` by
    (fs[joint_transition_block_iff] >> metis_tac[]) >>
  `enters_block fn' tpost tentry` by
    (fs[layout_driver_row_def, layout_stage_row_def,
        apply_context_concretize_layout_def, apply_concretize_layout_def,
        contextCodegenRelTheory.enters_block_def] >> gvs[] >> metis_tac[]) >>
  `layout_driver_indexed es ass b` by
    (fs[layout_driver_indexed_def, resolved_annotation_edge_def,
        layout_phase_canonical_def, frameActivationLifetimeTheory.lifetime_step_def] >>
     qpat_x_assum `resolved_annotation_update _ _ _ _ _` mp_tac >>
     simp[Once resolved_annotation_update_cases] >> strip_tac >> gvs[]) >>
  `control_agree sentry tentry` by
    (fs[contextCodegenRelTheory.enters_block_def, control_agree_def] >>
     gvs[] >> imp_res_tac eval_phis_preserves_current_bb >>
     imp_res_tac eval_phis_only_updates_vs_vars >>
     fs[venomStateTheory.venom_state_component_equality]) >>
  irule layout_canonical_run_intro >> goal_assum (drule_at Any) >> simp[] >>
  metis_tac[]
QED

(* Leaf of the canonical simulation contract, run-next: a non-halted OK block ending in a terminator, followed by
   the OriginBlock edge and the rest of the run. *)
Theorem layout_canonical_run_continue:
  vs0.vs_allocas = FEMPTY /\ EVERY wf_function C.ctx_functions /\
  es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  layout_canonical_run D lo vs0 C C' q0 es qs ass qend q n fn s fn' t /\
  layout_canonical_EB D lo vs0 C C' q0 es qs ass qend q n bb phi bb' tb /\
  layout_canonical_OB D lo vs0 C C' q0 es qs ass qend q n qm (n+LENGTH wb)
    bb phi bb' tb (OK post) (OK v) /\
  decorated_block C bb phi (OK post) q n wb qm db /\
  (?stk PG G tn i si oms om hs h.
    qm = JointConfig stk PG G tn fn i si oms om hs h /\
    active_inst fn i si /\ is_terminator i.inst_opcode) /\
  joint_transition C qm (SOME (OriginBlock fuel post)) qn /\
  decorated_run C fn post r qn (n+LENGTH wb+1) wr qe dr /\
  selected_segment C q0 path n q (wb++[(SOME (OriginBlock fuel post),qn)]++wr) qe ==>
  layout_canonical_run D lo vs0 C C' q0 es qs ass qend
    qn (n+LENGTH wb+1) fn post fn' v
Proof
  strip_tac >>
  qpat_x_assum `layout_canonical_EB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[layout_canonical_EB_def] >> reverse strip_tac
  >- (drule_all layout_decode_entry_cannot_finish_block >> simp[]) >>
  gvs[layout_canonical_OB_def] >> first_x_assum drule >> strip_tac >> gvs[] >>
  rule_assum_tac (PURE_REWRITE_RULE[APPEND_ASSOC, ADD_ASSOC]) >>
  drule_all (PURE_REWRITE_RULE[APPEND_ASSOC, ADD_ASSOC]
    selected_run_next_children) >> strip_tac >>
  `?birth ids rp rv saved. b.lop_ids = birth::ids /\ b.lop_anns = (rp,rv)::saved` by
    (fs[layout_completed_jump_def, layout_ordinary_entry_def, layout_ordinary_state_def] >>
     gvs[]) >>
  `u = si` by
    (fs[layout_completed_jump_def, layout_ordinary_entry_def, layout_ordinary_state_def,
        layout_phase_normalize_def] >> gvs[]) >> gvs[] >>
  `MEM fn C.ctx_functions /\ ?positions. layout_driver_row C' fn fn' positions` by
    (fs[layout_canonical_run_def] >> metis_tac[]) >>
  `EVERY bb_well_formed fn.fn_blocks /\
   (!bb. MEM bb fn.fn_blocks ==> EVERY (\i. MEM i (fn_insts fn)) bb.bb_instructions)` by
    (fs[EVERY_MEM, venomWfTheory.wf_function_def, fn_insts_def] >>
     conj_tac >- metis_tac[] >> metis_tac[MEM_fn_insts_blocks]) >>
  qpat_x_assum `!k. k < LENGTH path ==> _`
    (qspec_then `n + LENGTH wb` mp_tac) >> simp[] >> strip_tac >>
  fs[joint_transition_block_iff] >> gvs[] >>
  `n + (LENGTH wb + 1) = SUC b.lop_cursor` by simp[] >>
  pop_assum (fn th => once_rewrite_tac[th]) >>
  irule layout_canonical_jump_continue >>
  goal_assum (drule_at Any) >> simp[] >>
  fs[layout_driver_indexed_def, layout_phase_canonical_def] >>
  rule_assum_tac (PURE_REWRITE_RULE[GSYM ADD_ASSOC, GSYM ADD1]) >>
  pure_rewrite_tac[GSYM ADD_ASSOC, GSYM ADD1] >>
  fs[ADD_CLAUSES, joint_transition_block_iff] >>
  `FST (EL (n + LENGTH wb) path) = SOME (OriginBlock fuel post)` by
    metis_tac[EL_MAP] >> metis_tac[]
QED

(* The entry certificate follows the selected block edge; it needs no
   nonstatic assumption on the initial state. *)
Theorem layout_canonical_run_next_entry_certificate_bounded:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C qend /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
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
  selected_run_next_entry_certificate C C' q0 path
    (layout_canonical_EB D lo vs0 C C' q0 es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (events_OB C C' (layout_canonical_OB D lo vs0 C C' q0 es qs ass qend))
Proof
  strip_tac >> simp[selected_run_next_entry_certificate_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all layout_canonical_run_block_entry >> strip_tac >>
  qexistsl [`bb'`, `phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (simp[target_block_entry_def] >> metis_tac[]) >>
  gen_tac >> strip_tac >>
  qpat_x_assum `events_OB _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [events_OB_def]) >>
  `fn'.fn_name = fn.fn_name` by metis_tac[layout_canonical_run_fn_name] >>
  Cases_on `rb'` >> gvs[layout_canonical_OB_def, layout_canonical_result_def] >>
  qpat_x_assum `layout_canonical_EB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[layout_canonical_EB_def] >> reverse strip_tac
  >- (drule_all layout_decode_entry_cannot_finish_block >> simp[]) >>
  first_x_assum drule >> strip_tac >> gvs[] >>
  `joint_segment C q wb (JointConfig stk PG G tn fn i si oms om hs h)` by
    metis_tac[cj 2 frameFiniteJointDecorationTheory.decorated_execution_segment] >>
  `joint_segment C qn [] qn` by
    simp[frameFiniteJointDecorationTheory.joint_segment_def] >>
  `selected_segment C q0 path n q
     (wb ++ ([(SOME (OriginBlock fuel post),qn)] ++ [])) qn` by
    (pure_rewrite_tac[APPEND_NIL] >> first_assum ACCEPT_TAC) >>
  drule_all selected_segment_edge >> strip_tac >>
  `?birth ids rp rv saved. b.lop_ids = birth::ids /\ b.lop_anns = (rp,rv)::saved` by
    (fs[layout_completed_jump_def, layout_ordinary_entry_def, layout_ordinary_state_def] >>
     gvs[]) >>
  `u = si` by
    (fs[layout_completed_jump_def, layout_ordinary_entry_def, layout_ordinary_state_def,
        layout_phase_normalize_def] >> gvs[]) >> gvs[] >>
  `MEM fn C.ctx_functions /\ ?positions. layout_driver_row C' fn fn' positions` by
    (fs[layout_canonical_run_def] >> metis_tac[]) >>
  `EVERY bb_well_formed fn.fn_blocks /\
   (!bb. MEM bb fn.fn_blocks ==> EVERY (\i. MEM i (fn_insts fn)) bb.bb_instructions)` by
    (fs[EVERY_MEM, venomWfTheory.wf_function_def, fn_insts_def] >>
     conj_tac >- metis_tac[] >> metis_tac[MEM_fn_insts_blocks]) >>
  qpat_x_assum `!k. k < LENGTH path ==> _`
    (qspec_then `n + LENGTH wb` mp_tac) >> simp[] >> strip_tac >>
  fs[joint_transition_block_iff] >> gvs[] >>
  `finite_block C bb
     (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) (OK post)` by
    metis_tac[cj 2 frameFiniteJointDecorationTheory.decorated_execution_erases] >>
  `~v.vs_halted` by
    metis_tac[frameFiniteControlTheory.finite_execution_block_endpoint] >>
  simp[] >> (
    `n + (LENGTH wb + 1) = SUC b.lop_cursor` by simp[] >>
    pop_assum (fn th => once_rewrite_tac[th]) >>
    irule layout_canonical_jump_continue >>
    goal_assum (drule_at Any) >> simp[] >>
    fs[layout_driver_indexed_def, layout_phase_canonical_def] >>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE[GSYM ADD_ASSOC, GSYM ADD1]) >>
    pure_rewrite_tac[GSYM ADD_ASSOC, GSYM ADD1] >>
    fs[ADD_CLAUSES, joint_transition_block_iff] >>
    `FST (EL (n + LENGTH wb) path) = SOME (OriginBlock fuel post)` by
      metis_tac[EL_MAP] >> metis_tac[])
QED
Theorem layout_canonical_run_next_entry_certificate:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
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
  selected_run_next_entry_certificate C C' q0 path
    (layout_canonical_EB D lo vs0 C C' q0 es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (events_OB C C' (layout_canonical_OB D lo vs0 C C' q0 es qs ass qend))
Proof
  strip_tac >>
  imp_res_tac layout_cut_safe_implies_of >>
  imp_res_tac (MATCH_MP listTheory.EVERY_MONOTONIC (Q.GEN `fn` fn_ptr_ok_concretize_ptr_ok)) >>
  imp_res_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >> irule (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] layout_canonical_run_next_entry_certificate_bounded)) >> metis_tac[]
QED

Theorem layout_canonical_run_next_certificate_fuel_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C qend /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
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
  selected_run_next_certificate_fuel C C' q0 path
    (layout_canonical_EB D lo vs0 C C' q0 es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (events_OB C C' (layout_canonical_OB D lo vs0 C C' q0 es qs ass qend))
    (events_OutR C C' (layout_canonical_OutR D lo vs0 C C' q0 es qs ass qend))
Proof
  strip_tac >> pure_rewrite_tac[selected_run_next_certificate_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all layout_canonical_run_block_entry >> strip_tac >>
  qexistsl [`bb'`, `phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions`] >>
  (conj_tac >- first_assum ACCEPT_TAC) >> gen_tac >> strip_tac >>
  qpat_x_assum `events_OB _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [events_OB_def]) >>
  Cases_on `rb'` >> gvs[layout_canonical_OB_def, layout_canonical_result_def] >>
  qpat_x_assum `layout_canonical_EB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[layout_canonical_EB_def] >> reverse strip_tac
  >- (drule_all layout_decode_entry_cannot_finish_block >> simp[]) >>
  first_x_assum drule >> strip_tac >> gvs[] >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE[APPEND_ASSOC, ADD_ASSOC]) >>
  drule_all (PURE_REWRITE_RULE[APPEND_ASSOC, ADD_ASSOC]
    selected_run_next_children) >> strip_tac >>
  `?birth ids rp rv saved. b.lop_ids = birth::ids /\ b.lop_anns = (rp,rv)::saved` by
    (fs[layout_completed_jump_def, layout_ordinary_entry_def, layout_ordinary_state_def] >>
     gvs[]) >>
  `u = si` by
    (fs[layout_completed_jump_def, layout_ordinary_entry_def, layout_ordinary_state_def,
        layout_phase_normalize_def] >> gvs[]) >> gvs[] >>
  `MEM fn C.ctx_functions /\ ?positions. layout_driver_row C' fn fn' positions` by
    (fs[layout_canonical_run_def] >> metis_tac[]) >>
  `EVERY bb_well_formed fn.fn_blocks /\
   (!bb. MEM bb fn.fn_blocks ==> EVERY (\i. MEM i (fn_insts fn)) bb.bb_instructions)` by
    (fs[EVERY_MEM, venomWfTheory.wf_function_def, fn_insts_def] >>
     conj_tac >- metis_tac[] >>
     metis_tac[MEM_fn_insts_blocks]) >>
  qpat_x_assum `!k. k < LENGTH path ==> _`
    (qspec_then `n + LENGTH wb` mp_tac) >> simp[] >> strip_tac >>
  fs[joint_transition_block_iff] >> gvs[] >>
  qexists `v` >> conj_tac >- (
    `n + (LENGTH wb + 1) = SUC b.lop_cursor` by simp[] >>
    pop_assum (fn th => once_rewrite_tac[th]) >>
    irule layout_canonical_jump_continue >>
    goal_assum (drule_at Any) >> simp[] >>
    fs[layout_driver_indexed_def, layout_phase_canonical_def] >>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE[GSYM ADD_ASSOC, GSYM ADD1]) >>
    pure_rewrite_tac[GSYM ADD_ASSOC, GSYM ADD1] >>
    fs[ADD_CLAUSES, joint_transition_block_iff] >>
    `FST (EL (n + LENGTH wb) path) = SOME (OriginBlock fuel post)` by
      metis_tac[EL_MAP] >> metis_tac[]) >>
  strip_tac >>
  qpat_x_assum `events_OutR _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [events_OutR_def]) >>
  `finite_block C bb
     (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) (OK post)` by
    metis_tac[cj 2 frameFiniteJointDecorationTheory.decorated_execution_erases] >>
  `~v.vs_halted` by
    metis_tac[frameFiniteControlTheory.finite_execution_block_endpoint] >>
  `fn'.fn_name = fn.fn_name` by metis_tac[layout_canonical_run_fn_name] >>
  `run_events_agree C C' fn s fn' t
     (run_blocks (SUC k) C fn s) (run_blocks k C' fn' v)` by
    (irule run_events_agree_next >> metis_tac[]) >>
  pure_rewrite_tac[selected_run_match_fuel_def, events_OutR_def, layout_canonical_OutR_def] >>
  qexists `run_blocks k C' fn' v` >> conj_tac
  >- (`~v.vs_halted` by
        metis_tac[frameFiniteControlTheory.finite_execution_block_endpoint] >>
      simp[Once run_blocks_def, run_block_def]) >>
  conj_tac
  >- (irule finite_step_run_next >> goal_assum (drule_at Any) >>
      metis_tac[frameFiniteControlTheory.finite_execution_block_endpoint]) >>
  qpat_x_assum `layout_canonical_OutR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[layout_canonical_OutR_def, LENGTH_APPEND, LENGTH, ADD_ASSOC] >>
  simp[]
QED

Theorem layout_canonical_run_next_certificate_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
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
  selected_run_next_certificate_fuel C C' q0 path
    (layout_canonical_EB D lo vs0 C C' q0 es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (events_OB C C' (layout_canonical_OB D lo vs0 C C' q0 es qs ass qend))
    (events_OutR C C' (layout_canonical_OutR D lo vs0 C C' q0 es qs ass qend))
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL layout_canonical_run_next_certificate_fuel_headroom_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  mp_tac (Q.INST [`n` |-> `ncut`, `q` |-> `qend`] layout_cut_safe_implies_of) >>
  mp_tac (Q.INST [`l` |-> `C.ctx_functions`] (MATCH_MP listTheory.EVERY_MONOTONIC (Q.GEN `fn` fn_ptr_ok_concretize_ptr_ok))) >>
  tautLib.TAUT_TAC
QED

val _ = export_theory();
