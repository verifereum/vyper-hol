Theory concretizeLayoutPositions
Ancestors
  o2PassContract[qualified]
  o2ConcretizeSharedPilotScratch
  concretizeAnalysisRuntimeItems concretizeLayoutNumericSchedule
  concretizeLayoutMetadataSchedule concretizeAnalysisMetadataSchedule
  concretizeAnalysisMetadataOwnership concretizeLayoutMetadata
  concretizeAnalysisCollection staticLayoutAllocatorProofs
  ctxLookupAgreeHelpers contextCodegenRel o1PassContract o1ScheduleDecomp o1ScheduleDecompHelpers
  venomWf venomInst ptrDiscipline staticLayoutDefs frameJointTrace concretizePtrStageBounds
  list pair finite_map words

Definition concretize_positions_def:
  concretize_positions C' owner aid =
    case lookup_function owner.fn_name C'.ctx_functions of
      NONE => 0
    | SOME out =>
        case FIND (\(a,p,sz). a = Allocation aid) out.fn_mems_used of
          NONE => 0
        | SOME (a,p,sz) => p
End

Theorem concretize_positions_lookup:
  lookup_function owner.fn_name C'.ctx_functions = SOME out /\
  FIND (\(a,p,sz). a = Allocation aid) out.fn_mems_used =
    SOME (Allocation aid,p,sz) ==>
  concretize_positions C' owner aid = p
Proof
  simp[concretize_positions_def]
QED

Theorem concretize_positions_static_item:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ MEM owner C.ctx_functions /\
  static_alloca_items owner = SOME items /\ MEM (Allocation aid,sz) items ==>
  canonical_metadata C C' (Allocation aid) (concretize_positions C' owner aid) sz
Proof
  strip_tac >>
  `lookup_function owner.fn_name C.ctx_functions = SOME owner` by
    (gvs[o2PassContractTheory.o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def,
         lookup_function_member_iff]) >>
  drule_all concretize_stage_lookup >> strip_tac >>
  `owner.fn_eom = NONE` by gvs[EVERY_MEM] >>
  drule_all concretize_context_rebuilds_metadata >> strip_tac >>
  `out.fn_mems_used =
    (apply_context_concretize_layout observed.cu_context layout owner).fn_mems_used` by
    (Cases_on `observed.cu_context.ctx_entry = SOME owner.fn_name` >> gvs[]) >>
  `ALL_DISTINCT (MAP FST items)` by metis_tac[static_alloca_items_ALL_DISTINCT] >>
  drule_all (Q.INST [`ctx` |-> `observed.cu_context`, `layout` |-> `layout`]
    context_layout_own_find) >> strip_tac >>
  `concretize_positions C' owner aid = THE (FLOOKUP layout.cl_positions (Allocation aid))` by
    metis_tac[concretize_positions_lookup] >>
  simp[canonical_metadata_def] >>
  qexistsl_tac [`owner`, `items`, `out`] >>
  simp[]
QED

Theorem concretize_positions_activation_cache_static[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  joint_config_reachable vs0 C q /\ activation_cache q d owner aid (b,sz) ==>
  canonical_metadata C C' (Allocation aid) (concretize_positions C' owner aid) sz
Proof
  strip_tac >>
  `MEM owner C.ctx_functions` by metis_tac[activation_cache_source_owner] >>
  drule_all activation_cache_source_static_item_static >> strip_tac >>
  metis_tac[concretize_positions_static_item]
QED

Theorem concretize_positions_activation_cache:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  joint_config_reachable vs0 C q /\ activation_cache q d owner aid (b,sz) ==>
  canonical_metadata C C' (Allocation aid) (concretize_positions C' owner aid) sz
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL concretize_positions_activation_cache_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  tautLib.TAUT_TAC
QED

Theorem concretize_positions_activation_numeric_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  joint_config_reachable vs0 C q /\ activation_cache q d owner aid (b,sz) ==>
  concretize_positions C' owner aid + sz < dimword (:256) /\
  (0 < sz ==> EVERY (reserved_intervals_disjoint
    (concretize_positions C' owner aid,sz)) C.ctx_global_reserved)
Proof
  strip_tac >> drule_all concretize_positions_activation_cache_static >> strip_tac >>
  metis_tac[concretize_canonical_numeric]
QED

Theorem concretize_positions_activation_numeric:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  joint_config_reachable vs0 C q /\ activation_cache q d owner aid (b,sz) ==>
  concretize_positions C' owner aid + sz < dimword (:256) /\
  (0 < sz ==> EVERY (reserved_intervals_disjoint
    (concretize_positions C' owner aid,sz)) C.ctx_global_reserved)
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL concretize_positions_activation_numeric_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  tautLib.TAUT_TAC
QED

Theorem reserved_positive_position_lower_bound:
  fixed_region_reserved lo C /\ 0 < sz /\
  EVERY (reserved_intervals_disjoint (p,sz)) C.ctx_global_reserved ==>
  lo <= p
Proof
  simp[fixed_region_reserved_def, EVERY_MEM, FORALL_PROD,
       reserved_intervals_disjoint_def] >>
  rpt strip_tac >> Cases_on `p < lo` >> simp[] >>
  first_x_assum drule >> strip_tac >>
  first_x_assum drule >> decide_tac
QED

Theorem concretize_positions_activation_lower_bound_static[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\ fixed_region_reserved lo C /\
  joint_config_reachable vs0 C q /\ activation_cache q d owner aid (b,sz) /\
  0 < sz ==> lo <= concretize_positions C' owner aid
Proof
  strip_tac >> drule_all concretize_positions_activation_numeric_static >> strip_tac >>
  irule reserved_positive_position_lower_bound >> metis_tac[]
QED

Theorem concretize_positions_activation_lower_bound:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\ fixed_region_reserved lo C /\
  joint_config_reachable vs0 C q /\ activation_cache q d owner aid (b,sz) /\
  0 < sz ==> lo <= concretize_positions C' owner aid
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL concretize_positions_activation_lower_bound_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  tautLib.TAUT_TAC
QED

Theorem concretize_positions_trace_cache_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\ fixed_region_reserved lo C /\
  joint_trace vs0 C q0 es qs q /\ k <= LENGTH es /\
  activation_cache (EL k (q0::qs)) d owner aid (b,sz) ==>
  canonical_metadata C C' (Allocation aid) (concretize_positions C' owner aid) sz /\
  (0 < sz ==> lo <= concretize_positions C' owner aid)
Proof
  strip_tac >>
  `LENGTH es = LENGTH qs` by metis_tac[joint_trace_def, joint_chain_length] >>
  `k < LENGTH (q0::qs)` by simp[] >>
  `joint_config_reachable vs0 C (EL k (q0::qs))` by
    (drule joint_trace_prefix_reachable >> strip_tac >>
     Cases_on `k` >> fs[EVERY_EL]) >>
  metis_tac[concretize_positions_activation_cache_static,
            concretize_positions_activation_lower_bound_static]
QED

Theorem concretize_positions_trace_cache:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\ fixed_region_reserved lo C /\
  joint_trace vs0 C q0 es qs q /\ k <= LENGTH es /\
  activation_cache (EL k (q0::qs)) d owner aid (b,sz) ==>
  canonical_metadata C C' (Allocation aid) (concretize_positions C' owner aid) sz /\
  (0 < sz ==> lo <= concretize_positions C' owner aid)
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL concretize_positions_trace_cache_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  tautLib.TAUT_TAC
QED

(* A live cache's relocated slot ends below the stage's live memory end. *)
Theorem concretize_positions_cache_room_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\ fixed_region_reserved lo C /\
  callee_first names C.ctx_functions /\ max_live_eom C' = SOME eom /\
  joint_trace vs0 C q0 es qs q /\ k <= LENGTH es /\
  activation_cache (EL k (q0::qs)) d owner aid (b,sz) ==>
  concretize_positions C' owner aid + sz <= eom
Proof
  strip_tac >>
  drule_all concretize_positions_trace_cache_static >> strip_tac >>
  fs[canonical_metadata_def] >>
  qpat_x_assum `FIND _ _ = _` (assume_tac o MATCH_MP FIND_MEM) >>
  qpat_x_assum `lookup_function _ C'.ctx_functions = _`
    (assume_tac o MATCH_MP lookup_function_MEM) >>
  drule_all ptr_stage_mems_endpoint_bound >> simp[]
QED

Theorem concretize_positions_cache_room:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\ fixed_region_reserved lo C /\
  callee_first names C.ctx_functions /\ max_live_eom C' = SOME eom /\
  joint_trace vs0 C q0 es qs q /\ k <= LENGTH es /\
  activation_cache (EL k (q0::qs)) d owner aid (b,sz) ==>
  concretize_positions C' owner aid + sz <= eom
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL concretize_positions_cache_room_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  tautLib.TAUT_TAC
QED
