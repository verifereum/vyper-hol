Theory concretizeAnalysisUsedDemand
Ancestors o1SafeUptoOf
  o2PassContract[qualified]
  ptrSafeRun[qualified] concretizeLayoutCutSafe o1SafeUpto concretizeAnalysisTemporalDemand concretizeAnalysisIncomingDemand
  concretizeAnalysisImportedDemand concretizeAnalysisLivenessPaths
  concretizePtrOrdering concretizeMemLocDefs frameJointTrace frameActivationCache
  contextCodegenRel venomWf finite_map list pred_set enumeral o1PassContract
  frameOriginHistory frameOriginReachable frameAllocationOwnership frameJointTransition
  concretizeAnalysisScanCoverage ptrDiscipline concretizeAnalysisLivenessTransfer
  concretizeAnalysisWriteSafety frameHistoryCfg
  concretizePtrRow

(* The only conversion from analysis facts to the executable allocator input. *)
Theorem context_liveset_intersection:
  ml_iterate_fuel (concretize_memloc_fuel fn)
    (ml_static_ptrs (dfg_build_function fn) bp)
    (\nm. incr_ssort alloc_to (MAP FST (callee_mems_used ctx nm)))
    (\a. if context_alloca_size fn (imported_mems_used ctx fn) a = 0 then NONE
         else SOME (context_alloca_size fn (imported_mems_used ctx fn) a))
    [] (cfg_analyze fn) fn FEMPTY FEMPTY = (la,us) /\
  active_inst fn inst s /\
  MEM a (ml_lookup la (s.vs_current_bb,s.vs_inst_idx)) /\
  MEM a (ml_lookup us (s.vs_current_bb,s.vs_inst_idx)) ==>
  ?addrs. FLOOKUP (context_mem_livesets (concretize_memloc_fuel fn)
    ctx fn bp (cfg_analyze fn)) a = SOME addrs /\
    MEM (s.vs_current_bb,s.vs_inst_idx) addrs
Proof
  strip_tac >>
  simp[context_mem_livesets_def, mem_liveness_analyze_fuel_def] >>
  gvs[active_inst_def] >>
  qpat_x_assum `bb.bb_label = _` (fn th => fs[GSYM th]) >>
  irule ml_production_marked_membership >> simp[] >>
  goal_assum (drule_at (Pat `ml_iterate_fuel _ _ _ _ _ _ _ _ _ = _`)) >>
  simp[ptr_incr_ssort_ordered, OL]
QED

Theorem activation_context_liveset_intersection:
  ml_iterate_fuel (concretize_memloc_fuel fn)
    (ml_static_ptrs (dfg_build_function fn) bp)
    (\nm. incr_ssort alloc_to (MAP FST (callee_mems_used ctx nm)))
    (\a. if context_alloca_size fn (imported_mems_used ctx fn) a = 0 then NONE
         else SOME (context_alloca_size fn (imported_mems_used ctx fn) a))
    [] (cfg_analyze fn) fn FEMPTY FEMPTY = (la,us) /\
  activation_location q d fn p /\
  MEM a (ml_lookup la p) /\ MEM a (ml_lookup us p) ==>
  ?addrs. FLOOKUP (context_mem_livesets (concretize_memloc_fuel fn)
    ctx fn bp (cfg_analyze fn)) a = SOME addrs /\ MEM p addrs
Proof
  Cases_on `q` >> simp[activation_location_def] >> rpt strip_tac >>
  gvs[] >> metis_tac[context_liveset_intersection]
QED

Theorem joint_local_write_used_generator:
  joint_config_reachable vs0 ctx
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  o1_ctx_shape_at ShapeO2 ctx /\ ptr_discipline_upto_of F fn_concretize_ptr_ok lo ncut ctx vs0 /\
  EVERY pre_fmp_syntax_ok ctx.ctx_functions /\
  EVERY ssa_form ctx.ctx_functions /\ EVERY all_reachable ctx.ctx_functions /\
  mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var u /\
  FLOOKUP om u = SOME (OriginLocal aid,site) ==>
  ml_used_gen (Allocation aid)
    (bp_analyze_fuel (concretize_memloc_fuel fn) (cfg_analyze fn) fn) mems inst
Proof
  strip_tac >> gvs[joint_config_reachable_def] >>
  drule joint_origin_history_erasure >> strip_tac >>
  `EVERY wf_function ctx.ctx_functions` by
    gvs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_components, EVERY_MEM] >>
  `MEM fn ctx.ctx_functions` by
    (drule joint_origin_history_projection >> strip_tac >>
     metis_tac[frame_history_cfg_invariant]) >>
  `wf_function fn /\ all_reachable fn /\ pre_fmp_syntax_ok fn /\ ssa_form fn /\
   EVERY wf_function ctx.ctx_functions` by
    gvs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_components, EVERY_MEM] >>
  `Allocation aid IN bp_bases
    (bp_analyze_fuel (concretize_memloc_fuel fn) (cfg_analyze fn) fn) u` by
    (irule origin_frame_current_production_coverage >>
     fs[layout_cut_safe_of_def, ptr_discipline_upto_of_def] >>
     `EVERY (fn_concretize_ptr_ok P) ctx.ctx_functions` by
       (fs[EVERY_MEM] >> metis_tac[fn_ptr_ok_concretize_ptr_ok]) >>
     goal_assum (drule_at Any) >> metis_tac[]) >>
  `MEM (Var u) inst.inst_operands` by metis_tac[write_ops_operand] >>
  simp[ml_used_gen_def, ml_operand_gen_def] >>
  disj1_tac >> qexists_tac `Var u` >> gvs[bp_bases_find_base_allocas]
QED
