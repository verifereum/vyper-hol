Theory concretizeLocalBlockEnd
Ancestors
  concretizePtrRow
  concretizeBlockEnd concretizeAnalysisUsedDemand concretizeAnalysisLivenessProduction
  concretizeAnalysisLivenessPaths concretizeAnalysisLivenessTransfer
  concretizeAnalysisStoreMark concretizeAnalysisMetadataSchedule concretizeStageLookup
  concretizePtrExecutedCoverage concretizePtrStagePlacements concretizePtrOrdering
  concretizePtrTaggedOrigins concretizePtrProductionCoverage concretizeAnalysisScanCoverage
  concretizeAnalysisWriteSafety concretizeAnalysisBoundary
  concretizeMemLocDefs o1PassContract venomWf venomInst venomPassSchedule venomPassDispatcher
  contextCodegenRel contextActiveInstProps basePtrDefs memLocDefs ptrDiscipline
  enumeral finite_map list pair pred_set

Theorem concretize_active_local_liveset:
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  (MEM a (find_base_allocas_opt (ml_static_ptrs (dfg_build_function fn) bpr)
           (inst_write_op inst)) \/
   (!mems. ml_read_gen a (ml_static_ptrs (dfg_build_function fn) bpr) mems inst /\
           ml_used_gen a (ml_static_ptrs (dfg_build_function fn) bpr) mems inst)) ==>
  ?uses. FLOOKUP (context_mem_livesets (concretize_memloc_fuel fn) ctx fn bpr
                   (cfg_analyze fn)) a = SOME uses /\
         MEM (s.vs_current_bb,s.vs_inst_idx) uses
Proof
  rpt gen_tac >> strip_tac
  >- (simp[context_mem_livesets_def, mem_liveness_analyze_fuel_def] >>
      pairarg_tac >> gvs[active_inst_def] >>
      qpat_assum `bb.bb_label = _` (fn th => once_rewrite_tac[GSYM th]) >>
      irule ml_mark_stores_live_write_at >> simp[]) >>
  qabbrev_tac `mems = \nm. incr_ssort alloc_to (MAP FST (callee_mems_used ctx nm))` >>
  qabbrev_tac `sizes = \a. if context_alloca_size fn (imported_mems_used ctx fn) a = 0
    then NONE else SOME (context_alloca_size fn (imported_mems_used ctx fn) a)` >>
  Cases_on `ml_iterate_fuel (concretize_memloc_fuel fn)
              (ml_static_ptrs (dfg_build_function fn) bpr) mems sizes
              [] (cfg_analyze fn) fn FEMPTY FEMPTY` >>
  rename1 `ml_iterate_fuel _ _ _ _ _ _ _ _ _ = (la,us)` >>
  `!nm. OL alloc_to (mems nm)` by simp[Abbr `mems`, ptr_incr_ssort_ordered] >>
  `MEM a (ml_lookup la (s.vs_current_bb,s.vs_inst_idx)) /\
   MEM a (ml_lookup us (s.vs_current_bb,s.vs_inst_idx))` by
    (gvs[active_inst_def] >>
     metis_tac[ml_production_liveat_generation, ml_production_used_generation, OL]) >>
  irule context_liveset_intersection >>
  reverse conj_tac >- (qexists_tac `inst` >> simp[]) >>
  qexistsl_tac [`la`, `us`] >> fs[Abbr `mems`, Abbr `sizes`]
QED

Triviality mem_read_offset_operand:
  mem_read_ops inst = SOME ops ==> MEM ops.iao_ofst inst.inst_operands
Proof
  Cases_on `inst.inst_opcode` >> simp[mem_read_ops_def] >>
  rpt (CASE_TAC >> fs[]) >> strip_tac >> gvs[] >>
  metis_tac[MEM_REVERSE, MEM]
QED

Theorem concretize_tagged_local_liveset:
  ptr_source_ownership vs C h a tokens registry births PT TG saved /\
  wf_function a.po_fn /\ all_reachable a.po_fn /\ ssa_form a.po_fn /\
  pre_fmp_syntax_ok a.po_fn /\
  ~allocation_is_dynamic (dfg_build_function a.po_fn) (Allocation aid) /\
  fn_inst_wf a.po_fn /\ EVERY inst_wf (fn_insts a.po_fn) /\
  fn_concretize_ptr_ok P a.po_fn /\ active_inst a.po_fn a.po_inst a.po_state /\
  FLOOKUP TG v = SOME (HD tokens,aid) /\ ops.iao_ofst = Var v /\
  (mem_read_ops a.po_inst = SOME ops \/ mem_write_ops a.po_inst = SOME ops) ==>
  ?uses. FLOOKUP (context_mem_livesets (concretize_memloc_fuel a.po_fn) ctx a.po_fn
    (bp_analyze_fuel (concretize_memloc_fuel a.po_fn) (cfg_analyze a.po_fn) a.po_fn)
    (cfg_analyze a.po_fn)) (Allocation aid) = SOME uses /\
    MEM (a.po_state.vs_current_bb,a.po_state.vs_inst_idx) uses
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!n. n < LENGTH PT ==> EL n PT <> SOME (HD tokens,aid)` by
    (rpt strip_tac >>
     `MEM (SOME (HD tokens,aid)) PT` by metis_tac[EL_MEM] >>
     drule_all ptr_source_params_fresh_current >> simp[]) >>
  `v IN pointer_derived_vars a.po_fn (ptr_bp_alloc_roots a.po_fn aid)` by
    (irule (INST_TYPE [alpha |-> ``:num``] ptr_tag_roots_local_wf) >> simp[] >>
     qexistsl_tac [`PT`, `TG`, `HD tokens`] >>
     simp[] >> metis_tac[ptr_source_tag_roots_current]) >>
  mp_tac (Q.INST [`fn` |-> `a.po_fn`, `cfg` |-> `cfg_analyze a.po_fn`]
    ptr_bp_production_coverage) >>
  (impl_tac >- simp[bp_scan_production_complete]) >> strip_tac >>
  qabbrev_tac `bpr = bp_analyze_fuel (concretize_memloc_fuel a.po_fn)
    (cfg_analyze a.po_fn) a.po_fn` >>
  `MEM (Allocation aid) (find_base_allocas
      (ml_static_ptrs (dfg_build_function a.po_fn) bpr) (Var v))` by
    (simp[GSYM bp_bases_find_base_allocas, bp_bases_def, MEM_MAP,
          ml_static_ptrs_lookup, MEM_FILTER] >>
     qexists_tac `Ptr (Allocation aid) off` >>
     simp[ptr_base_def]) >>
  irule concretize_active_local_liveset >>
  simp[] >> qexists_tac `a.po_inst` >> simp[] >>
  qpat_x_assum `mem_read_ops _ = _ \/ _` (DISJ_CASES_THEN assume_tac)
  >- (`MEM (Var v) a.po_inst.inst_operands` by metis_tac[mem_read_offset_operand] >>
      simp[ml_read_gen_def, inst_read_op_def, find_base_allocas_opt_def,
           ml_used_gen_def, ml_operand_gen_def] >> metis_tac[]) >>
  simp[inst_write_op_def, find_base_allocas_opt_def]
QED

Theorem concretize_local_live_block_end:
  MEM bb fn.fn_blocks /\
  static_alloca_items fn = SOME items /\ MEM (a,sz) items /\
  FLOOKUP (context_mem_livesets fuel ctx fn
             (bp_analyze_fuel fuel (cfg_analyze fn) fn) (cfg_analyze fn)) a = SOME uses /\
  MEM (bb.bb_label,idx) uses ==>
  ?bound. FLOOKUP (concretize_entry_block_ends fuel ctx reserved layout fn)
                   bb.bb_label = SOME bound /\
          THE (FLOOKUP layout.cl_positions a) + sz <= bound
Proof
  strip_tac >>
  drule concretize_entry_block_ends_lookup >>
  disch_then (qspecl_then [`reserved`, `layout`, `fuel`, `ctx`]
    (qx_choose_then `bound` strip_assume_tac)) >>
  qexists_tac `bound` >> asm_rewrite_tac[] >>
  qpat_assum `!a p sz uses. _`
    (qspecl_then [`a`, `THE (FLOOKUP layout.cl_positions a)`, `sz`, `uses`] irule) >>
  simp[EXISTS_MEM] >>
  qexists_tac `(bb.bb_label,idx)` >> simp[]
QED
