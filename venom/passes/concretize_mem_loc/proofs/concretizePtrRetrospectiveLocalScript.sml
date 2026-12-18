Theory concretizePtrRetrospectiveLocal
Ancestors concretizePtrProtectedLivesets concretizePtrLayoutOutput
  concretizePtrStoreCoverage concretizePtrWriteFootprint concretizePtrOwnerPath
  concretizePtrChronologicalHistory concretizeMemLocDefs ptrDiscipline
  o1PassContract basePtrDefs list indexedLists finite_map venomInst
  contextCodegenRel arithmetic pred_set staticLayoutDefs
  concretizeAnalysisBoundary staticLayoutAllocatorProofs

Theorem ptr_active_write_liveset:
  active_inst fn inst st /\
  MEM a (find_base_allocas_opt bp (inst_write_op inst)) /\
  ~allocation_is_dynamic (dfg_build_function fn) a ==>
  ?xs. FLOOKUP (context_mem_livesets fuel ctx fn bp (cfg_analyze fn)) a = SOME xs /\
    MEM (st.vs_current_bb,st.vs_inst_idx) xs
Proof
  simp[active_inst_def] >> strip_tac >>
  `MEM (st.vs_inst_idx,inst)
    (MAPi (\i inst. (i,inst)) bb.bb_instructions)` by simp[MEM_MAPi] >>
  qpat_x_assum `bb.bb_label = _` (SUBST_ALL_TAC o SYM) >>
  pure_rewrite_tac[context_mem_livesets_def, LET_THM] >> BETA_TAC >>
  irule ptr_fuel_liveness_covers_write >>
  simp[find_base_allocas_opt_static_ptrs] >> metis_tac[]
QED
