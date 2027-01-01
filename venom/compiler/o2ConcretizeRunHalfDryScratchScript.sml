Theory o2ConcretizeRunHalfDryScratch
Ancestors
  o2ConcretizeInputsScratch o2ConcretizeCutScratch o1SafeUptoOf o1SafeUpto
  o1PassContract o2PassContract o2FnRowCheck concretizePtrRow
  concretizeAnalysisMetadataSchedule[qualified] concretizeStageShape
  ptrDiscipline gasEvents venomState venomInst venomPassSchedule list rich_list
  passSimulationDefs frameDecoratedEndpoints frameFiniteJointDecoration
  frameFiniteExecution concretizeLayoutCutSafe gasCount venomExecSemantics
  unitMemInv

Theorem cml_cut_stage_assembly:
  ^(concl (SPEC_ALL cml_cut_stage))
Proof
  strip_tac >> conj_tac
  >- (`reserved_intervals_wf C.ctx_global_reserved` by fs[o2_safe_cut_def] >>
      `?eom. max_live_eom C' = SOME eom` by
        metis_tac[concretize_stage_max_live_eom] >>
      qexists_tac `eom` >> simp[] >>
      `o1_ptr_safe_upto_of o2_ptr_ok D lo n C vs` by
        (fs[o2_safe_cut_def, o1_ptr_safe_upto_of_def,
            ptr_discipline_upto_of_def, ptr_run_where_def, EVERY_MEM] >>
         metis_tac[]) >>
      `mem_inv (\ctx fn inst s. gas_cut n vs s ==>
           dload_headroom_ok ctx fn inst s) C vs /\
       (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
          raw_mem_ok C fn inst s /\ dload_offset_ok C fn inst s)` by
        (fs[o2_safe_cut_def, mem_inv_raw_reachable] >> metis_tac[]) >>
      `o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
       code_layout_valid vs` by fs[o1_run_state_ok_def] >>
      irule concretize_cut_static_row >> metis_tac[]) >>
  metis_tac[concretize_cut_runs_agree]
QED
