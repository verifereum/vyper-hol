Theory concretizeInvokeBlockEnd
Ancestors
  o2PassContract[qualified]
  concretizeBlockEnd concretizeAnalysisImportedDemand concretizePtrImportCoverage
  concretizeAnalysisMetadataSchedule concretizeStageLookup
  concretizePtrStackImports concretizePtrStagePlacements concretizePtrOwnerPath
  concretizeMemLocDefs o1PassContract venomWf venomInst venomPassSchedule
  venomPassDispatcher contextCodegenRel contextActiveInstProps fmpAnalysisProps
  ptrDiscipline unitTransformDefs finite_map list

Theorem concretize_stage_invoke_import_block_end:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  C.ctx_entry = SOME entry /\
  lookup_function entry C.ctx_functions = SOME caller /\
  lookup_function entry C'.ctx_functions = SOME caller' /\
  wf_function caller /\ all_reachable caller /\ active_inst caller invoke s /\
  invoke.inst_opcode = INVOKE /\ invoke.inst_operands = Label nm :: ops /\
  lookup_function nm C'.ctx_functions = SOME callee /\
  MEM (a,p,sz) callee.fn_mems_used ==>
  ?bound. FLOOKUP caller'.fn_bb_eom s.vs_current_bb = SOME bound /\ p + sz <= bound
Proof
  strip_tac >>
  drule_all ctx_pass_stage_lookup >> strip_tac >>
  `concretize_function_fuel_in_context (concretize_memloc_fuel caller)
     observed.cu_context C.ctx_global_reserved caller = SOME caller'` by
    gvs[fn_pass_step_def, AllCaseEqs()] >>
  `caller.fn_eom = NONE /\ caller.fn_name = entry` by
    (fs[EVERY_MEM] >> metis_tac[venomInstTheory.lookup_function_MEM, lookup_function_name]) >>
  drule_all concretize_context_rebuilds_metadata >> strip_tac >>
  `MEM invoke (fn_insts caller)` by metis_tac[active_inst_mem_fn_insts] >>
  drule_all ptr_stage_invoke_import_tuple >> disch_tac >>
  `MEM nm (fn_invoke_targets caller)` by
    (simp[concretizeAnalysisMetadataOwnershipTheory.invoke_target_instruction] >>
     metis_tac[]) >>
  drule_then (drule_all_then strip_assume_tac)
    (iffLR concretizeAnalysisMetadataScheduleTheory.concretize_view_mems_kept_def) >>
  `MEM (a,p,sz) (callee_mems_used observed.cu_context nm)` by
    simp[callee_mems_used_def] >>
  drule_all active_invoke_context_liveset >>
  disch_then (qspec_then
    `bp_analyze_fuel (concretize_memloc_fuel caller) (cfg_analyze caller) caller`
    strip_assume_tac) >>
  qpat_x_assum `active_inst _ _ _`
    (qx_choose_then `bb` strip_assume_tac o REWRITE_RULE[active_inst_def]) >>
  drule concretize_entry_block_ends_lookup >>
  disch_then (qspecl_then
    [`C.ctx_global_reserved`, `layout`, `concretize_memloc_fuel caller`,
     `observed.cu_context`] (qx_choose_then `bound` strip_assume_tac)) >>
  qexists_tac `bound` >> conj_tac
  >- (qpat_assum `caller' = _` SUBST1_TAC >> simp[] >>
      qpat_assum `bb.bb_label = _` (fn th => once_rewrite_tac[GSYM th]) >>
      first_assum ACCEPT_TAC) >>
  qpat_assum `!a p sz uses. _` irule >> simp[EXISTS_MEM] >>
  goal_assum (drule_at (Pat `FLOOKUP _ _ = SOME _`)) >>
  reverse conj_tac >- simp[] >>
  qexists_tac `(s.vs_current_bb,s.vs_inst_idx)` >> simp[]
QED

Theorem concretize_stage_descendant_block_end:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
                      code_layout_valid vs) /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn inst s /\
  n < LENGTH stk /\ k <= n /\
  EL k ((fn,s) :: MAP (\f. (f.cf_fn,f.cf_state)) stk) = (owner,os) /\
  FLOOKUP os.vs_allocas aid = SOME (b,sz) /\
  C.ctx_entry = SOME entry /\
  lookup_function entry C.ctx_functions = SOME (EL n stk).cf_fn /\
  lookup_function entry C'.ctx_functions = SOME caller' /\
  ptr_stage_placements C' positions /\
  FLOOKUP positions (Allocation aid) = SOME (p,sz) ==>
  ?bound. FLOOKUP caller'.fn_bb_eom (EL n stk).cf_state.vs_current_bb = SOME bound /\
          p + sz <= bound
Proof
  strip_tac >>
  drule_all ptr_frame_descendant_mems_static >> strip_tac >>
  `active_inst (EL n stk).cf_fn (EL n stk).cf_inst (EL n stk).cf_state` by
    (drule ptr_owner_frame_active >> simp[EVERY_EL]) >>
  `wf_function (EL n stk).cf_fn /\ all_reachable (EL n stk).cf_fn` by
    (fs[o2PassContractTheory.o1_ctx_shape_at_def, EVERY_MEM] >>
     metis_tac[o2PassContractTheory.o1_fn_shape_at_def, venomInstTheory.lookup_function_MEM]) >>
  rename1 `MEM (Allocation aid, imported_pos, sz) g.fn_mems_used` >>
  `FLOOKUP positions (Allocation aid) = SOME (imported_pos,sz)` by
    (fs[ptr_stage_placements_def] >>
     qpat_assum `!key p sz. _`
       (qspecl_then [`Allocation aid`, `imported_pos`, `sz`] mp_tac) >>
     simp[] >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
  `MEM (Allocation aid,p,sz) g.fn_mems_used` by gvs[] >>
  drule_all concretize_stage_invoke_import_block_end >> simp[]
QED
