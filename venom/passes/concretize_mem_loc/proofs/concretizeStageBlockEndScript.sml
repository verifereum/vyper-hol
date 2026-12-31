Theory concretizeStageBlockEnd
Ancestors
  concretizePtrRow
  o2ConcretizeSharedPilotScratch
  o2PassContract[qualified]
  ptrSafeRun[qualified]
  concretizeLocalBlockEnd concretizeInvokeBlockEnd concretizeBlockEnd
  concretizeStageLookup concretizePtrExecutedCoverage concretizePtrAllocationSize
  concretizePtrStagePlacements concretizePtrOwnerPath concretizePtrHistoryCfg
  concretizePtrStageBounds concretizePtrImportOrigins
  concretizeAnalysisMetadataSchedule[qualified]
  concretizePtrTaggedCallLiveness concretizePtrActivationChronology concretizePtrActivationBirths
  concretizePtrSourceOwnership concretizePtrChronologicalHistory
  staticLayoutAllocatorProofs staticLayoutFoldProofs o1ScheduleDecompHelpers
  ctxLookupAgreeHelpers frameAllocationOwnership
  contextActiveInstProps contextCodegenRel o1PassContract venomPassDispatcher
  venomWf venomWfProps venomInst ptrDiscipline finite_map list arithmetic words

Triviality concretize_entry_stage_layout:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  C.ctx_entry = SOME entry /\
  lookup_function entry C.ctx_functions = SOME fn /\
  lookup_function entry C'.ctx_functions = SOME output ==>
  ?observed items layout.
    static_alloca_items fn = SOME items /\
    view C' fn observed /\
    ctx_fn_names observed.cu_context = ctx_fn_names C /\
    concretize_function_fuel_in_context (concretize_memloc_fuel fn)
      observed.cu_context C.ctx_global_reserved fn = SOME output /\
    output = (apply_context_concretize_layout observed.cu_context layout fn) with
      fn_bb_eom := concretize_entry_block_ends (concretize_memloc_fuel fn)
        observed.cu_context C.ctx_global_reserved layout fn
Proof
  strip_tac >>
  drule_all ctx_pass_stage_lookup >> strip_tac >>
  `concretize_function_fuel_in_context (concretize_memloc_fuel fn)
     observed.cu_context C.ctx_global_reserved fn = SOME output` by
    gvs[fn_pass_step_def, AllCaseEqs()] >>
  `fn.fn_eom = NONE /\ fn.fn_name = entry` by
    (fs[EVERY_MEM] >>
     metis_tac[venomInstTheory.lookup_function_MEM, lookup_function_selected_name]) >>
  drule_all ptr_concretize_static_items >> strip_tac >>
  qexistsl_tac [`observed`, `items`, `layout`] >> gvs[]
QED

Triviality frame_entry_last:
  !vs C stk PG G tn fn inst s.
    frame_reachable F vs C stk PG G tn fn inst s ==>
    !entry. C.ctx_entry = SOME entry ==>
      (LAST (fn :: MAP (\f. f.cf_fn) stk)).fn_name = entry
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt strip_tac >> gvs[]
  >- metis_tac[lookup_function_selected_name]
  >> gvs[LAST_DEF]
QED

Triviality entry_owner_fun:
  ptr_observation_reachable vs C a /\ o1_ctx_shape_at ShapeO2 C /\
  C.ctx_entry = SOME entry ==>
  lookup_function entry C.ctx_functions = SOME (ptr_owner_view 0 a).cf_fn
Proof
  simp[ptr_observation_reachable_def] >> strip_tac >>
  drule_all frame_entry_last >> strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions)` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  simp[lookup_function_member_iff] >>
  Cases_on `a.po_stack` >> fs[ptr_owner_view_def, LAST_EL, EVERY_EL] >>
  rename1 `a.po_stack = first :: rest` >>
  Cases_on `LENGTH rest` >> gvs[EL_MAP] >>
  first_x_assum irule >> simp[]
QED

Triviality concretize_local_cache_item:
  static_alloca_items fn = SOME items /\ ptr_table_source fn s /\
  wf_function fn /\
  FLOOKUP s.vs_allocas aid = SOME (b,sz) /\
  get_alloca_size fn (Allocation aid) = sz ==>
  MEM (Allocation aid,sz) items
Proof
  strip_tac >>
  `?i. MEM i (fn_insts fn) /\ i.inst_opcode = ALLOCA /\ i.inst_id = aid` by
    metis_tac[ptr_table_source_def] >>
  drule_all static_alloca_items_ALLOCA_exact >>
  disch_then (qx_choose_then `sz_word` strip_assume_tac) >>
  `get_alloca_size fn (Allocation i.inst_id) = w2n sz_word` by
    (irule ptr_alloca_inst_size >> fs[wf_function_def] >> metis_tac[]) >>
  drule static_alloca_items_MEM >> disch_then (qspec_then `(Allocation aid,sz)` mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality concretize_entry_live_placement:
  output = (apply_context_concretize_layout ctx layout fn) with
    fn_bb_eom := concretize_entry_block_ends (concretize_memloc_fuel fn)
      ctx reserved layout fn /\
  MEM output C'.ctx_functions /\ ptr_stage_placements C' positions /\
  FLOOKUP positions (Allocation aid) = SOME (p,sz) /\
  static_alloca_items fn = SOME items /\ MEM (Allocation aid,sz) items /\
  active_inst fn inst s /\
  FLOOKUP (context_mem_livesets (concretize_memloc_fuel fn) ctx fn
    (bp_analyze_fuel (concretize_memloc_fuel fn) (cfg_analyze fn) fn)
    (cfg_analyze fn)) (Allocation aid) = SOME uses /\
  MEM (s.vs_current_bb,s.vs_inst_idx) uses ==>
  ?bound. FLOOKUP output.fn_bb_eom s.vs_current_bb = SOME bound /\ p + sz <= bound
Proof
  strip_tac >>
  drule_all ptr_layout_own_mems >> disch_then (qspecl_then [`layout`, `ctx`] assume_tac) >>
  `FLOOKUP positions (Allocation aid) =
    SOME (THE (FLOOKUP layout.cl_positions (Allocation aid)),sz)` by
    (fs[ptr_stage_placements_def] >> qexists_tac `output` >> gvs[]) >>
  qpat_x_assum `active_inst _ _ _`
    (qx_choose_then `bb` strip_assume_tac o REWRITE_RULE[active_inst_def]) >>
  `MEM (bb.bb_label,s.vs_inst_idx) uses` by gvs[] >>
  drule_all concretize_local_live_block_end >>
  disch_then (qspecl_then [`reserved`, `layout`] strip_assume_tac) >>
  qexists_tac `bound` >> gvs[]
QED

Theorem concretize_stage_owner_block_end:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
                     code_layout_valid vs) /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\ EVERY ssa_form C.ctx_functions /\
  EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\
  ptr_source_ownership vs C h a tokens registry births PT TG saved /\
  ptr_stage_placements C' positions /\
  C.ctx_entry = SOME entry /\ lookup_function entry C'.ctx_functions = SOME output /\
  FLOOKUP TG v = SOME (tok,aid) /\
  d <= LENGTH a.po_stack /\ EL (LENGTH a.po_stack - d) tokens = tok /\
  owner = (ptr_owner_view d a).cf_fn /\
  FLOOKUP (ptr_owner_view d a).cf_state.vs_allocas aid = SOME (b,sz) /\
  FLOOKUP positions (Allocation aid) = SOME (p,sz) /\
  ops.iao_ofst = Var v /\
  (mem_read_ops a.po_inst = SOME ops \/ mem_write_ops a.po_inst = SOME ops) ==>
  ?bound. FLOOKUP output.fn_bb_eom (ptr_owner_view 0 a).cf_state.vs_current_bb = SOME bound /\
          p + sz <= bound
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ptr_observation_reachable vs C a` by
    metis_tac[ptr_source_ownership_caches, ptr_source_birth_caches_activations,
      ptr_source_activations_sound, ptr_chrono_history_reachable] >>
  `frame_reachable F vs C a.po_stack a.po_params a.po_prov a.po_taint
     a.po_fn a.po_inst a.po_state` by fs[ptr_observation_reachable_def] >>
  drule_all entry_owner_fun >> strip_tac >>
  Cases_on `d = 0` >- suspend "entry_owned" >>
  suspend "callee_owned"
QED

Resume concretize_stage_owner_block_end[callee_owned]:
  qabbrev_tac `n = LENGTH a.po_stack - 1` >>
  qabbrev_tac `k = LENGTH a.po_stack - d` >>
  `n < LENGTH a.po_stack /\ k <= n` by
    (simp[Abbr `n`, Abbr `k`] >> decide_tac) >>
  `ptr_owner_view 0 a = EL n a.po_stack` by
    (Cases_on `a.po_stack` >> gvs[ptr_owner_view_def, Abbr `n`]) >>
  `EL k ((a.po_fn,a.po_state) :: MAP (\f. (f.cf_fn,f.cf_state)) a.po_stack) =
    (owner,(ptr_owner_view d a).cf_state)` by
    simp[Abbr `k`, ptr_owner_view_stack_pair] >>
  qpat_assum `ptr_owner_view 0 a = _` (fn th => fs[th]) >>
  drule_all concretize_stage_descendant_block_end >> strip_tac >>
  qexists_tac `bound` >> simp[] >> metis_tac[]
QED

Resume concretize_stage_owner_block_end[entry_owned]:
  gvs[] >>
  qabbrev_tac `f = ptr_owner_view 0 a` >>
  `fn_concretize_ptr_ok P f.cf_fn` by
    (fs[EVERY_MEM] >>
     metis_tac[venomInstTheory.lookup_function_MEM]) >>
  `wf_function f.cf_fn /\ fn_inst_wf f.cf_fn /\
   EVERY inst_wf (fn_insts f.cf_fn) /\ ssa_form f.cf_fn /\ all_reachable f.cf_fn` by
    (mp_tac (MATCH_MP venomInstTheory.lookup_function_MEM
       (ASSUME ``lookup_function entry C.ctx_functions = SOME f.cf_fn``)) >>
     fs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM, fn_inst_wf_def,
        fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `active_inst f.cf_fn f.cf_inst f.cf_state` by
    (simp[Abbr `f`] >> drule ptr_owner_view_active >> simp[]) >>
  drule_all concretize_entry_stage_layout >> strip_tac >>
  drule_all ptr_frame_table_source_static >> strip_tac >>
  `ptr_table_source f.cf_fn f.cf_state /\ get_alloca_size f.cf_fn (Allocation aid) = sz` by
    (Cases_on `a.po_stack = []`
     >- (gvs[Abbr `f`, ptr_owner_view_def] >>
         metis_tac[ptr_frame_current_allocation_size_static]) >>
     `MEM f a.po_stack` by
       (simp[Abbr `f`, ptr_owner_view_def] >>
        irule EL_MEM >> Cases_on `a.po_stack` >> fs[]) >>
     conj_tac >- fs[EVERY_MEM] >>
     drule_all ptr_frame_saved_allocation_size_static >> simp[]) >>
  drule_all concretize_local_cache_item >> strip_tac >>
  `pre_fmp_syntax_ok f.cf_fn` by
    (fs[EVERY_MEM] >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
  `~allocation_is_dynamic (dfg_build_function f.cf_fn) (Allocation aid)` by
    metis_tac[static_alloca_item_not_dynamic] >>
  `?uses. FLOOKUP (context_mem_livesets (concretize_memloc_fuel f.cf_fn)
     observed.cu_context f.cf_fn
     (bp_analyze_fuel (concretize_memloc_fuel f.cf_fn) (cfg_analyze f.cf_fn) f.cf_fn)
     (cfg_analyze f.cf_fn)) (Allocation aid) = SOME uses /\
          MEM (f.cf_state.vs_current_bb,f.cf_state.vs_inst_idx) uses` by
    (Cases_on `a.po_stack`
     >- (fs[Abbr `f`, ptr_owner_view_def] >>
         `EL 0 tokens = HD tokens` by (Cases_on `tokens` >> simp[]) >>
         mp_tac (Q.INST [`ctx` |-> `observed.cu_context`]
           concretize_tagged_local_liveset) >> simp[]) >>
     rename1 `a.po_stack = first :: rest` >>
     `f = EL (LENGTH rest) a.po_stack /\ LENGTH rest < LENGTH a.po_stack` by
       fs[Abbr `f`, ptr_owner_view_def] >>
     `ptr_history_cfg_ok f.cf_fn (cfg_analyze f.cf_fn)` by
        metis_tac[ptr_history_cfg_analyze_ok] >>
     mp_tac (Q.INST [`n` |-> `LENGTH (rest:call_frame list)`,
       `owner` |-> `EL (SUC (LENGTH (rest:call_frame list))) tokens`,
       `fn` |-> `f.cf_fn`, `observed_ctx` |-> `observed.cu_context`]
       ptr_source_tagged_owner_call_liveset) >>
     asm_rewrite_tac[] >> simp[]) >>
  `MEM output C'.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  drule_all concretize_entry_live_placement >> strip_tac >>
  qexists_tac `bound` >> simp[] >> metis_tac[]
QED

Finalise concretize_stage_owner_block_end

Theorem concretize_stage_tagged_block_end:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
                     code_layout_valid vs) /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\ EVERY ssa_form C.ctx_functions /\
  ptr_discipline F lo C vs /\
  ptr_source_ownership vs C h a tokens registry births PT TG saved /\
  ptr_stage_placements C' positions /\
  C.ctx_entry = SOME entry /\ lookup_function entry C'.ctx_functions = SOME output /\
  FLOOKUP TG v = SOME (tok,aid) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
  ops.iao_ofst = Var v /\
  (mem_read_ops a.po_inst = SOME ops \/ mem_write_ops a.po_inst = SOME ops) ==>
  ?bound. FLOOKUP output.fn_bb_eom (ptr_owner_view 0 a).cf_state.vs_current_bb = SOME bound /\
          ?p. FLOOKUP positions (Allocation aid) = SOME (p,sz) /\ p + sz <= bound
Proof
  assume_tac concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept >>
  strip_tac >>
  drule_all ptr_stage_placements_live_owner_static >> strip_tac >>
  `?P. EVERY (fn_ptr_ok P) C.ctx_functions` by
    (fs[ptr_discipline_def, EVERY_MEM] >> metis_tac[]) >>
  imp_res_tac o1_ctx_shape_implies_o2 >>
  imp_res_tac (MATCH_MP listTheory.EVERY_MONOTONIC (Q.GEN `fn` fn_ptr_ok_concretize_ptr_ok)) >>
  mp_tac (Q.INST [`view` |-> `o1_walk_view rpolicy 2`]
    concretize_stage_owner_block_end) >>
  impl_tac >- (rpt conj_tac >> asm_rewrite_tac[]) >>
  metis_tac[]
QED

Theorem concretize_stage_entry_reserved_block_end:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ fixed_region_reserved lo C /\
  global_reserved_end C.ctx_global_reserved 0 = SOME global_end /\
  ptr_observation_reachable vs C a /\ C.ctx_entry = SOME entry /\
  lookup_function entry C'.ctx_functions = SOME output ==>
  ?bound. FLOOKUP output.fn_bb_eom (ptr_owner_view 0 a).cf_state.vs_current_bb = SOME bound /\
          lo <= bound
Proof
  strip_tac >>
  drule_all entry_owner_fun >> strip_tac >>
  drule_all concretize_entry_stage_layout >> strip_tac >>
  drule ptr_owner_view_active >>
  disch_then (qspec_then `0` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `bb` strip_assume_tac o
    REWRITE_RULE[active_inst_def] o CONJUNCT1) >>
  drule concretize_entry_block_ends_lookup >>
  disch_then (qspecl_then [`C.ctx_global_reserved`, `layout`,
    `concretize_memloc_fuel (ptr_owner_view 0 a).cf_fn`, `observed.cu_context`]
    (qx_choose_then `bound` strip_assume_tac)) >>
  `lo <= global_end` by
    (Cases_on `lo = 0` >> simp[] >>
     `lo - 1 < lo` by decide_tac >>
     drule global_reserved_end_success >> strip_tac >>
     qpat_assum `fixed_region_reserved _ _`
       (mp_tac o Q.SPEC `lo-1` o REWRITE_RULE[fixed_region_reserved_def]) >>
     simp[] >> strip_tac >>
     `pos + sz <= global_end` by simp[] >> decide_tac) >>
  qexists_tac `bound` >>
  qpat_assum `output = _` SUBST1_TAC >> simp[] >>
  qpat_assum `bb.bb_label = _` (fn th => once_rewrite_tac[GSYM th]) >>
  qpat_x_assum `THE (global_reserved_end _ _) <= _` mp_tac >>
  PURE_ASM_REWRITE_TAC[optionTheory.THE_DEF] >>
  qpat_assum `lo <= global_end` mp_tac >> decide_tac
QED

Theorem concretize_stage_block_end_le_max_live:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  o1_ctx_shape C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  C'.ctx_entry = SOME entry /\ lookup_function entry C'.ctx_functions = SOME output /\
  FLOOKUP output.fn_bb_eom lbl = SOME bound ==>
  bound <= eom
Proof
  strip_tac >>
  imp_res_tac o1_ctx_shape_implies_o2 >>
  `C.ctx_entry = SOME entry /\ C.ctx_global_reserved = C'.ctx_global_reserved` by
    fs[ctx_pass_stage_def] >>
  drule_all ptr_stage_lookup_origin >> strip_tac >>
  `concretize_view_mems_kept (o1_walk_view rpolicy 2) C'` by
    simp[concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept] >>
  drule_all concretize_entry_stage_layout >> strip_tac >>
  rename1 `output =
    (apply_context_concretize_layout layout_obs.cu_context layout fn) with fn_bb_eom := _` >>
  `MEM output C'.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `THE (global_reserved_end C.ctx_global_reserved 0) <= eom` by
    (drule ptr_max_live_global_bound >> strip_tac >> gvs[]) >>
  `!a sz. MEM (a,sz) items ==> THE (FLOOKUP layout.cl_positions a) + sz <= eom` by
    (rpt strip_tac >>
     drule_all ptr_layout_own_mems >> disch_then (qspecl_then [`layout`, `layout_obs.cu_context`] assume_tac) >>
     `MEM (a,THE (FLOOKUP layout.cl_positions a),sz) output.fn_mems_used` by gvs[] >>
     drule_all ptr_stage_mems_endpoint_bound >> simp[]) >>
  `!a p sz. MEM (a,p,sz) (imported_mems_used layout_obs.cu_context fn) ==> p + sz <= eom` by
    (rpt strip_tac >> drule_all ptr_stage_import_lookup >> strip_tac >>
     rename1 `MEM (a,p,sz) callee.fn_mems_used` >>
     `MEM callee C'.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
     drule_all ptr_stage_mems_endpoint_bound >> simp[]) >>
  mp_tac (Q.INST [`fuel` |-> `concretize_memloc_fuel fn`, `ctx` |-> `layout_obs.cu_context`,
    `reserved` |-> `C.ctx_global_reserved`, `cap` |-> `eom`]
    concretize_entry_block_ends_upper) >>
  fs[] >> metis_tac[]
QED
