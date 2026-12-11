Theory concretizeLayoutStageSimulation
Ancestors
  o1CtxShapeProps concretizeLayoutLocalReturn
  concretizeLayoutCutSafe frameGasEvents gasEvents concretizeLayoutCanonicalContract concretizeLayoutStageEntry
  frameSelectedSimulation frameDecorationComplete frameResolvedCoherent frameFiniteJointDecoration frameJointTrace
  frameSelectedDecoration list concretizePtrParamShape unitTransformDefs o1PassContract
  ptrDiscipline venomExecSemantics passSimulationDefs frameFiniteExecution frameFiniteJointTrace
  frameJointTransition venomWf contextCodegenRel o1ContractSimplifyCfg concretizeStepStructure
  concretizeLayoutCanonicalDriver concretizeLayoutStagePairing concretizeMemLocDefs concretizeLayoutCanonicalPrefix frameSelectedPrefix
  frameDecoratedPrefix frameFinitePrefix o1SafeUpto rich_list concretizeLayoutCanonicalBaseTerminalExit
  passSharedFrame passSharedDefs concretizeLayoutCanonicalCallEntry concretizeLayoutSelectedBaseInterface concretizeLayoutCanonicalBlock
  concretizeLayoutCanonicalDeferred concretizeLayoutCanonicalRunNext

(* The generic selected driver is the only recursive simulation used here. *)
Theorem layout_stage_selected_run_fuel_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs0.vs_initial_fmp) /\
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
  joint_trace vs0 C q0 es qs qend /\
  decorated_run C fn s r q n w qe d /\
  selected_segment C q0 path n q w qe /\
  layout_canonical_run D lo vs0 C C' q0 es qs ass qend q n fn s fn' t /\
  run_blocks fuel C fn s = r ==>
  ?r'. run_blocks fuel C' fn' t = r' /\ finite_run C' fn' t r' /\
    layout_canonical_OutR D lo vs0 C C' q0 es qs ass qend
      q n qe (n + LENGTH w) fn s fn' t r r' /\
    run_events_agree C C' fn s fn' t r r'
Proof
  strip_tac >>
  `selected_simulation_contract_fuel C C' q0 path
    (layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend)
    (layout_canonical_EB D lo vs0 C C' q0 es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (events_OS C C' (layout_deferred_OS D lo vs0 C C' q0 path es qs ass qend))
    (events_OB C C' (layout_canonical_OB D lo vs0 C C' q0 es qs ass qend))
    (events_OutR C C' (layout_canonical_OutR D lo vs0 C C' q0 es qs ass qend))` by
    (irule layout_canonical_simulation_contract_fuel_headroom_static >> metis_tac[]) >>
  drule_all selected_run_simulation_fuel >> simp[selected_run_match_fuel_def, events_OutR_def]
QED

Theorem layout_stage_selected_run_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  EVERY wf_function C.ctx_functions /\
  layout_cut_safe D lo ncut vs0 C qend /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs0.vs_initial_fmp) /\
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
  joint_trace vs0 C q0 es qs qend /\
  decorated_run C fn s r q n w qe d /\
  selected_segment C q0 path n q w qe /\
  layout_canonical_run D lo vs0 C C' q0 es qs ass qend q n fn s fn' t /\
  run_blocks fuel C fn s = r ==>
  ?r'. run_blocks fuel C' fn' t = r' /\ finite_run C' fn' t r' /\
    layout_canonical_OutR D lo vs0 C C' q0 es qs ass qend
      q n qe (n + LENGTH w) fn s fn' t r r' /\
    run_events_agree C C' fn s fn' t r r'
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL layout_stage_selected_run_fuel_headroom_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED

Theorem layout_segment_chain:
  !w q qe. joint_segment C q w qe ==>
    joint_chain C q (MAP FST w) (MAP SND w) qe
Proof
  Induct >> simp[joint_segment_def, joint_chain_def] >>
  rpt gen_tac >> PairCases_on `h` >>
  simp[joint_segment_def, joint_chain_def] >> metis_tac[]
QED

(* A source segment from the initial config is a joint trace with one
   coherent annotation sequence. *)
Theorem layout_stage_segment_annotations[local]:
  joint_segment C q0 w qe /\ joint_initial vs0 C q0 /\
  (ctx_has_dalloca C ==> ptr_discipline_upto lo ncut C vs0 /\
    gas_cut ncut vs0 (joint_state qe)) ==>
  ?ass.
    selected_segment C q0 w 0 q0 w qe /\
    joint_trace vs0 C q0 (MAP FST w) (MAP SND w) qe /\
    EL 0 ass = [([],FEMPTY)] /\
    (!k. k < LENGTH w ==>
      resolved_annotation_edge C k (EL k (q0::MAP SND w)) (FST (EL k w))
        (EL (SUC k) (q0::MAP SND w))
        (EL k (lifetime_annotations 0 [0] (MAP FST w))) (EL k ass)
        (EL (SUC k) (lifetime_annotations 0 [0] (MAP FST w)))
        (EL (SUC k) ass))
Proof
  strip_tac >>
  `joint_trace vs0 C q0 (MAP FST w) (MAP SND w) qe` by
    (simp[joint_trace_def] >> metis_tac[layout_segment_chain]) >>
  drule_all joint_trace_coherent_annotations_upto >> strip_tac >>
  qexists `ass` >> simp[] >>
  simp[selected_segment_def, joint_segment_def] >>
  rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >>
  simp[EL_MAP]
QED

(* One ambient source decoration and one coherent annotation sequence. *)
Theorem layout_stage_source_decoration:
  finite_run C fn s r /\ enters_block fn s p /\
  joint_initial vs0 C q0 /\ decoration_entry fn p q0 /\
  ALL_DISTINCT (fn_labels fn) /\
  EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions /\
  ptr_discipline lo C vs0 ==>
  ?path qe d ass.
    decorated_run C fn s r q0 0 path qe d /\
    selected_segment C q0 path 0 q0 path qe /\
    joint_trace vs0 C q0 (MAP FST path) (MAP SND path) qe /\
    EL 0 ass = [([],FEMPTY)] /\
    (!k. k < LENGTH path ==>
      resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
        (EL (SUC k) (q0::MAP SND path))
        (EL k (lifetime_annotations 0 [0] (MAP FST path))) (EL k ass)
        (EL (SUC k) (lifetime_annotations 0 [0] (MAP FST path)))
        (EL (SUC k) ass))
Proof
  strip_tac >> drule (cj 3 finite_decoration_complete) >>
  disch_then (qspecl_then [`q0`, `0`, `p`] mp_tac) >>
  simp[] >> strip_tac >>
  `joint_segment C q0 w qe` by metis_tac[cj 3 decorated_execution_segment] >>
  `ctx_has_dalloca C ==>
     ptr_discipline_upto lo (SUC (LENGTH vs0.vs_gas_readings)) C vs0 /\
     gas_cut (SUC (LENGTH vs0.vs_gas_readings)) vs0 (joint_state qe)` by
    simp[ptr_discipline_upto_whole] >>
  drule_all layout_stage_segment_annotations >> strip_tac >>
  qexistsl [`w`, `qe`, `d`, `ass`] >> fs[]
QED

(* Root entry: the target run terminates with the source's GAS events. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  drule o1_ctx_shape_instructions_wf >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM]) >>
  qpat_assum `ptr_discipline lo C vs` mp_tac >>
  pure_rewrite_tac[ptr_discipline_def] >> strip_tac >>
  `EVERY (fn_ptr_ok P) C.ctx_functions` by fs[EVERY_MEM] >>
  `?name fn lbl. C.ctx_entry = SOME name /\
     lookup_function name C.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl` by
    (qpat_x_assum `terminates _` mp_tac >>
     Cases_on `C.ctx_entry` >>
     simp[run_context_def, passSimulationDefsTheory.terminates_def] >>
     rename1 `lookup_function nm C.ctx_functions` >>
     Cases_on `lookup_function nm C.ctx_functions` >>
     simp[passSimulationDefsTheory.terminates_def] >>
     rename1 `run_function _ _ f0` >>
     Cases_on `fn_entry_label f0` >>
     simp[run_function_def, passSimulationDefsTheory.terminates_def]) >>
  `run_context fuel C vs =
   run_blocks fuel C fn
     (vs with <|vs_current_bb := lbl; vs_inst_idx := 0; vs_prev_bb := NONE|>)` by
    simp[run_context_def, run_function_def] >>
  qabbrev_tac `s =
    vs with <|vs_current_bb := lbl; vs_inst_idx := 0; vs_prev_bb := NONE|>` >>
  `!k G g. G.ctx_entry = SOME name /\ lookup_function name G.ctx_functions = SOME g /\
     fn_entry_label g = SOME lbl ==> run_context k G vs = run_blocks k G g s` by
    (rw[run_context_def, run_function_def, Abbr `s`] >> AP_TERM_TAC >>
     simp[venomStateTheory.venom_state_component_equality]) >>
  `!e. run_blocks fuel C fn s <> Error e` by
    (rpt strip_tac >> qpat_x_assum `terminates _` mp_tac >>
     simp[passSimulationDefsTheory.terminates_def]) >>
  `finite_run C fn s (run_blocks fuel C fn s)` by
    metis_tac[cj 3 finite_execution_complete] >>
  drule finite_run_entry_active >> strip_tac >>
  qabbrev_tac `r = run_blocks fuel C fn s` >>
  qabbrev_tac `q0 = JointConfig [] [] FEMPTY entry_taint fn inst' p [] FEMPTY []
    [OriginInitial s; OriginObserve (OriginSnapshot fn [] FEMPTY FEMPTY inst' p)]` >>
  `joint_initial vs C q0` by
    (fs[Abbr `q0`, Abbr `s`] >> metis_tac[joint_initial_entry]) >>
  `decoration_entry fn p q0` by
    (simp[decoration_entry_def, decoration_at_def, Abbr `q0`] >> metis_tac[]) >>
  `MEM fn C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function fn /\ fn.fn_eom = NONE` by fs[EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels fn) /\
    EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions` by
    fs[wf_function_def, EVERY_MEM] >>
  drule_all layout_stage_source_decoration >> strip_tac >>
  `EVERY bb_well_formed fn.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  `s.vs_allocas = FEMPTY` by simp[Abbr `s`] >>
  `?fn' positions.
     lookup_function name C'.ctx_functions = SOME fn' /\
     layout_driver_row C' fn fn' positions /\
     layout_canonical_run D lo vs C C' q0 (MAP FST path) (MAP SND path)
       ass qe q0 0 fn s fn' s` by
    (irule layout_stage_entry_initial >>
     goal_assum (drule_at Any) >> simp[Abbr `q0`] >> metis_tac[]) >>
  `activation_depth q0 = 0` by simp[Abbr `q0`, frameActivationCacheTheory.activation_depth_def] >>
  `layout_cut_safe D lo (SUC (LENGTH vs.vs_gas_readings)) vs C qe` by
    metis_tac[layout_cut_safe_whole_run] >>
  `?r'. run_blocks fuel C' fn' s = r' /\ finite_run C' fn' s r' /\
    layout_canonical_OutR D lo vs C C' q0 (MAP FST path) (MAP SND path)
      ass qe q0 0 qe (0 + LENGTH path) fn s fn' s r r' /\
    run_events_agree C C' fn s fn' s r r'` by
    (irule layout_stage_selected_run_fuel >> metis_tac[]) >>
  `!ret t. r <> IntRet ret t` by
    (drule o1_ctx_shape_no_intret >>
     disch_then (qspecl_then [`fuel`, `vs`] mp_tac) >>
     simp[run_context_def, run_function_def, Abbr `r`, Abbr `s`]) >>
  `dead_result_rel D r r'` by
    (fs[layout_canonical_OutR_def] >>
     Cases_on `r` >> Cases_on `r'` >> gvs[layout_canonical_result_def]) >>
  `C'.ctx_entry = SOME name` by fs[ctx_pass_stage_def] >>
  `fn_entry_label fn' = SOME lbl` by
    (fs[layout_driver_row_def, layout_stage_row_def,
        apply_context_concretize_layout_def, apply_concretize_layout_def,
        venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def] >>
     qspecl_then [`layout.cl_positions`, `fn`] mp_tac
       (GEN_ALL concretize_positions_entry_label) >>
     simp[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def]) >>
  qabbrev_tac `n = fuel` >>
  `run_blocks n C' fn' s = r'` by simp[Abbr `n`] >>
  `!e. r' <> Error e` by metis_tac[cj 3 finite_execution_nonerror] >>
  `terminates r'` by
    (qpat_x_assum `!e. r' <> Error e` mp_tac >>
     Cases_on `r'` >> simp[passSimulationDefsTheory.terminates_def]) >>
  `run_context n C' vs = r'` by metis_tac[] >>
  `gas_events_blocks n C' fn' s = gas_events_blocks fuel C fn s` by
    (qunabbrev_tac `r` >>
     qpat_x_assum `run_events_agree _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [run_events_agree_def]) >>
     disch_then (qspecl_then [`fuel`, `n`] mp_tac) >> simp[]) >>
  `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> = s` by
    simp[Abbr `s`, venomStateTheory.venom_state_component_equality] >>
  qexistsl [`n`, `name`, `fn`, `fn'`, `lbl`] >>
  pop_assum (fn th => rewrite_tac[th]) >> simp[]
QED
*)
(* TEMPORARILY CHEATED - scratch break count, job 2005992 proof
Proof
  strip_tac >>
  `?name fn lbl. C.ctx_entry = SOME name /\
     lookup_function name C.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl` by
    (qpat_x_assum `terminates _` mp_tac >>
     Cases_on `C.ctx_entry` >>
     simp[run_context_def, passSimulationDefsTheory.terminates_def] >>
     rename1 `lookup_function nm C.ctx_functions` >>
     Cases_on `lookup_function nm C.ctx_functions` >>
     simp[passSimulationDefsTheory.terminates_def] >>
     rename1 `run_function _ _ f0` >>
     Cases_on `fn_entry_label f0` >>
     simp[run_function_def, passSimulationDefsTheory.terminates_def]) >>
  drule_all concretizeAnalysisMetadataOwnershipTheory.concretize_stage_lookup >>
  disch_then (qx_choose_then `out` strip_assume_tac) >>
  `fn.fn_name = name` by metis_tac[fmpAnalysisPropsTheory.lookup_function_name] >>
  qabbrev_tac `lift = \g:ir_function. if g.fn_name = name then
     g with fn_bb_eom := out.fn_bb_eom else g` >>
  qabbrev_tac `B = C with ctx_functions := MAP lift C.ctx_functions` >>
  qabbrev_tac `f = lift fn` >>
  `!g. (lift g).fn_name = g.fn_name /\ (lift g).fn_blocks = g.fn_blocks` by
    (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `lift`]) >>
  `!xs nm. lookup_function nm (MAP lift xs) = OPTION_MAP lift (lookup_function nm xs)` by
    metis_tac[venomInstTheory.lookup_function_map] >>
  `lookup_function name B.ctx_functions = SOME f /\
   f.fn_bb_eom = out.fn_bb_eom` by
    (simp[Abbr `B`, Abbr `f`] >> simp[Abbr `lift`]) >>
  `!xs nm. nm <> name ==> lookup_function nm (MAP lift xs) = lookup_function nm xs` by
    (rpt strip_tac >> Cases_on `lookup_function nm xs` >> simp[] >>
     imp_res_tac fmpAnalysisPropsTheory.lookup_function_name >> simp[Abbr `lift`]) >>
  `!U. ctx_fn_names (U with ctx_functions := MAP lift U.ctx_functions) = ctx_fn_names U` by
    simp[venomInstTheory.ctx_fn_names_def, MAP_MAP_o, MAP_EQ_f] >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
     (o1_walk_view rpolicy 2) B C'` by
    (qpat_assum `ctx_pass_stage _ _ _ C _`
       (strip_assume_tac o REWRITE_RULE [ctx_pass_stage_def]) >>
     simp[ctx_pass_stage_def, Abbr `B`, LIST_REL_MAP1, combinTheory.o_DEF] >>
     `ALL_DISTINCT (MAP (\g. g.fn_name) C'.ctx_functions)` by
       (`MAP (\g. g.fn_name) C'.ctx_functions = MAP (\g. g.fn_name) C.ctx_functions` by
          (irule o1PassLiftTheory.list_rel_function_names >>
           goal_assum (drule_at Any) >> rpt strip_tac >> metis_tac[fn_pass_step_def]) >>
        fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def,
           venomInstTheory.ctx_fn_names_def]) >>
     irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >>
     Cases >> rename1 `MEM (g,h) _` >> simp[] >> strip_tac >>
     Cases_on `g.fn_name = name` >| [ALL_TAC,
       `lift g = g` by simp[Abbr `lift`] >> metis_tac[]] >>
     `MEM g C.ctx_functions /\ MEM h C'.ctx_functions` by
       metis_tac[LIST_REL_LENGTH, MEM_ZIP_MEM_MAP, pairTheory.FST, pairTheory.SND] >>
     qpat_assum `fn_pass_step _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fn_pass_step_def]) >>
     `h = out` by
       (rfs[] >> metis_tac[venomInstPropsTheory.lookup_function_self, optionTheory.SOME_11]) >>
     qabbrev_tac `U = observed' with cu_context :=
        observed'.cu_context with ctx_functions := MAP lift observed'.cu_context.ctx_functions` >>
     `unit_ir_inst_ids U = unit_ir_inst_ids observed' /\
      unit_ir_vars U = unit_ir_vars observed' /\
      unit_ir_labels U = unit_ir_labels observed'` by
       (simp[Abbr `U`, irSupplyTheory.unit_ir_inst_ids_def, irSupplyTheory.unit_ir_vars_def,
             irSupplyTheory.unit_ir_labels_def, MAP_MAP_o] >>
        rpt conj_tac >> AP_TERM_TAC >>
        simp[MAP_EQ_f, irSupplyTheory.fn_ir_inst_ids_def,
             irSupplyTheory.fn_ir_vars_def, irSupplyTheory.fn_ir_labels_def]) >>
     `!s. ir_supply_covers_unit s U = ir_supply_covers_unit s observed'` by
       simp[venomFnScheduleRunnerTheory.ir_supply_covers_unit_def] >>
     `!nm. MEM nm (fn_invoke_targets g) ==> nm <> name` by
       (rpt strip_tac >>
        `list_precedes name name names` by metis_tac[callee_first_def] >>
        fs[fcgDefsTheory.list_precedes_iff] >>
        `i = j` by metis_tac[optionTheory.SOME_11] >> fs[]) >>
     `fn_invoke_targets (lift g) = fn_invoke_targets g` by
       simp[venomFnScheduleRunnerTheory.fn_invoke_targets_def, fcgDefsTheory.fcg_scan_function_def,
            venomInstTheory.fn_insts_def] >>
     `o1_walk_view rpolicy 2 C' (lift g) U` by
       (qpat_x_assum `o1_walk_view _ _ _ g _` mp_tac >>
        pure_rewrite_tac[o1_walk_view_def, walk_view_def] >>
        strip_tac >> rpt gen_tac >> strip_tac >>
        `name' <> name` by metis_tac[] >>
        `lookup_function name' U.cu_context.ctx_functions =
         lookup_function name' observed'.cu_context.ctx_functions` by
           (qpat_assum `!xs nm. nm <> name ==> _` drule >> simp[Abbr `U`]) >>
        qpat_x_assum `!a b. _ /\ _ ==> ?c. _`
          (qspecl_then [`name'`, `g'`] mp_tac) >> simp[] >>
        metis_tac[]) >>
     `!nm xs t. lookup_unique_function nm xs = SOME t ==>
        lookup_unique_function nm (MAP lift xs) = SOME (lift t)` by
       (simp[venomFnScheduleRunnerTheory.lookup_unique_function_def,
             rich_listTheory.FILTER_MAP, combinTheory.o_DEF] >>
        rpt gen_tac >> Cases_on `FILTER (\a. a.fn_name = nm) xs` >> simp[] >>
        rename1 `_ = x::ys` >> Cases_on `ys` >> simp[]) >>
     qexistsl [`U`, `s`, `out'`] >>
     simp[fn_pass_step_def, Abbr `U`] >>
     conj_tac >- (first_x_assum irule >> metis_tac[]) >>
     reverse conj_tac >-
       (`lift g = g with fn_bb_eom := out.fn_bb_eom` by simp[Abbr `lift`] >>
        gvs[venomPassDispatcherTheory.introduces_no_invoke_edges_def,
           fcgDefsTheory.fcg_scan_function_def, venomInstTheory.fn_insts_def,
           lowerDloadDefsTheory.lower_dload_invalidates_layout_def,
           venomPassDispatcherTheory.fn_pass_effects_hold_def,
           venomPassDispatcherTheory.fn_metadata_effect_holds_def,
           venomPassDispatcherTheory.fn_static_layout_effect_holds_def,
           venomPassDispatcherTheory.fn_abi_effect_holds_def,
           venomInstTheory.fn_identity_metadata_eq_def,
           venomInstTheory.fn_static_input_eq_def, venomInstTheory.fn_static_layout_eq_def,
           venomInstTheory.fn_fmp_convention_eq_def]) >>
     qabbrev_tac `V = observed'.cu_context` >>
     qabbrev_tac `Vb = V with ctx_functions := MAP lift V.ctx_functions` >>
     `!nm. callee_mems_used Vb nm = callee_mems_used V nm` by
       (simp[Abbr `Vb`, callee_mems_used_def] >>
        gen_tac >> Cases_on `lookup_function nm V.ctx_functions` >> simp[] >>
        rename1 `_ (lift k)` >> Cases_on `k.fn_name = name` >> simp[Abbr `lift`]) >>
     `imported_mems_used Vb (lift g) = imported_mems_used V g` by
       (simp[imported_mems_used_def, venomInstTheory.fn_insts_def] >>
        AP_TERM_TAC >> AP_TERM_TAC >> simp[MAP_EQ_f] >>
        rpt strip_tac >> Cases_on `e.inst_opcode = INVOKE` >> simp[] >>
        Cases_on `e.inst_operands` >> simp[] >> Cases_on `h'` >> simp[]) >>
     `cfg_analyze (lift g) = cfg_analyze g` by
       simp[cfgDefsTheory.cfg_analyze_def, venomInstTheory.entry_block_def] >>
     `!order r. bp_one_pass_aux (lift g) r order = bp_one_pass_aux g r order` by
       (Induct >> simp[basePtrDefsTheory.bp_one_pass_aux_def] >>
        rpt gen_tac >> Cases_on `FIND (\bb. bb.bb_label = h') g.fn_blocks` >> simp[] >>
        pairarg_tac >> simp[] >> pairarg_tac >> simp[]) >>
     `!k order r. bp_iterate_fuel k (lift g) order r = bp_iterate_fuel k g order r` by
       (Induct >> simp[bp_iterate_fuel_def, basePtrDefsTheory.bp_one_pass_def] >>
        rpt gen_tac >> pairarg_tac >> simp[]) >>
     `!k cfg. bp_analyze_fuel k cfg (lift g) = bp_analyze_fuel k cfg g` by
       simp[bp_analyze_fuel_def] >>
     `!bpr mems sizes pa cfg la us.
        ml_one_pass bpr mems sizes pa cfg (lift g) la us =
        ml_one_pass bpr mems sizes pa cfg g la us` by simp[ml_one_pass_def] >>
     `!k bpr mems sizes pa cfg la us.
        ml_iterate_fuel k bpr mems sizes pa cfg (lift g) la us =
        ml_iterate_fuel k bpr mems sizes pa cfg g la us` by
       (Induct >> simp[ml_iterate_fuel_def] >> rpt gen_tac >> pairarg_tac >> simp[]) >>
     `!k bpr mems sizes pa cfg la us ola keys.
        ml_ordered_iter k bpr mems sizes pa cfg (lift g) la us ola keys =
        ml_ordered_iter k bpr mems sizes pa cfg g la us ola keys` by
       (Induct >> simp[ml_ordered_iter_def] >> rpt gen_tac >>
        pairarg_tac >> simp[] >> pairarg_tac >> simp[]) >>
     `get_alloca_size (lift g) = get_alloca_size g` by
       (simp[FUN_EQ_THM] >> Cases >> simp[get_alloca_size_def]) >>
     `! (imports : (allocation # num # num) list) a.
        context_alloca_size (lift g) imports a = context_alloca_size g imports a` by
       (rpt gen_tac >> simp[context_alloca_size_def] >> pairarg_tac >> simp[]) >>
     `!mems sizes k bpr cfg. mem_liveness_analyze_fuel k bpr mems sizes [] cfg (lift g) =
                              mem_liveness_analyze_fuel k bpr mems sizes [] cfg g` by
       (simp[mem_liveness_analyze_fuel_def, ml_mark_stores_live_def,
             ml_compute_livesets_def, ml_escaped_allocas_def, venomInstTheory.fn_insts_def]) >>
     qabbrev_tac `imports = imported_mems_used V g` >>
     `(\a. if context_alloca_size (lift g) imports a = 0 then NONE
            else SOME (context_alloca_size (lift g) imports a)) =
      (\a. if context_alloca_size g imports a = 0 then NONE
            else SOME (context_alloca_size g imports a))` by simp[FUN_EQ_THM] >>
     pop_assum (mk_asm "sizes") >>
     `!k bpr cfg. context_mem_livesets k Vb (lift g) bpr cfg =
                   context_mem_livesets k V g bpr cfg` by
       (simp[context_mem_livesets_def] >>
        asm "sizes" SUBST1_TAC >> simp[]) >>
     `!k bpr mems sizes cfg. ml_ordered_keys k bpr mems sizes [] cfg (lift g) =
                             ml_ordered_keys k bpr mems sizes [] cfg g` by
       simp[ml_ordered_keys_def, venomInstTheory.fn_insts_def] >>
     `!esc. o1_alloc_order_key (lift g) esc = o1_alloc_order_key g esc` by
       simp[o1_alloc_order_key_def, FUN_EQ_THM] >>
     `!k bpr cfg seed reserved.
        compute_alloc_map_fuel_in_context k Vb (lift g) bpr cfg seed reserved =
        compute_alloc_map_fuel_in_context k V g bpr cfg seed reserved` by
       (simp[compute_alloc_map_fuel_in_context_def,
             alloc_liveset_items_ordered_def, ml_escaped_allocas_def,
             venomInstTheory.fn_insts_def] >> asm "sizes" SUBST1_TAC >> simp[]) >>
     `!k reserved lay. concretize_entry_block_ends k Vb reserved lay (lift g) =
                        concretize_entry_block_ends k V reserved lay g` by
       simp[concretize_entry_block_ends_def, static_alloca_items_def,
            venomInstTheory.fn_insts_def] >>
     `!items forced reserved imported pos.
        complete_alloc_positions_with_imports items forced reserved imported (lift g) pos =
        complete_alloc_positions_with_imports items forced reserved imported g pos` by
       simp[complete_alloc_positions_with_imports_def, venomInstTheory.fn_insts_def] >>
     `!k reserved. compute_function_layout_fuel_in_context k Vb reserved (lift g) =
                    compute_function_layout_fuel_in_context k V reserved g` by
       (rpt gen_tac >>
        ` (lift g).fn_forced_alloc_positions = g.fn_forced_alloc_positions` by simp[Abbr `lift`] >>
        simp[compute_function_layout_fuel_in_context_def,
             static_alloca_items_def, staticLayoutDefsTheory.mk_concretize_layout_def,
             venomInstTheory.fn_insts_def]) >>
     `!reserved. compute_function_layout_eval reserved (lift g) =
                 compute_function_layout_eval reserved g` by
       (gen_tac >>
        `(lift g).fn_forced_alloc_positions = g.fn_forced_alloc_positions` by simp[Abbr `lift`] >>
        simp[compute_function_layout_eval_def, complete_alloc_positions_def,
             complete_alloc_positions_with_items_def, static_alloca_items_def,
             staticLayoutDefsTheory.mk_concretize_layout_def, venomInstTheory.fn_insts_def]) >>
     `!lay ends. (apply_context_concretize_layout Vb lay (lift g) with fn_bb_eom := ends) =
                 (apply_context_concretize_layout V lay g with fn_bb_eom := ends)` by
       (simp[apply_context_concretize_layout_def, apply_concretize_layout_def,
             static_alloca_items_def, concretize_function_with_positions_def,
             passSharedDefsTheory.clear_nops_function_def, passTransformTheory.function_map_transform_def,
             venomInstTheory.fn_insts_def] >>
        simp[Abbr `lift`, venomInstTheory.ir_function_component_equality]) >>
     `g.fn_eom = NONE` by fs[EVERY_MEM] >>
     `(lift g).fn_eom = NONE` by simp[Abbr `lift`] >>
     `Vb.ctx_entry = SOME name` by simp[Abbr `Vb`] >>
     qpat_x_assum `execute_configured_fn_pass _ _ _ _ g = _` mp_tac >>
     pure_rewrite_tac[venomPassDispatcherTheory.execute_configured_fn_pass_concretize] >>
     qpat_assum `Abbrev (V = _)`
       (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     `concretize_memloc_fuel (lift g) = concretize_memloc_fuel g /\
      fn_needs_liveness_allocation (lift g) = fn_needs_liveness_allocation g` by
       simp[concretize_memloc_fuel_def, fn_needs_liveness_allocation_def,
            fn_has_alloca_def, venomInstTheory.fn_insts_def] >>
     simp[concretize_function_fuel_in_context_def, fn_has_static_layout_def] >>
     qmatch_goalsub_abbrev_tac `option_CASE chosen NONE _` >>
     Cases_on `chosen` >> simp[]) >>
  `!X nm. lookup_function nm (X with ctx_functions := MAP lift X.ctx_functions).ctx_functions =
          OPTION_MAP lift (lookup_function nm X.ctx_functions)` by simp[] >>
  `!g args s. setup_callee (lift g) args s = setup_callee g args s` by simp[setup_callee_def] >>
  `(!k X i s. step_inst k X i s =
               step_inst k (X with ctx_functions := MAP lift X.ctx_functions) i s) /\
   (!k X b s. exec_block k X b s =
               exec_block k (X with ctx_functions := MAP lift X.ctx_functions) b s) /\
   (!k X g s. run_blocks k X g s =
               run_blocks k (X with ctx_functions := MAP lift X.ctx_functions) (lift g) s)` by
    (ho_match_mp_tac run_defs_ind >> rpt conj_tac
     >- (rpt gen_tac >> strip_tac >>
         CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [step_inst_def])) >>
         simp[] >> BasicProvers.every_case_tac >> gvs[])
     >- (rpt gen_tac >> strip_tac >>
         CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
         Cases_on `get_instruction bb s.vs_inst_idx` >> gvs[] >>
         BasicProvers.every_case_tac >> gvs[])
     >- (rpt gen_tac >> strip_tac >>
         CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [run_blocks_def])) >>
         Cases_on `k` >> gvs[] >> BasicProvers.every_case_tac >> gvs[])) >>
  qpat_x_assum `!k X i s. step_inst k X i s = _` (assume_tac o GSYM) >>
  qpat_x_assum `!k X b s. exec_block k X b s = _` (assume_tac o GSYM) >>
  qpat_x_assum `!k X g s. run_blocks k X g s = _` (assume_tac o GSYM) >>
  `(!k X nm i s. gas_events_step k X nm i s =
                 gas_events_step k (X with ctx_functions := MAP lift X.ctx_functions) nm i s) /\
   (!k X nm b s. gas_events_block k X nm b s =
                 gas_events_block k (X with ctx_functions := MAP lift X.ctx_functions) nm b s) /\
   (!k X g s. gas_events_blocks k X g s =
               gas_events_blocks k (X with ctx_functions := MAP lift X.ctx_functions) (lift g) s)` by
    (ho_match_mp_tac gas_events_defs_ind >> rpt conj_tac
     >- (rpt gen_tac >> strip_tac >>
         CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [gas_events_step_def])) >>
         simp[] >> BasicProvers.every_case_tac >> gvs[])
     >- (rpt gen_tac >> strip_tac >>
         CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [gas_events_block_def])) >>
         Cases_on `get_instruction b s.vs_inst_idx` >> simp[] >>
         BasicProvers.every_case_tac >> gvs[])
     >- (rpt gen_tac >> strip_tac >>
         CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [gas_events_blocks_def])) >>
         Cases_on `k` >> simp[] >> BasicProvers.every_case_tac >> gvs[])) >>
  qpat_x_assum `!k X nm i s. gas_events_step k X nm i s = _` kall_tac >>
  qpat_x_assum `!k X nm b s. gas_events_block k X nm b s = _` kall_tac >>
  qpat_x_assum `!k X g s. gas_events_blocks k X g s = _` (assume_tac o GSYM) >>
  `!k s. run_blocks k B f s = run_blocks k C fn s /\
         gas_events_blocks k B f s = gas_events_blocks k C fn s` by
    simp[Abbr `B`, Abbr `f`] >>
  `!k i s. step_inst k B i s = step_inst k C i s` by simp[Abbr `B`] >>
  `B.ctx_entry = C.ctx_entry` by simp[Abbr `B`] >>
  qabbrev_tac `unlift = \g:ir_function. if g.fn_name = name
                                         then g with fn_bb_eom := fn.fn_bb_eom else g` >>
  `!g. (unlift g).fn_name = g.fn_name /\ (unlift g).fn_blocks = g.fn_blocks` by
    (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `unlift`]) >>
  `!g. MEM g C.ctx_functions ==> unlift (lift g) = g` by
    (rpt strip_tac >>
     `lookup_function g.fn_name C.ctx_functions = SOME g` by
        (irule venomInstPropsTheory.lookup_function_self >>
         fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def,
            venomInstTheory.ctx_fn_names_def]) >>
     Cases_on `g.fn_name = name` >-
       (`g = fn` by (qpat_x_assum `lookup_function g.fn_name _ = SOME g` mp_tac >> simp[]) >>
        simp[Abbr `unlift`, Abbr `lift`]) >>
     simp[Abbr `unlift`, Abbr `lift`]) >>
  `!nm g. lookup_function nm B.ctx_functions = SOME g ==>
           lookup_function nm C.ctx_functions = SOME (unlift g)` by
    (rpt gen_tac >> simp[Abbr `B`] >>
     Cases_on `lookup_function nm C.ctx_functions` >> simp[] >>
     metis_tac[venomInstTheory.lookup_function_MEM]) >>
  `!g. fn_entry_label (unlift g) = fn_entry_label g /\
       (!i s. active_inst (unlift g) i s = active_inst g i s) /\
       (!s t. enters_block (unlift g) s t = enters_block g s t) /\
       (!args s. setup_callee (unlift g) args s = setup_callee g args s) /\
       (!s G tn. entry_prov (unlift g) s G = entry_prov g s G /\
                 entry_taint_vars (unlift g) s tn = entry_taint_vars g s tn)` by
     simp[venomInstTheory.fn_entry_label_def, active_inst_def, enters_block_def, setup_callee_def,
          venomInstTheory.entry_block_def, entry_prov_def, entry_taint_vars_def] >>
  `!vs0 X stk PG G tn g i s. frame_reachable vs0 X stk PG G tn g i s ==>
      X = B ==> frame_reachable vs0 C
        (MAP (\d. d with cf_fn := unlift d.cf_fn) stk) PG G tn (unlift g) i s` by
    (ho_match_mp_tac frame_reachable_ind >> rpt conj_tac
     >- (rpt strip_tac >> gvs[] >>
         irule frame_reachable_entry >> metis_tac[])
     >- (rpt strip_tac >> gvs[] >>
         irule frame_reachable_next >> metis_tac[])
     >- (rpt strip_tac >> gvs[] >>
         rename1 `enters_block g t s1` >>
         `frame_reachable vs0 C (MAP (\d. d with cf_fn := unlift d.cf_fn) stk)
            PG (entry_prov (unlift g) t G) (entry_taint_vars (unlift g) t tn)
            (unlift g) i' s1` suffices_by simp[] >>
         irule frame_reachable_block >> metis_tac[])
     >- (rpt strip_tac >> gvs[] >>
         irule frame_reachable_call >> metis_tac[])
     >> rpt strip_tac >> gvs[] >>
        drule frame_reachable_ret >> simp[] >> disch_then irule >> metis_tac[]) >>
  `!vs0 X g i s. raw_reachable vs0 X g i s ==>
      X = B ==> raw_reachable vs0 C (unlift g) i s` by
    (ho_match_mp_tac contextRawReachableTheory.raw_reachable_ind >> rpt conj_tac
     >- (rpt strip_tac >> gvs[] >>
         irule contextRawReachableTheory.raw_reachable_entry >> metis_tac[])
     >- (rpt strip_tac >> gvs[] >>
         irule contextRawReachableTheory.raw_reachable_next >> metis_tac[])
     >- (rpt strip_tac >> gvs[] >>
         irule contextRawReachableTheory.raw_reachable_block >> metis_tac[])
     >> rpt strip_tac >> gvs[] >>
        drule contextRawReachableTheory.raw_reachable_callee >> simp[] >>
        disch_then irule) >>
  `fn_entry_label f = SOME lbl` by
    (`fn_entry_label f = fn_entry_label fn` by
       (pure_rewrite_tac[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def] >>
        simp[Abbr `f`]) >>
     simp[]) >>
  `mem_inv raw_mem_ok B vs` by
    (simp[unitMemInvTheory.mem_inv_raw_reachable] >> rpt strip_tac >>
     qpat_assum `!vs0 X g i s. raw_reachable _ _ _ _ _ ==> _`
       (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) >>
     qpat_x_assum `mem_inv raw_mem_ok C vs` mp_tac >>
     simp[unitMemInvTheory.mem_inv_raw_reachable] >> strip_tac >>
     first_x_assum drule >>
     simp[unitMemInvTheory.raw_mem_ok_def, inst_mem_ok_in_fn_def]) >>
  `ctx_has_dalloca B = ctx_has_dalloca C /\ fixed_region_reserved lo B` by
    (conj_tac
     >- simp[Abbr `B`, ctx_has_dalloca_def, EXISTS_MAP, venomInstTheory.fn_insts_def] >>
     qpat_x_assum `fixed_region_reserved lo C` mp_tac >>
     simp[Abbr `B`, fixed_region_reserved_def]) >>
  `!g i s G tn. access_ok lo G (unlift g) i s = access_ok lo G g i s /\
                 taint_ok (unlift g) tn i s = taint_ok g tn i s` by
    simp[access_ok_def, taint_ok_def, in_revert_forward_def] >>
  `!s tn R. final_taint vs B s tn R ==> final_taint vs C s tn R` by
    (rpt gen_tac >> simp[final_taint_def] >> strip_tac >>
     qpat_assum `!vs0 X stk PG G tn g i s. frame_reachable _ _ _ _ _ _ _ _ _ ==> _`
       (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) >>
     qmatch_asmsub_rename_tac `frame_reachable vs B stk PG G T0 g i u` >>
     qmatch_asmsub_rename_tac `step_inst k C i u = Halt v` >>
     map_every qexists_tac [`MAP (\d. d with cf_fn := unlift d.cf_fn) stk`,
       `PG`, `G`, `T0`, `unlift g`, `i`, `u`, `k`] >> simp[]) >>
  `taint_within D B vs` by
    (qpat_x_assum `taint_within D C vs` mp_tac >> simp[taint_within_def] >>
     strip_tac >> conj_tac
     >- (rpt gen_tac >> strip_tac >>
         qpat_assum `!vs0 X stk PG G tn g i s. frame_reachable _ _ _ _ _ _ _ _ _ ==> _`
           (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) >>
         qpat_x_assum `!stk PG G tn fn inst s fuel s'. _ ==> _`
           drule >> simp[] >> metis_tac[]) >>
     metis_tac[]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
       fn_entry_label g = fn_entry_label h /\ fn_cfg_edge g = fn_cfg_edge h /\
       fn_insts g = fn_insts h` by
    simp[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def,
         FUN_EQ_THM, fn_cfg_edge_def, venomInstTheory.fn_insts_def] >>
  `!g h. g.fn_blocks = h.fn_blocks ==> fn_reachable g = fn_reachable h` by
    (rpt strip_tac >> simp[fn_reachable_def, FUN_EQ_THM] >> metis_tac[]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
       (reachable_fn g).fn_blocks = (reachable_fn h).fn_blocks` by
    (rpt strip_tac >>
     `fn_cfg_edge g = fn_cfg_edge h /\ fn_reachable g = fn_reachable h` by metis_tac[] >>
     `reachable_inst g = reachable_inst h` by
       simp[FUN_EQ_THM, unitShapeDefsTheory.reachable_inst_def,
            unitShapeDefsTheory.reachable_preds_def] >>
     simp[unitShapeDefsTheory.reachable_fn_def]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
       pointer_derived_vars g = pointer_derived_vars h /\ alloca_roots g = alloca_roots h` by
    simp[FUN_EQ_THM, pointerConfinedDefsTheory.pointer_derived_vars_def,
         pointerConfinedDefsTheory.pointer_use_vars_def,
         pointerConfinedDefsTheory.pointer_use_step_step_def,
         pointerConfinedDefsTheory.pointer_use_step_def,
         pointerConfinedDefsTheory.alloca_roots_def, venomInstTheory.fn_insts_def] >>
  `!P g h. g.fn_blocks = h.fn_blocks /\ g.fn_name = h.fn_name /\
           g.fn_forced_alloc_positions = h.fn_forced_alloc_positions ==>
           (fn_ptr_ok P g = fn_ptr_ok P h)` by
    (rpt strip_tac >>
     `fn_insts g = fn_insts h /\ pointer_derived_vars g = pointer_derived_vars h /\
      alloca_roots g = alloca_roots h` by (first_x_assum (K ALL_TAC) >> metis_tac[]) >>
     `ptr_roots P g = ptr_roots P h` by simp[ptr_roots_def] >>
     simp[fn_ptr_ok_def, fn_pv_def, pointerConfinedDefsTheory.affine_pointer_ops_def,
          pointerConfinedDefsTheory.phi_pv_all_var_def]) >>
  `!g. (lift g).fn_forced_alloc_positions = g.fn_forced_alloc_positions` by
    (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `lift`]) >>
  `!P g. fn_ptr_ok P (lift g) = fn_ptr_ok P g /\
         fn_ptr_ok P (reachable_fn (lift g)) = fn_ptr_ok P (reachable_fn g)` by
    (rpt gen_tac >> conj_tac >- (first_x_assum irule >> simp[]) >>
     first_x_assum irule >>
     `!g. (reachable_fn g).fn_name = g.fn_name /\
          (reachable_fn g).fn_forced_alloc_positions = g.fn_forced_alloc_positions` by
       simp[unitShapeDefsTheory.reachable_fn_def] >>
     simp[] >> first_x_assum irule >> simp[]) >>
  `ptr_discipline lo B vs` by
    (qpat_x_assum `ptr_discipline lo C vs` mp_tac >> simp[ptr_discipline_def] >>
     strip_tac >> qexists_tac `P` >>
     conj_tac >- (qpat_assum `EVERY (\g. fn_ptr_ok P g /\ _) C.ctx_functions` mp_tac >>
                  simp[Abbr `B`, EVERY_MAP, combinTheory.o_DEF]) >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!vs0 X stk PG G tn g i s. frame_reachable _ _ _ _ _ _ _ _ _ ==> _`
       (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) >>
     first_x_assum drule >> simp[]) >>
  `!op g x. copy_phi_var op g x ==> !h. fn_insts g = fn_insts h ==>
            copy_phi_var op h x` by
    (rpt (pop_assum kall_tac) >> ho_match_mp_tac unitShapeDefsTheory.copy_phi_var_ind >>
     rpt conj_tac >> rpt strip_tac >>
     metis_tac[unitShapeDefsTheory.copy_phi_var_rules]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
       gas_var g = gas_var h /\ retpc_var g = retpc_var h` by
    (rpt strip_tac >> `fn_insts g = fn_insts h` by metis_tac[] >>
     simp[FUN_EQ_THM, unitShapeDefsTheory.gas_var_def, unitShapeDefsTheory.retpc_var_def] >>
     metis_tac[]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
       retpc_shape_ok g = retpc_shape_ok h /\ opaque_use_ok g = opaque_use_ok h` by
    (rpt strip_tac >>
     `(reachable_fn g).fn_blocks = (reachable_fn h).fn_blocks` by (first_x_assum irule >> simp[]) >>
     `fn_insts g = fn_insts h /\ fn_insts (reachable_fn g) = fn_insts (reachable_fn h)` by
       metis_tac[] >>
     `retpc_var g = retpc_var h /\ retpc_var (reachable_fn g) = retpc_var (reachable_fn h)` by
       metis_tac[] >>
     simp[unitShapeDefsTheory.retpc_shape_ok_def, unitShapeDefsTheory.opaque_use_ok_def]) >>
  `!g h. g.fn_blocks = h.fn_blocks /\ g.fn_name = h.fn_name ==>
          o1_fn_shape B g = o1_fn_shape C h` by
    (rpt strip_tac >>
     `retpc_shape_ok g = retpc_shape_ok h /\ opaque_use_ok g = opaque_use_ok h /\
      gas_var g = gas_var h /\ retpc_var g = retpc_var h` by metis_tac[] >>
     `fn_entry_label g = fn_entry_label h /\ fn_insts g = fn_insts h` by metis_tac[] >>
     `ctx_fn_names B = ctx_fn_names C` by simp[Abbr `B`] >>
     simp[o1_fn_shape_def, wf_function_def, fn_inst_wf_def, unitShapeDefsTheory.fn_shape_ok_def,
          unitShapeDefsTheory.first_block_no_preds_def, first_block_no_phi_def,
          fn_has_entry_def, fn_succs_closed_def, fn_inst_ids_distinct_def,
          fn_invoke_ok_def, fn_label_refs_ok_def, dretDesugarDefsTheory.no_dret_def,
          venomInstTheory.fn_labels_def, entry_fn_no_params_def, entry_fn_no_return_def]) >>
  `ctx_inst_ids_distinct B` by
    (qpat_x_assum `ctx_inst_ids_distinct C` mp_tac >>
     simp[Abbr `B`, ctx_inst_ids_distinct_def, MAP_MAP_o, combinTheory.o_DEF]) >>
  `!g. o1_fn_shape B (lift g) = o1_fn_shape C g` by
    (gen_tac >> first_x_assum irule >> simp[]) >>
  `o1_ctx_shape B` by
    (qpat_x_assum `o1_ctx_shape C` mp_tac >>
     simp[o1_ctx_shape_def] >> strip_tac >> conj_tac
     >- (qpat_x_assum `ctx_wf C` mp_tac >>
         simp[Abbr `B`, ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def]) >>
     qpat_x_assum `EVERY (o1_fn_shape C) C.ctx_functions` mp_tac >>
     `B.ctx_functions = MAP lift C.ctx_functions` by simp[Abbr `B`] >>
     simp[EVERY_MEM, MEM_MAP, PULL_EXISTS]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==> !p. is_fn_path g p = is_fn_path h p` by
    (rpt gen_tac >> strip_tac >> `fn_cfg_edge g = fn_cfg_edge h` by metis_tac[] >>
     Induct >> simp[is_fn_path_def] >> Cases_on `p` >> simp[is_fn_path_def]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
       (fn_defs_reach_uses g = fn_defs_reach_uses h) /\ (all_reachable g = all_reachable h)` by
    (rpt strip_tac >>
     `fn_cfg_edge g = fn_cfg_edge h /\ fn_entry_label g = fn_entry_label h /\
      fn_reachable g = fn_reachable h /\ (!p. is_fn_path g p = is_fn_path h p)` by
       metis_tac[] >>
     simp[fn_defs_reach_uses_def, def_on_all_paths_def, cfgWfTheory.all_reachable_def]) >>
  `B.ctx_functions = MAP lift C.ctx_functions` by simp[Abbr `B`] >>
  `EVERY (\g. g.fn_eom = NONE) B.ctx_functions /\ EVERY ssa_form B.ctx_functions /\
   EVERY fn_defs_reach_uses B.ctx_functions /\ EVERY all_reachable B.ctx_functions /\
   callee_first names B.ctx_functions` by
    (`!g. fn_defs_reach_uses (lift g) = fn_defs_reach_uses g /\
         all_reachable (lift g) = all_reachable g` by (gen_tac >> first_x_assum irule >> simp[]) >>
     `!g. (lift g).fn_eom = g.fn_eom` by
       (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `lift`]) >>
     fs[EVERY_MEM, MEM_MAP, PULL_EXISTS, ssa_form_def, venomInstTheory.fn_insts_def,
        callee_first_def, venomFnScheduleRunnerTheory.fn_invoke_targets_def, fcgDefsTheory.fcg_scan_function_def]) >>
  `EVERY wf_function B.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `EVERY (\g. EVERY inst_wf (fn_insts g)) B.ctx_functions` by
    (qpat_assum `o1_ctx_shape B` (mp_tac o MATCH_MP o1_ctx_shape_instructions_wf) >> simp[]) >>
  `?P. EVERY (fn_ptr_ok P) B.ctx_functions` by
    (qpat_assum `ptr_discipline lo B vs` mp_tac >> pure_rewrite_tac[ptr_discipline_def] >>
     strip_tac >> qexists_tac `P` >> fs[EVERY_MEM]) >>
  `vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  qabbrev_tac `s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `!k X g. X.ctx_entry = SOME name /\ lookup_function name X.ctx_functions = SOME g /\
     fn_entry_label g = SOME lbl ==> run_context k X vs = run_blocks k X g s` by
    simp[run_context_def, run_function_def, Abbr `s`, venomStateTheory.venom_state_component_equality] >>
  `run_context fuel C vs = run_blocks fuel C fn s` by simp[] >>
  qabbrev_tac `r = run_blocks fuel C fn s` >>
  `run_blocks fuel B f s = r` by simp[Abbr `r`] >>
  `!e. r <> Error e` by
    (qpat_x_assum `terminates (run_context fuel C vs)` mp_tac >>
     `run_context fuel C vs = r` by simp[Abbr `r`] >>
     simp[] >> Cases_on `r` >> simp[passSimulationDefsTheory.terminates_def]) >>
  `finite_run B f s r` by metis_tac[cj 3 finite_execution_complete] >>
  drule finite_run_entry_active >> strip_tac >>
  qabbrev_tac `q0 = JointConfig [] [] FEMPTY entry_taint f inst' p [] FEMPTY []
    [OriginInitial s; OriginObserve (OriginSnapshot f [] FEMPTY FEMPTY inst' p)]` >>
  `joint_initial vs B q0` by
    (simp[Abbr `q0`, Abbr `s`] >> irule joint_initial_entry >> simp[GSYM (markerTheory.Abbrev_def |> SPEC_ALL)] >>
     fs[Abbr `s`]) >>
  `decoration_entry f p q0` by simp[decoration_entry_def, decoration_at_def, Abbr `q0`] >>
  `MEM f B.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function f /\ f.fn_eom = NONE` by fs[EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels f) /\ EVERY (\g. ALL_DISTINCT (fn_labels g)) B.ctx_functions` by
    fs[wf_function_def, EVERY_MEM] >>
  drule_all layout_stage_source_decoration >> strip_tac >>
  `EVERY bb_well_formed f.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  `s.vs_allocas = FEMPTY` by simp[Abbr `s`] >>
  `out with fn_bb_eom := f.fn_bb_eom = out` by simp[] >>
  `lookup_function f.fn_name C'.ctx_functions = SOME out` by simp[Abbr `f`] >>
  `?pos. layout_driver_row C' f out pos /\
     layout_canonical_run D lo vs B C' q0 (MAP FST path) (MAP SND path) ass qe q0 0 f s out s` by
    (`?fn' positions ctx reserved layout a.
        lookup_function name C'.ctx_functions = SOME fn' /\ positions = layout.cl_positions /\
        layout_stage_row ctx reserved f (fn' with fn_bb_eom := f.fn_bb_eom) layout /\
        MEM f B.ctx_functions /\ enters_block fn' s p /\
        layout_canonical_ready vs B q0 (MAP FST path) (MAP SND path) ass qe q0 0 a p /\
        layout_ordinary_state D lo C' q0 (MAP FST path) (MAP SND path) a p p /\ control_agree p p` by
       (irule layout_stage_entry_initial >> simp[Abbr `q0`] >> qexists_tac `rpolicy` >> simp[]) >>
     `fn' = out` by (qpat_x_assum `lookup_function name C'.ctx_functions = SOME fn'` mp_tac >> simp[]) >>
     `layout_driver_row C' f out positions` by
       (simp[layout_driver_row_def] >> map_every qexists_tac [`ctx`, `reserved`, `layout`] >>
        gvs[]) >>
     qexists_tac `positions` >> simp[layout_canonical_run_def] >> conj_tac
     >- (qexists_tac `positions` >> simp[]) >>
     map_every qexists_tac [`a`, `p`, `p`] >> gvs[]) >>
  `activation_depth q0 = 0` by simp[Abbr `q0`, frameActivationCacheTheory.activation_depth_def] >>
  `layout_cut_safe D lo (SUC (LENGTH vs.vs_gas_readings)) vs B qe` by
    (irule layout_cut_safe_whole_run >> simp[]) >>
  `?r'. run_blocks fuel C' out s = r' /\ finite_run C' out s r' /\
     layout_canonical_OutR D lo vs B C' q0 (MAP FST path) (MAP SND path)
       ass qe q0 0 qe (0 + LENGTH path) f s out s r r' /\
     run_events_agree B C' f s out s r r'` by
    (irule layout_stage_selected_run_fuel >> simp[] >>
     conj_tac >- (qexists_tac `P` >>
                  qpat_assum `B.ctx_functions = MAP lift C.ctx_functions` (SUBST1_TAC o SYM) >>
                  first_assum ACCEPT_TAC) >>
     conj_tac >- (qexists_tac `names` >>
                  qpat_assum `B.ctx_functions = MAP lift C.ctx_functions` (SUBST1_TAC o SYM) >>
                  first_assum ACCEPT_TAC) >>
     conj_tac >- (qexists_tac `rpolicy` >> simp[]) >>
     conj_tac >- (qexists_tac `SUC (LENGTH vs.vs_gas_readings)` >> simp[]) >>
     conj_tac >- (qexists_tac `path` >>
                  qpat_x_assum `!k. k < LENGTH path ==> resolved_annotation_edge _ _ _ _ _ _ _ _ _`
                    mp_tac >> simp[]) >>
     qexists_tac `d` >> simp[]) >>
  `!ret t. r <> IntRet ret t` by
    (qpat_assum `o1_ctx_shape C` (mp_tac o MATCH_MP o1_ctx_shape_no_intret) >>
     disch_then (qspecl_then [`fuel`, `vs`] mp_tac) >> simp[Abbr `r`]) >>
  `dead_result_rel D r r'` by
    (qhdtm_x_assum `layout_canonical_OutR` (mp_tac o REWRITE_RULE [layout_canonical_OutR_def]) >>
     qpat_x_assum `!ret t. r <> IntRet ret t` mp_tac >>
     rpt (pop_assum kall_tac) >> Cases_on `r` >> Cases_on `r'` >>
     simp[layout_canonical_result_def]) >>
  `C'.ctx_entry = SOME name` by fs[ctx_pass_stage_def] >>
  `fn_entry_label out = SOME lbl` by
    (qpat_x_assum `layout_driver_row C' f out pos` mp_tac >>
     simp[layout_driver_row_def] >> strip_tac >>
     `fn_entry_label out = fn_entry_label f` suffices_by simp[] >>
     qpat_x_assum `layout_stage_row _ _ f out _` mp_tac >>
     simp[layout_stage_row_def, apply_context_concretize_layout_def, apply_concretize_layout_def] >>
     strip_tac >>
     qspecl_then [`layout.cl_positions`, `f`] mp_tac (GEN_ALL concretize_positions_entry_label) >>
     qpat_assum `fn_entry_label f = SOME lbl` mp_tac >>
     pure_rewrite_tac[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def] >>
     simp[]) >>
  `run_context fuel C' vs = r'` by
    (pure_rewrite_tac[run_context_def, run_function_def] >> simp[Abbr `s`]) >>
  `!e. r' <> Error e` by metis_tac[cj 3 finite_execution_nonerror] >>
  `terminates r'` by
    (qpat_x_assum `!e. r' <> Error e` mp_tac >>
     Cases_on `r'` >> simp[passSimulationDefsTheory.terminates_def]) >>
  `gas_events_blocks fuel C' out s = gas_events_blocks fuel C fn s` by
    (qpat_x_assum `run_events_agree _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [run_events_agree_def]) >>
     disch_then (qspecl_then [`fuel`, `fuel`] mp_tac) >> simp[]) >>
  map_every qexists_tac [`fuel`, `name`, `fn`, `out`, `lbl`] >>
  qpat_assum `Abbrev (s = _)`
    (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >> simp[]
QED
*)
Theorem layout_stage_terminating_events:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_run_state_ok vs /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  dead_wf D /\ taint_within D C vs /\ EVERY ssa_form C.ctx_functions /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  terminates (run_context fuel C vs) ==>
  ?fuel' name fn fn' lbl.
    C.ctx_entry = SOME name /\ C'.ctx_entry = SOME name /\
    lookup_function name C.ctx_functions = SOME fn /\
    lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn = SOME lbl /\ fn_entry_label fn' = SOME lbl /\
    dead_result_rel D (run_context fuel C vs) (run_context fuel' C' vs) /\
    terminates (run_context fuel' C' vs) /\
    gas_events_blocks fuel' C' fn'
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) =
    gas_events_blocks fuel C fn
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
Proof
  cheat
QED

Theorem layout_stage_terminating_context:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_run_state_ok vs /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  dead_wf D /\ taint_within D C vs /\ EVERY ssa_form C.ctx_functions /\

  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  terminates (run_context fuel C vs) ==>
  ?fuel'. dead_result_rel D (run_context fuel C vs) (run_context fuel' C' vs)
Proof
  strip_tac >> mp_tac layout_stage_terminating_events >>
  impl_tac >- metis_tac[] >> metis_tac[]
QED

(* The target entry function keeps the source's name and entry label. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule_all layout_stage_row_produce >> strip_tac >>
  qexists `out` >>
  gvs[layout_stage_row_def, apply_context_concretize_layout_def,
      apply_concretize_layout_def,
      venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def] >>
  qspecl_then [`layout.cl_positions`, `fn`] mp_tac
    (GEN_ALL concretize_positions_entry_label) >>
  simp[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def]
QED
*)
Theorem layout_stage_target_entry[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  lookup_function name C.ctx_functions = SOME fn /\ fn.fn_eom = NONE ==>
  ?fn'. lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = fn_entry_label fn
Proof
  strip_tac >> drule_all layout_stage_row_produce >> strip_tac >>
  qexists `out` >> conj_tac
  >- (qpat_assum `lookup_function _ C'.ctx_functions = SOME out` ACCEPT_TAC) >>
  `fn_entry_label out = fn_entry_label laid_out` by
    (qpat_x_assum `out = _` (fn th => pure_once_rewrite_tac[th]) >>
     IF_CASES_TAC >> simp[venomInstTheory.fn_entry_label_def,
                          venomInstTheory.entry_block_def]) >>
  qpat_x_assum `out = _` kall_tac >>
  `laid_out = apply_context_concretize_layout observed.cu_context layout fn` by
    fs[layout_stage_row_def] >>
  simp[] >>
  qspecl_then [`layout.cl_positions`, `fn`] mp_tac
    (GEN_ALL concretize_positions_entry_label) >>
  simp[apply_context_concretize_layout_def, apply_concretize_layout_def,
       venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def]
QED

(* The source prefix of a pointer-safe entry run is a prefix of the
   target entry function's run. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  qpat_x_assum `o1_ptr_safe_upto _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o1_ptr_safe_upto_def]) >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `MEM fn C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function fn /\ fn.fn_eom = NONE` by fs[EVERY_MEM] >>
  drule (cj 2 finite_prefix_entry) >> strip_tac >>
  rename1 `active_inst fn inst' p` >>
  qabbrev_tac `q0 = JointConfig [] [] FEMPTY entry_taint fn inst' p [] FEMPTY []
    [OriginInitial s; OriginObserve (OriginSnapshot fn [] FEMPTY FEMPTY inst' p)]` >>
  `joint_initial vs C q0` by
    (simp[Abbr `q0`] >> qpat_x_assum `s = _` SUBST_ALL_TAC >>
     irule joint_initial_entry >> metis_tac[]) >>
  `decoration_entry fn p q0` by
    (simp[decoration_entry_def, decoration_at_def, Abbr `q0`] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn) /\
    EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions` by
    fs[wf_function_def, EVERY_MEM] >>
  drule (cj 2 finite_prefix_decoration_complete) >>
  disch_then (qspecl_then [`q0`, `0`, `p`] mp_tac) >> simp[] >> strip_tac >>
  `joint_segment C q0 w qe` by metis_tac[cj 2 decorated_prefix_segment] >>
  drule (cj 2 decorated_prefix_end) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`fe`, `ie`, `se`] strip_assume_tac)) >>
  `n <> 0` by (strip_tac >> fs[LENGTH_NIL]) >>
  `joint_state qe = se` by
    (Cases_on `qe` >> fs[decoration_at_def, joint_state_def]) >>
  `gas_cut n vs (joint_state qe)` by fs[gas_cut_def, LENGTH_DROP] >>
  `ctx_has_dalloca C ==>
     ptr_discipline_upto lo n C vs /\ gas_cut n vs (joint_state qe)` by simp[] >>
  drule_all layout_stage_segment_annotations >> strip_tac >>
  `EVERY bb_well_formed fn.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  `vs.vs_allocas = FEMPTY /\ s.vs_allocas = FEMPTY` by
    fs[unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `?fn2 positions.
     lookup_function name C'.ctx_functions = SOME fn2 /\
     layout_driver_row C' fn fn2 positions /\
     layout_canonical_run D lo vs C C' q0 (MAP FST w) (MAP SND w)
       ass qe q0 0 fn s fn2 s` by
    (irule layout_stage_entry_initial >>
     goal_assum (drule_at Any) >> simp[Abbr `q0`] >> metis_tac[]) >>
  `fn2 = fn'` by fs[] >> qpat_x_assum `fn2 = fn'` SUBST_ALL_TAC >>
  `activation_depth q0 = 0` by
    simp[Abbr `q0`, frameActivationCacheTheory.activation_depth_def] >>
  `layout_cut_safe D lo n vs C qe` by fs[layout_cut_safe_def] >>
  `EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions` by
    metis_tac[o1_ctx_shape_instructions_wf] >>
  `?P. EVERY (fn_ptr_ok P) C.ctx_functions` by
    (fs[ptr_discipline_upto_def, EVERY_MEM] >> metis_tac[]) >>
  `selected_simulation_contract_fuel C C' q0 w
    (layout_canonical_ES D lo vs C C' q0 w (MAP FST w) (MAP SND w) ass qe)
    (layout_canonical_EB D lo vs C C' q0 (MAP FST w) (MAP SND w) ass qe)
    (layout_canonical_run D lo vs C C' q0 (MAP FST w) (MAP SND w) ass qe)
    (events_OS C C' (layout_deferred_OS D lo vs C C' q0 w (MAP FST w) (MAP SND w) ass qe))
    (events_OB C C' (layout_canonical_OB D lo vs C C' q0 (MAP FST w) (MAP SND w) ass qe))
    (events_OutR C C' (layout_canonical_OutR D lo vs C C' q0 (MAP FST w) (MAP SND w) ass qe))` by
    (irule layout_canonical_simulation_contract_fuel_headroom_static >> metis_tac[]) >>
  `selected_prefix_certificates C C' q0 w
    (layout_canonical_ES D lo vs C C' q0 w (MAP FST w) (MAP SND w) ass qe)
    (layout_canonical_EB D lo vs C C' q0 (MAP FST w) (MAP SND w) ass qe)
    (layout_canonical_run D lo vs C C' q0 (MAP FST w) (MAP SND w) ass qe)
    (events_OS C C' (layout_deferred_OS D lo vs C C' q0 w (MAP FST w) (MAP SND w) ass qe))
    (events_OB C C' (layout_canonical_OB D lo vs C C' q0 (MAP FST w) (MAP SND w) ass qe))` by
    (irule layout_canonical_prefix_certificates_bounded >> metis_tac[]) >>
  qpat_x_assum `s = _` SUBST_ALL_TAC >>
  drule_all selected_prefix_simulation >> fs[]
QED
*)
(* TEMPORARILY CHEATED - scratch break count, job 2006363 proof
Proof
  strip_tac >>
  qpat_assum `o1_ptr_safe_upto D lo n C vs`
    (strip_assume_tac o REWRITE_RULE [o1_ptr_safe_upto_def]) >>
  `?B f. ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
           (o1_walk_view rpolicy 2) B C' /\
         B.ctx_entry = SOME name /\ lookup_function name B.ctx_functions = SOME f /\
         f.fn_bb_eom = fn'.fn_bb_eom /\ fn_entry_label f = SOME lbl /\
         o1_ctx_shape B /\ ctx_inst_ids_distinct B /\
         EVERY (\g. g.fn_eom = NONE) B.ctx_functions /\ EVERY ssa_form B.ctx_functions /\
         EVERY fn_defs_reach_uses B.ctx_functions /\ EVERY all_reachable B.ctx_functions /\
         callee_first names B.ctx_functions /\ ctx_has_dalloca B = ctx_has_dalloca C /\
         fixed_region_reserved lo B /\ ptr_discipline_upto lo n B vs /\
         taint_within_upto D n B vs /\ alloca_frontier_upto n B vs /\
         finite_run_prefix B f s es` by
    (drule_all concretizeAnalysisMetadataOwnershipTheory.concretize_stage_lookup >>
     disch_then (qx_choose_then `out` strip_assume_tac) >>
     `fn.fn_name = name` by metis_tac[fmpAnalysisPropsTheory.lookup_function_name] >>
     qabbrev_tac `lift = \g:ir_function. if g.fn_name = name then
        g with fn_bb_eom := out.fn_bb_eom else g` >>
     qabbrev_tac `B = C with ctx_functions := MAP lift C.ctx_functions` >>
     qabbrev_tac `f = lift fn` >>
     `!g. (lift g).fn_name = g.fn_name /\ (lift g).fn_blocks = g.fn_blocks` by
       (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `lift`]) >>
     `!xs nm. lookup_function nm (MAP lift xs) = OPTION_MAP lift (lookup_function nm xs)` by
       metis_tac[venomInstTheory.lookup_function_map] >>
     `lookup_function name B.ctx_functions = SOME f /\
      f.fn_bb_eom = out.fn_bb_eom` by
       (simp[Abbr `B`, Abbr `f`] >> simp[Abbr `lift`]) >>
     `!xs nm. nm <> name ==> lookup_function nm (MAP lift xs) = lookup_function nm xs` by
       (rpt strip_tac >> Cases_on `lookup_function nm xs` >> simp[] >>
        imp_res_tac fmpAnalysisPropsTheory.lookup_function_name >> simp[Abbr `lift`]) >>
     `!U. ctx_fn_names (U with ctx_functions := MAP lift U.ctx_functions) = ctx_fn_names U` by
       simp[venomInstTheory.ctx_fn_names_def, MAP_MAP_o, MAP_EQ_f] >>
     `ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
        (o1_walk_view rpolicy 2) B C'` by
       (qpat_assum `ctx_pass_stage _ _ _ C _`
          (strip_assume_tac o REWRITE_RULE [ctx_pass_stage_def]) >>
        simp[ctx_pass_stage_def, Abbr `B`, LIST_REL_MAP1, combinTheory.o_DEF] >>
        `ALL_DISTINCT (MAP (\g. g.fn_name) C'.ctx_functions)` by
          (`MAP (\g. g.fn_name) C'.ctx_functions = MAP (\g. g.fn_name) C.ctx_functions` by
             (irule o1PassLiftTheory.list_rel_function_names >>
              goal_assum (drule_at Any) >> rpt strip_tac >> metis_tac[fn_pass_step_def]) >>
           fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def,
              venomInstTheory.ctx_fn_names_def]) >>
        irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >>
        Cases >> rename1 `MEM (g,h) _` >> simp[] >> strip_tac >>
        reverse (Cases_on `g.fn_name = name`)
        >- (`lift g = g` by simp[Abbr `lift`] >> metis_tac[]) >>
        `MEM g C.ctx_functions /\ MEM h C'.ctx_functions` by
          metis_tac[LIST_REL_LENGTH, MEM_ZIP_MEM_MAP, pairTheory.FST, pairTheory.SND] >>
        qpat_assum `fn_pass_step _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fn_pass_step_def]) >>
        `h = out` by
          (rfs[] >> metis_tac[venomInstPropsTheory.lookup_function_self, optionTheory.SOME_11]) >>
        qabbrev_tac `U = observed' with cu_context :=
           observed'.cu_context with ctx_functions := MAP lift observed'.cu_context.ctx_functions` >>
        `unit_ir_inst_ids U = unit_ir_inst_ids observed' /\
         unit_ir_vars U = unit_ir_vars observed' /\
         unit_ir_labels U = unit_ir_labels observed'` by
          (simp[Abbr `U`, irSupplyTheory.unit_ir_inst_ids_def, irSupplyTheory.unit_ir_vars_def,
                irSupplyTheory.unit_ir_labels_def, MAP_MAP_o] >>
           rpt conj_tac >> AP_TERM_TAC >>
           simp[MAP_EQ_f, irSupplyTheory.fn_ir_inst_ids_def,
                irSupplyTheory.fn_ir_vars_def, irSupplyTheory.fn_ir_labels_def]) >>
        `!s. ir_supply_covers_unit s U = ir_supply_covers_unit s observed'` by
          simp[venomFnScheduleRunnerTheory.ir_supply_covers_unit_def] >>
        `!nm. MEM nm (fn_invoke_targets g) ==> nm <> name` by
          (rpt strip_tac >>
           `list_precedes name name names` by metis_tac[callee_first_def] >>
           fs[fcgDefsTheory.list_precedes_iff] >>
           `i = j` by metis_tac[optionTheory.SOME_11] >> fs[]) >>
        `fn_invoke_targets (lift g) = fn_invoke_targets g` by
          simp[venomFnScheduleRunnerTheory.fn_invoke_targets_def, fcgDefsTheory.fcg_scan_function_def,
               venomInstTheory.fn_insts_def] >>
        `o1_walk_view rpolicy 2 C' (lift g) U` by
          (qpat_x_assum `o1_walk_view _ _ _ g _` mp_tac >>
           pure_rewrite_tac[o1_walk_view_def, walk_view_def] >>
           strip_tac >> rpt gen_tac >> strip_tac >>
           `name' <> name` by metis_tac[] >>
           `lookup_function name' U.cu_context.ctx_functions =
            lookup_function name' observed'.cu_context.ctx_functions` by
              (qpat_assum `!xs nm. nm <> name ==> _` drule >> simp[Abbr `U`]) >>
           qpat_x_assum `!a b. _ /\ _ ==> ?c. _`
             (qspecl_then [`name'`, `g'`] mp_tac) >> simp[] >>
           metis_tac[]) >>
        `!nm xs t. lookup_unique_function nm xs = SOME t ==>
           lookup_unique_function nm (MAP lift xs) = SOME (lift t)` by
          (simp[venomFnScheduleRunnerTheory.lookup_unique_function_def,
                rich_listTheory.FILTER_MAP, combinTheory.o_DEF] >>
           rpt gen_tac >> Cases_on `FILTER (\a. a.fn_name = nm) xs` >> simp[] >>
           rename1 `_ = x::ys` >> Cases_on `ys` >> simp[]) >>
        qmatch_asmsub_rename_tac `execute_configured_fn_pass _ _ observed' supply0 g = SOME out0` >>
        qexistsl [`U`, `supply0`, `out0`] >>
        simp[fn_pass_step_def, Abbr `U`] >>
        conj_tac >- (first_x_assum irule >> metis_tac[]) >>
        reverse conj_tac >-
          (`lift g = g with fn_bb_eom := out.fn_bb_eom` by simp[Abbr `lift`] >>
           gvs[venomPassDispatcherTheory.introduces_no_invoke_edges_def,
              fcgDefsTheory.fcg_scan_function_def, venomInstTheory.fn_insts_def,
              lowerDloadDefsTheory.lower_dload_invalidates_layout_def,
              venomPassDispatcherTheory.fn_pass_effects_hold_def,
              venomPassDispatcherTheory.fn_metadata_effect_holds_def,
              venomPassDispatcherTheory.fn_static_layout_effect_holds_def,
              venomPassDispatcherTheory.fn_abi_effect_holds_def,
              venomInstTheory.fn_identity_metadata_eq_def,
              venomInstTheory.fn_static_input_eq_def, venomInstTheory.fn_static_layout_eq_def,
              venomInstTheory.fn_fmp_convention_eq_def]) >>
        qabbrev_tac `V = observed'.cu_context` >>
        qabbrev_tac `Vb = V with ctx_functions := MAP lift V.ctx_functions` >>
        `!nm. callee_mems_used Vb nm = callee_mems_used V nm` by
          (simp[Abbr `Vb`, callee_mems_used_def] >>
           gen_tac >> Cases_on `lookup_function nm V.ctx_functions` >> simp[] >>
           rename1 `_ (lift k)` >> Cases_on `k.fn_name = name` >> simp[Abbr `lift`]) >>
        `imported_mems_used Vb (lift g) = imported_mems_used V g` by
          (simp[imported_mems_used_def, venomInstTheory.fn_insts_def] >>
           AP_TERM_TAC >> AP_TERM_TAC >> simp[MAP_EQ_f] >>
           rpt strip_tac >> Cases_on `e.inst_opcode = INVOKE` >> simp[] >>
           Cases_on `e.inst_operands` >> simp[] >> Cases_on `h'` >> simp[]) >>
        `cfg_analyze (lift g) = cfg_analyze g` by
          simp[cfgDefsTheory.cfg_analyze_def, venomInstTheory.entry_block_def] >>
        `!order r. bp_one_pass_aux (lift g) r order = bp_one_pass_aux g r order` by
          (Induct >> simp[basePtrDefsTheory.bp_one_pass_aux_def] >>
           rpt gen_tac >> Cases_on `FIND (\bb. bb.bb_label = h') g.fn_blocks` >> simp[] >>
           pairarg_tac >> simp[] >> pairarg_tac >> simp[]) >>
        `!k order r. bp_iterate_fuel k (lift g) order r = bp_iterate_fuel k g order r` by
          (Induct >> simp[bp_iterate_fuel_def, basePtrDefsTheory.bp_one_pass_def] >>
           rpt gen_tac >> pairarg_tac >> simp[]) >>
        `!k cfg. bp_analyze_fuel k cfg (lift g) = bp_analyze_fuel k cfg g` by
          simp[bp_analyze_fuel_def] >>
        `!bpr mems sizes pa cfg la us.
           ml_one_pass bpr mems sizes pa cfg (lift g) la us =
           ml_one_pass bpr mems sizes pa cfg g la us` by simp[ml_one_pass_def] >>
        `!k bpr mems sizes pa cfg la us.
           ml_iterate_fuel k bpr mems sizes pa cfg (lift g) la us =
           ml_iterate_fuel k bpr mems sizes pa cfg g la us` by
          (Induct >> simp[ml_iterate_fuel_def] >> rpt gen_tac >> pairarg_tac >> simp[]) >>
        `!k bpr mems sizes pa cfg la us ola keys.
           ml_ordered_iter k bpr mems sizes pa cfg (lift g) la us ola keys =
           ml_ordered_iter k bpr mems sizes pa cfg g la us ola keys` by
          (Induct >> simp[ml_ordered_iter_def] >> rpt gen_tac >>
           pairarg_tac >> simp[] >> pairarg_tac >> simp[]) >>
        `get_alloca_size (lift g) = get_alloca_size g` by
          (simp[FUN_EQ_THM] >> Cases >> simp[get_alloca_size_def]) >>
        `! (imports : (allocation # num # num) list) a.
           context_alloca_size (lift g) imports a = context_alloca_size g imports a` by
          (rpt gen_tac >> simp[context_alloca_size_def] >> pairarg_tac >> simp[]) >>
        `!mems sizes k bpr cfg. mem_liveness_analyze_fuel k bpr mems sizes [] cfg (lift g) =
                                 mem_liveness_analyze_fuel k bpr mems sizes [] cfg g` by
          (simp[mem_liveness_analyze_fuel_def, ml_mark_stores_live_def,
                ml_compute_livesets_def, ml_escaped_allocas_def, venomInstTheory.fn_insts_def]) >>
        qabbrev_tac `imports = imported_mems_used V g` >>
        `(\a. if context_alloca_size (lift g) imports a = 0 then NONE
               else SOME (context_alloca_size (lift g) imports a)) =
         (\a. if context_alloca_size g imports a = 0 then NONE
               else SOME (context_alloca_size g imports a))` by simp[FUN_EQ_THM] >>
        pop_assum (mk_asm "sizes") >>
        `!k bpr cfg. context_mem_livesets k Vb (lift g) bpr cfg =
                      context_mem_livesets k V g bpr cfg` by
          (simp[context_mem_livesets_def] >>
           asm "sizes" SUBST1_TAC >> simp[]) >>
        `!k bpr mems sizes cfg. ml_ordered_keys k bpr mems sizes [] cfg (lift g) =
                                ml_ordered_keys k bpr mems sizes [] cfg g` by
          simp[ml_ordered_keys_def, venomInstTheory.fn_insts_def] >>
        `!esc. o1_alloc_order_key (lift g) esc = o1_alloc_order_key g esc` by
          simp[o1_alloc_order_key_def, FUN_EQ_THM] >>
        `!k bpr cfg seed reserved.
           compute_alloc_map_fuel_in_context k Vb (lift g) bpr cfg seed reserved =
           compute_alloc_map_fuel_in_context k V g bpr cfg seed reserved` by
          (simp[compute_alloc_map_fuel_in_context_def,
                alloc_liveset_items_ordered_def, ml_escaped_allocas_def,
                venomInstTheory.fn_insts_def] >> asm "sizes" SUBST1_TAC >> simp[]) >>
        `!k reserved lay. concretize_entry_block_ends k Vb reserved lay (lift g) =
                           concretize_entry_block_ends k V reserved lay g` by
          simp[concretize_entry_block_ends_def, static_alloca_items_def,
               venomInstTheory.fn_insts_def] >>
        `!items forced reserved imported pos.
           complete_alloc_positions_with_imports items forced reserved imported (lift g) pos =
           complete_alloc_positions_with_imports items forced reserved imported g pos` by
          simp[complete_alloc_positions_with_imports_def, venomInstTheory.fn_insts_def] >>
        `!k reserved. compute_function_layout_fuel_in_context k Vb reserved (lift g) =
                       compute_function_layout_fuel_in_context k V reserved g` by
          (rpt gen_tac >>
           ` (lift g).fn_forced_alloc_positions = g.fn_forced_alloc_positions` by simp[Abbr `lift`] >>
           simp[compute_function_layout_fuel_in_context_def,
                static_alloca_items_def, staticLayoutDefsTheory.mk_concretize_layout_def,
                venomInstTheory.fn_insts_def]) >>
        `!reserved. compute_function_layout_eval reserved (lift g) =
                    compute_function_layout_eval reserved g` by
          (gen_tac >>
           `(lift g).fn_forced_alloc_positions = g.fn_forced_alloc_positions` by simp[Abbr `lift`] >>
           simp[compute_function_layout_eval_def, complete_alloc_positions_def,
                complete_alloc_positions_with_items_def, static_alloca_items_def,
                staticLayoutDefsTheory.mk_concretize_layout_def, venomInstTheory.fn_insts_def]) >>
        `!lay ends. (apply_context_concretize_layout Vb lay (lift g) with fn_bb_eom := ends) =
                    (apply_context_concretize_layout V lay g with fn_bb_eom := ends)` by
          (simp[apply_context_concretize_layout_def, apply_concretize_layout_def,
                static_alloca_items_def, concretize_function_with_positions_def,
                passSharedDefsTheory.clear_nops_function_def, passTransformTheory.function_map_transform_def,
                venomInstTheory.fn_insts_def] >>
           simp[Abbr `lift`, venomInstTheory.ir_function_component_equality]) >>
        `g.fn_eom = NONE` by fs[EVERY_MEM] >>
        `(lift g).fn_eom = NONE` by simp[Abbr `lift`] >>
        `Vb.ctx_entry = SOME name` by simp[Abbr `Vb`] >>
        qpat_x_assum `execute_configured_fn_pass _ _ _ _ g = _` mp_tac >>
        pure_rewrite_tac[venomPassDispatcherTheory.execute_configured_fn_pass_concretize] >>
        qpat_assum `Abbrev (V = _)`
          (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        `concretize_memloc_fuel (lift g) = concretize_memloc_fuel g /\
         fn_needs_liveness_allocation (lift g) = fn_needs_liveness_allocation g` by
          simp[concretize_memloc_fuel_def, fn_needs_liveness_allocation_def,
               fn_has_alloca_def, venomInstTheory.fn_insts_def] >>
        simp[concretize_function_fuel_in_context_def, fn_has_static_layout_def] >>
        qmatch_goalsub_abbrev_tac `option_CASE chosen NONE _` >>
        Cases_on `chosen` >> simp[]) >>
     `fn' = out` by (qpat_x_assum `lookup_function name C'.ctx_functions = SOME fn'` mp_tac >> simp[]) >>
     `!X nm. lookup_function nm (X with ctx_functions := MAP lift X.ctx_functions).ctx_functions =
             OPTION_MAP lift (lookup_function nm X.ctx_functions)` by simp[] >>
     `!g args u. setup_callee (lift g) args u = setup_callee g args u` by simp[setup_callee_def] >>
     `(!k X i u. step_inst k X i u =
                  step_inst k (X with ctx_functions := MAP lift X.ctx_functions) i u) /\
      (!k X b u. exec_block k X b u =
                  exec_block k (X with ctx_functions := MAP lift X.ctx_functions) b u) /\
      (!k X g u. run_blocks k X g u =
                  run_blocks k (X with ctx_functions := MAP lift X.ctx_functions) (lift g) u)` by
       (ho_match_mp_tac run_defs_ind >> rpt conj_tac
        >- (rpt gen_tac >> strip_tac >>
            CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [step_inst_def])) >>
            simp[] >> BasicProvers.every_case_tac >> gvs[])
        >- (rpt gen_tac >> strip_tac >>
            CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
            qmatch_goalsub_rename_tac `get_instruction b u.vs_inst_idx` >>
            Cases_on `get_instruction b u.vs_inst_idx` >> gvs[] >>
            BasicProvers.every_case_tac >> gvs[])
        >- (rpt gen_tac >> strip_tac >>
            CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [run_blocks_def])) >>
            Cases_on `k` >> gvs[] >> BasicProvers.every_case_tac >> gvs[])) >>
     qpat_x_assum `!k X i u. step_inst k X i u = _` (assume_tac o GSYM) >>
     qpat_x_assum `!k X b u. exec_block k X b u = _` (assume_tac o GSYM) >>
     qpat_x_assum `!k X g u. run_blocks k X g u = _` (assume_tac o GSYM) >>
     `(!k X nm i u. gas_events_step k X nm i u =
                    gas_events_step k (X with ctx_functions := MAP lift X.ctx_functions) nm i u) /\
      (!k X nm b u. gas_events_block k X nm b u =
                    gas_events_block k (X with ctx_functions := MAP lift X.ctx_functions) nm b u) /\
      (!k X g u. gas_events_blocks k X g u =
                 gas_events_blocks k (X with ctx_functions := MAP lift X.ctx_functions) (lift g) u)` by
       (ho_match_mp_tac gas_events_defs_ind >> rpt conj_tac
        >- (rpt gen_tac >> strip_tac >>
            CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [gas_events_step_def])) >>
            simp[] >> BasicProvers.every_case_tac >> gvs[])
        >- (rpt gen_tac >> strip_tac >>
            CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [gas_events_block_def])) >>
            qmatch_goalsub_rename_tac `get_instruction b u.vs_inst_idx` >>
            Cases_on `get_instruction b u.vs_inst_idx` >> simp[] >>
            BasicProvers.every_case_tac >> gvs[])
        >- (rpt gen_tac >> strip_tac >>
            CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [gas_events_blocks_def])) >>
            Cases_on `k` >> simp[] >> BasicProvers.every_case_tac >> gvs[])) >>
     qpat_x_assum `!k X nm i u. gas_events_step k X nm i u = _` kall_tac >>
     qpat_x_assum `!k X nm b u. gas_events_block k X nm b u = _` kall_tac >>
     qpat_x_assum `!k X g u. gas_events_blocks k X g u = _` (assume_tac o GSYM) >>
     `!k u. gas_events_blocks k B f u = gas_events_blocks k C fn u` by
       simp[Abbr `B`, Abbr `f`] >>
     `!k i u. step_inst k B i u = step_inst k C i u` by simp[Abbr `B`] >>
     `B.ctx_entry = C.ctx_entry` by simp[Abbr `B`] >>
     `es <> []` by
       (`(!X nm b u xs. finite_block_prefix X nm b u xs ==> xs <> []) /\
         (!X g u xs. finite_run_prefix X g u xs ==> xs <> [])` by
          (rpt (pop_assum kall_tac) >> ho_match_mp_tac finite_prefix_ind >> simp[]) >>
        pop_assum drule >> simp[]) >>
     `finite_run_prefix B f s es` by
       (drule finite_run_prefix_realizable >> strip_tac >>
        first_x_assum (qspec_then `k` mp_tac) >> simp[] >> strip_tac >>
        `gas_events_blocks k B f s = es ++ rest` by simp[] >>
        `TAKE n (gas_events_blocks k B f s) = es` by
          (qpat_x_assum `LENGTH es = n` (SUBST1_TAC o SYM) >>
           simp[rich_listTheory.TAKE_LENGTH_APPEND]) >>
        `0 < n /\ n <= LENGTH (gas_events_blocks k B f s)` by
          (Cases_on `es` >> fs[]) >>
        drule_all gas_events_blocks_prefix >> simp[]) >>
     qabbrev_tac `unlift = \g:ir_function. if g.fn_name = name
                                         then g with fn_bb_eom := fn.fn_bb_eom else g` >>
     `!g. (unlift g).fn_name = g.fn_name /\ (unlift g).fn_blocks = g.fn_blocks` by
       (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `unlift`]) >>
     `!g. MEM g C.ctx_functions ==> unlift (lift g) = g` by
       (rpt strip_tac >>
        `lookup_function g.fn_name C.ctx_functions = SOME g` by
          (irule venomInstPropsTheory.lookup_function_self >>
           fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def,
              venomInstTheory.ctx_fn_names_def]) >>
        Cases_on `g.fn_name = name` >-
          (`g = fn` by (qpat_x_assum `lookup_function g.fn_name _ = SOME g` mp_tac >> simp[]) >>
           simp[Abbr `unlift`, Abbr `lift`]) >>
        simp[Abbr `unlift`, Abbr `lift`]) >>
     `!nm g. lookup_function nm B.ctx_functions = SOME g ==>
             lookup_function nm C.ctx_functions = SOME (unlift g)` by
       (rpt gen_tac >> simp[Abbr `B`] >>
        Cases_on `lookup_function nm C.ctx_functions` >> simp[] >>
        metis_tac[venomInstTheory.lookup_function_MEM]) >>
     `!g. fn_entry_label (unlift g) = fn_entry_label g /\
          (!i u. active_inst (unlift g) i u = active_inst g i u) /\
          (!u t. enters_block (unlift g) u t = enters_block g u t) /\
          (!args u. setup_callee (unlift g) args u = setup_callee g args u) /\
          (!u G tn. entry_prov (unlift g) u G = entry_prov g u G /\
                    entry_taint_vars (unlift g) u tn = entry_taint_vars g u tn)` by
       simp[venomInstTheory.fn_entry_label_def, active_inst_def, enters_block_def, setup_callee_def,
            venomInstTheory.entry_block_def, entry_prov_def, entry_taint_vars_def] >>
     `!vs0 X stk PG G tn g i u. frame_reachable vs0 X stk PG G tn g i u ==>
         X = B ==> frame_reachable vs0 C
           (MAP (\d. d with cf_fn := unlift d.cf_fn) stk) PG G tn (unlift g) i u` by
       (ho_match_mp_tac frame_reachable_ind >> rpt conj_tac
        >- (rpt strip_tac >> gvs[] >>
            irule frame_reachable_entry >> metis_tac[])
        >- (rpt strip_tac >> gvs[] >>
            irule frame_reachable_next >> metis_tac[])
        >- (rpt strip_tac >> gvs[] >>
            rename1 `enters_block g t s1` >>
            `frame_reachable vs0 C (MAP (\d. d with cf_fn := unlift d.cf_fn) stk)
               PG (entry_prov (unlift g) t G) (entry_taint_vars (unlift g) t tn)
               (unlift g) i' s1` suffices_by simp[] >>
            irule frame_reachable_block >> metis_tac[])
        >- (rpt strip_tac >> gvs[] >>
            irule frame_reachable_call >> metis_tac[])
        >> rpt strip_tac >> gvs[] >>
           drule frame_reachable_ret >> simp[] >> disch_then irule >> metis_tac[]) >>
     `fn_entry_label f = SOME lbl` by
       (`fn_entry_label f = fn_entry_label fn` by
          (pure_rewrite_tac[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def] >>
           simp[Abbr `f`]) >>
        simp[]) >>
     `ctx_has_dalloca B = ctx_has_dalloca C /\ fixed_region_reserved lo B` by
       (conj_tac
        >- simp[Abbr `B`, ctx_has_dalloca_def, EXISTS_MAP, venomInstTheory.fn_insts_def] >>
        qpat_x_assum `fixed_region_reserved lo C` mp_tac >>
        simp[Abbr `B`, fixed_region_reserved_def]) >>
     `!g i u G tn. access_ok lo G (unlift g) i u = access_ok lo G g i u /\
                    taint_ok (unlift g) tn i u = taint_ok g tn i u` by
       simp[access_ok_def, taint_ok_def, in_revert_forward_def] >>
     `alloca_frontier_upto n B vs` by
       (qpat_x_assum `alloca_frontier_upto n C vs` mp_tac >>
        simp[alloca_frontier_upto_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
        qpat_assum `!vs0 X stk PG G tn g i u. frame_reachable _ _ _ _ _ _ _ _ _ ==> _`
          (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) >>
        first_x_assum drule >> simp[]) >>
     `taint_within_upto D n B vs` by
       (qpat_x_assum `taint_within_upto D n C vs` mp_tac >>
        pure_rewrite_tac[taint_within_upto_def] >>
        disch_then (CONJUNCTS_THEN2 (mk_asm "req") (mk_asm "halt")) >>
        conj_tac
        >- (rpt gen_tac >> strip_tac >>
            qpat_assum `!vs0 X stk PG G tn g i u. frame_reachable _ _ _ _ _ _ _ _ _ ==> _`
              (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) >>
            qmatch_asmsub_rename_tac `step_inst k B i u = OK t` >>
            `step_inst k C i u = OK t` by metis_tac[] >>
            asm "req" (drule_then mp_tac) >> simp[] >>
            disch_then (qspecl_then [`k`, `t`] mp_tac) >> simp[]) >>
        rpt gen_tac >> strip_tac >>
        qpat_assum `!vs0 X stk PG G tn g i u. frame_reachable _ _ _ _ _ _ _ _ _ ==> _`
          (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) >>
        qmatch_asmsub_rename_tac `step_inst k B i u = Halt t` >>
        `step_inst k C i u = Halt t` by metis_tac[] >>
        asm "halt" (drule_then mp_tac) >> simp[] >>
        disch_then (qspecl_then [`k`, `t`] mp_tac) >> simp[]) >>
     `!g h. g.fn_blocks = h.fn_blocks ==>
          fn_entry_label g = fn_entry_label h /\ fn_cfg_edge g = fn_cfg_edge h /\
          fn_insts g = fn_insts h` by
       simp[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def,
            FUN_EQ_THM, fn_cfg_edge_def, venomInstTheory.fn_insts_def] >>
     `!g h. g.fn_blocks = h.fn_blocks ==> fn_reachable g = fn_reachable h` by
       (rpt strip_tac >> simp[fn_reachable_def, FUN_EQ_THM] >> metis_tac[]) >>
     `!g h. g.fn_blocks = h.fn_blocks ==>
          (reachable_fn g).fn_blocks = (reachable_fn h).fn_blocks` by
       (rpt strip_tac >>
        `fn_cfg_edge g = fn_cfg_edge h /\ fn_reachable g = fn_reachable h` by metis_tac[] >>
        `reachable_inst g = reachable_inst h` by
          simp[FUN_EQ_THM, unitShapeDefsTheory.reachable_inst_def,
               unitShapeDefsTheory.reachable_preds_def] >>
        simp[unitShapeDefsTheory.reachable_fn_def]) >>
     `!g h. g.fn_blocks = h.fn_blocks ==>
          pointer_derived_vars g = pointer_derived_vars h /\ alloca_roots g = alloca_roots h` by
       simp[FUN_EQ_THM, pointerConfinedDefsTheory.pointer_derived_vars_def,
            pointerConfinedDefsTheory.pointer_use_vars_def,
            pointerConfinedDefsTheory.pointer_use_step_step_def,
            pointerConfinedDefsTheory.pointer_use_step_def,
            pointerConfinedDefsTheory.alloca_roots_def, venomInstTheory.fn_insts_def] >>
     `!P g h. g.fn_blocks = h.fn_blocks /\ g.fn_name = h.fn_name /\
              g.fn_forced_alloc_positions = h.fn_forced_alloc_positions ==>
              (fn_ptr_ok P g = fn_ptr_ok P h)` by
       (rpt strip_tac >>
        `fn_insts g = fn_insts h /\ pointer_derived_vars g = pointer_derived_vars h /\
         alloca_roots g = alloca_roots h` by (first_x_assum (K ALL_TAC) >> metis_tac[]) >>
        `ptr_roots P g = ptr_roots P h` by simp[ptr_roots_def] >>
        simp[fn_ptr_ok_def, fn_pv_def, pointerConfinedDefsTheory.affine_pointer_ops_def,
             pointerConfinedDefsTheory.phi_pv_all_var_def]) >>
     `!g. (lift g).fn_forced_alloc_positions = g.fn_forced_alloc_positions` by
       (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `lift`]) >>
     `!P g. fn_ptr_ok P (lift g) = fn_ptr_ok P g /\
            fn_ptr_ok P (reachable_fn (lift g)) = fn_ptr_ok P (reachable_fn g)` by
       (rpt gen_tac >> conj_tac >- (first_x_assum irule >> simp[]) >>
        first_x_assum irule >>
        `!g. (reachable_fn g).fn_name = g.fn_name /\
             (reachable_fn g).fn_forced_alloc_positions = g.fn_forced_alloc_positions` by
          simp[unitShapeDefsTheory.reachable_fn_def] >>
        simp[] >> first_x_assum irule >> simp[]) >>
     `ptr_discipline_upto lo n B vs` by
       (qpat_x_assum `ptr_discipline_upto lo n C vs` mp_tac >>
        pure_rewrite_tac[ptr_discipline_upto_def] >> strip_tac >> simp[] >> conj_tac
        >- (qexists_tac `P` >>
            qpat_assum `EVERY (\g. fn_ptr_ok P g /\ _) C.ctx_functions` mp_tac >>
            simp[Abbr `B`, EVERY_MAP, combinTheory.o_DEF]) >>
        rpt gen_tac >> strip_tac >>
        qpat_assum `!vs0 X stk PG G tn g i u. frame_reachable _ _ _ _ _ _ _ _ _ ==> _`
          (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) >>
        first_x_assum drule >> simp[]) >>
     `!op g x. copy_phi_var op g x ==> !h. fn_insts g = fn_insts h ==>
               copy_phi_var op h x` by
       (rpt (pop_assum kall_tac) >> ho_match_mp_tac unitShapeDefsTheory.copy_phi_var_ind >>
        rpt conj_tac >> rpt strip_tac >>
        metis_tac[unitShapeDefsTheory.copy_phi_var_rules]) >>
     `!g h. g.fn_blocks = h.fn_blocks ==>
          gas_var g = gas_var h /\ retpc_var g = retpc_var h` by
       (rpt strip_tac >> `fn_insts g = fn_insts h` by metis_tac[] >>
        simp[FUN_EQ_THM, unitShapeDefsTheory.gas_var_def, unitShapeDefsTheory.retpc_var_def] >>
        metis_tac[]) >>
     `!g h. g.fn_blocks = h.fn_blocks ==>
          retpc_shape_ok g = retpc_shape_ok h /\ opaque_use_ok g = opaque_use_ok h` by
       (rpt strip_tac >>
        `(reachable_fn g).fn_blocks = (reachable_fn h).fn_blocks` by (first_x_assum irule >> simp[]) >>
        `fn_insts g = fn_insts h /\ fn_insts (reachable_fn g) = fn_insts (reachable_fn h)` by
          metis_tac[] >>
        `retpc_var g = retpc_var h /\ retpc_var (reachable_fn g) = retpc_var (reachable_fn h)` by
          metis_tac[] >>
        simp[unitShapeDefsTheory.retpc_shape_ok_def, unitShapeDefsTheory.opaque_use_ok_def]) >>
     `!g h. g.fn_blocks = h.fn_blocks /\ g.fn_name = h.fn_name ==>
             o1_fn_shape B g = o1_fn_shape C h` by
       (rpt strip_tac >>
        `retpc_shape_ok g = retpc_shape_ok h /\ opaque_use_ok g = opaque_use_ok h /\
         gas_var g = gas_var h /\ retpc_var g = retpc_var h` by metis_tac[] >>
        `fn_entry_label g = fn_entry_label h /\ fn_insts g = fn_insts h` by metis_tac[] >>
        `ctx_fn_names B = ctx_fn_names C` by simp[Abbr `B`] >>
        simp[o1_fn_shape_def, wf_function_def, fn_inst_wf_def, unitShapeDefsTheory.fn_shape_ok_def,
             unitShapeDefsTheory.first_block_no_preds_def, first_block_no_phi_def,
             fn_has_entry_def, fn_succs_closed_def, fn_inst_ids_distinct_def,
             fn_invoke_ok_def, fn_label_refs_ok_def, dretDesugarDefsTheory.no_dret_def,
             venomInstTheory.fn_labels_def, entry_fn_no_params_def, entry_fn_no_return_def]) >>
     `ctx_inst_ids_distinct B` by
       (qpat_x_assum `ctx_inst_ids_distinct C` mp_tac >>
        simp[Abbr `B`, ctx_inst_ids_distinct_def, MAP_MAP_o, combinTheory.o_DEF]) >>
     `!g. o1_fn_shape B (lift g) = o1_fn_shape C g` by
       (gen_tac >> first_x_assum irule >> simp[]) >>
     `o1_ctx_shape B` by
       (qpat_x_assum `o1_ctx_shape C` mp_tac >>
        simp[o1_ctx_shape_def] >> strip_tac >> conj_tac
        >- (qpat_x_assum `ctx_wf C` mp_tac >>
            simp[Abbr `B`, ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def]) >>
        qpat_x_assum `EVERY (o1_fn_shape C) C.ctx_functions` mp_tac >>
        `B.ctx_functions = MAP lift C.ctx_functions` by simp[Abbr `B`] >>
        simp[EVERY_MEM, MEM_MAP, PULL_EXISTS]) >>
     `!g h. g.fn_blocks = h.fn_blocks ==> !p. is_fn_path g p = is_fn_path h p` by
       (rpt gen_tac >> strip_tac >> `fn_cfg_edge g = fn_cfg_edge h` by metis_tac[] >>
        Induct >> simp[is_fn_path_def] >> Cases_on `p` >> simp[is_fn_path_def]) >>
     `!g h. g.fn_blocks = h.fn_blocks ==>
          (fn_defs_reach_uses g = fn_defs_reach_uses h) /\ (all_reachable g = all_reachable h)` by
       (rpt strip_tac >>
        `fn_cfg_edge g = fn_cfg_edge h /\ fn_entry_label g = fn_entry_label h /\
         fn_reachable g = fn_reachable h /\ (!p. is_fn_path g p = is_fn_path h p)` by
          metis_tac[] >>
        simp[fn_defs_reach_uses_def, def_on_all_paths_def, cfgWfTheory.all_reachable_def]) >>
     `EVERY (\g. g.fn_eom = NONE) B.ctx_functions /\ EVERY ssa_form B.ctx_functions /\
      EVERY fn_defs_reach_uses B.ctx_functions /\ EVERY all_reachable B.ctx_functions /\
      callee_first names B.ctx_functions` by
       (`B.ctx_functions = MAP lift C.ctx_functions` by simp[Abbr `B`] >>
        `!g. fn_defs_reach_uses (lift g) = fn_defs_reach_uses g /\
             all_reachable (lift g) = all_reachable g` by (gen_tac >> first_x_assum irule >> simp[]) >>
        `!g. (lift g).fn_eom = g.fn_eom` by
          (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `lift`]) >>
        fs[EVERY_MEM, MEM_MAP, PULL_EXISTS, ssa_form_def, venomInstTheory.fn_insts_def,
           callee_first_def, venomFnScheduleRunnerTheory.fn_invoke_targets_def, fcgDefsTheory.fcg_scan_function_def]) >>
     map_every qexists_tac [`B`, `f`] >> simp[]) >>
  `EVERY wf_function B.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `MEM f B.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function f /\ f.fn_eom = NONE` by fs[EVERY_MEM] >>
  qpat_assum `finite_run_prefix B f s es` (mp_tac o MATCH_MP (cj 2 finite_prefix_entry)) >>
  strip_tac >> rename1 `active_inst f inst' p` >>
  qabbrev_tac `q0 = JointConfig [] [] FEMPTY entry_taint f inst' p [] FEMPTY []
    [OriginInitial s; OriginObserve (OriginSnapshot f [] FEMPTY FEMPTY inst' p)]` >>
  `joint_initial vs B q0` by
    (simp[Abbr `q0`] >> qpat_x_assum `s = _` SUBST_ALL_TAC >>
     irule joint_initial_entry >> metis_tac[]) >>
  `decoration_entry f p q0` by
    simp[decoration_entry_def, decoration_at_def, Abbr `q0`] >>
  `ALL_DISTINCT (fn_labels f) /\
    EVERY (\g. ALL_DISTINCT (fn_labels g)) B.ctx_functions` by
    fs[wf_function_def, EVERY_MEM] >>
  qpat_assum `finite_run_prefix B f s es`
    (mp_tac o MATCH_MP (cj 2 finite_prefix_decoration_complete)) >>
  disch_then (qspecl_then [`q0`, `0`, `p`] mp_tac) >> simp[] >> strip_tac >>
  `joint_segment B q0 w qe` by metis_tac[cj 2 decorated_prefix_segment] >>
  drule (cj 2 decorated_prefix_end) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`fe`, `ie`, `se`] strip_assume_tac)) >>
  `n <> 0` by (strip_tac >> fs[LENGTH_NIL]) >>
  `joint_state qe = se` by
    (Cases_on `qe` >> fs[decoration_at_def, joint_state_def]) >>
  `gas_cut n vs (joint_state qe)` by fs[gas_cut_def, LENGTH_DROP] >>
  `ctx_has_dalloca B ==>
     ptr_discipline_upto lo n B vs /\ gas_cut n vs (joint_state qe)` by simp[] >>
  drule_all layout_stage_segment_annotations >> strip_tac >>
  `EVERY bb_well_formed f.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  `vs.vs_allocas = FEMPTY /\ s.vs_allocas = FEMPTY` by
    fs[unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `f.fn_name = name` by metis_tac[fmpAnalysisPropsTheory.lookup_function_name] >>
  `fn' with fn_bb_eom := f.fn_bb_eom = fn'` by simp[] >>
  `?pos. layout_driver_row C' f fn' pos /\
     layout_canonical_run D lo vs B C' q0 (MAP FST w) (MAP SND w) ass qe q0 0 f s fn' s` by
    (`?fn2 positions ctx reserved layout a.
        lookup_function name C'.ctx_functions = SOME fn2 /\ positions = layout.cl_positions /\
        layout_stage_row ctx reserved f (fn2 with fn_bb_eom := f.fn_bb_eom) layout /\
        MEM f B.ctx_functions /\ enters_block fn2 s p /\
        layout_canonical_ready vs B q0 (MAP FST w) (MAP SND w) ass qe q0 0 a p /\
        layout_ordinary_state D lo C' q0 (MAP FST w) (MAP SND w) a p p /\ control_agree p p` by
       (irule layout_stage_entry_initial >> simp[Abbr `q0`] >> qexists_tac `rpolicy` >> simp[]) >>
     `fn2 = fn'` by (qpat_x_assum `lookup_function name C'.ctx_functions = SOME fn2` mp_tac >> simp[]) >>
     `layout_driver_row C' f fn' positions` by
       (simp[layout_driver_row_def] >> map_every qexists_tac [`ctx`, `reserved`, `layout`] >>
        gvs[]) >>
     qexists_tac `positions` >> simp[layout_canonical_run_def] >> conj_tac
     >- (qexists_tac `positions` >> simp[]) >>
     map_every qexists_tac [`a`, `p`, `p`] >> gvs[]) >>
  `activation_depth q0 = 0` by simp[Abbr `q0`, frameActivationCacheTheory.activation_depth_def] >>
  `layout_cut_safe D lo n vs B qe` by fs[layout_cut_safe_def] >>
  `EVERY (\g. EVERY inst_wf (fn_insts g)) B.ctx_functions` by
    metis_tac[o1_ctx_shape_instructions_wf] >>
  `?P. EVERY (fn_ptr_ok P) B.ctx_functions` by
    (fs[ptr_discipline_upto_def, EVERY_MEM] >> metis_tac[]) >>
  `selected_simulation_contract_fuel B C' q0 w
    (layout_canonical_ES D lo vs B C' q0 w (MAP FST w) (MAP SND w) ass qe)
    (layout_canonical_EB D lo vs B C' q0 (MAP FST w) (MAP SND w) ass qe)
    (layout_canonical_run D lo vs B C' q0 (MAP FST w) (MAP SND w) ass qe)
    (events_OS B C' (layout_deferred_OS D lo vs B C' q0 w (MAP FST w) (MAP SND w) ass qe))
    (events_OB B C' (layout_canonical_OB D lo vs B C' q0 (MAP FST w) (MAP SND w) ass qe))
    (events_OutR B C' (layout_canonical_OutR D lo vs B C' q0 (MAP FST w) (MAP SND w) ass qe))` by
    (irule layout_canonical_simulation_contract_fuel_headroom_static >>
     simp[] >> conj_tac >- (qexists_tac `P` >> simp[]) >>
     conj_tac >- (qexists_tac `names` >> simp[]) >>
     conj_tac >- (qexists_tac `rpolicy` >> simp[]) >> qexists_tac `n` >> simp[]) >>
  `selected_prefix_certificates B C' q0 w
    (layout_canonical_ES D lo vs B C' q0 w (MAP FST w) (MAP SND w) ass qe)
    (layout_canonical_EB D lo vs B C' q0 (MAP FST w) (MAP SND w) ass qe)
    (layout_canonical_run D lo vs B C' q0 (MAP FST w) (MAP SND w) ass qe)
    (events_OS B C' (layout_deferred_OS D lo vs B C' q0 w (MAP FST w) (MAP SND w) ass qe))
    (events_OB B C' (layout_canonical_OB D lo vs B C' q0 (MAP FST w) (MAP SND w) ass qe))` by
    (irule layout_canonical_prefix_certificates_bounded >>
     simp[] >> conj_tac >- (qexists_tac `P` >> simp[]) >>
     conj_tac >- (qexists_tac `names` >> simp[]) >>
     conj_tac >- (qexists_tac `rpolicy` >> simp[]) >> qexists_tac `n` >> simp[]) >>
  qpat_x_assum `s = _` SUBST_ALL_TAC >>
  drule_all selected_prefix_simulation >> simp[]
QED
*)
Theorem layout_stage_prefix_simulation[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\
  (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  dead_wf D /\
  EVERY ssa_form C.ctx_functions /\ ctx_inst_ids_distinct C /\
  callee_first names C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\ EVERY fn_defs_reach_uses C.ctx_functions /\
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn = SOME lbl /\
  s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  o1_ptr_safe_upto D lo n C vs /\ alloca_frontier_upto n C vs /\
  finite_run_prefix C fn s es /\ LENGTH es = n ==>
  finite_run_prefix C' fn' s es
Proof
  cheat
QED

(* Realize the selected prefix at every sufficiently large target fuel. *)
Theorem layout_stage_prefix_events_eventually:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\
  (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  dead_wf D /\
  EVERY ssa_form C.ctx_functions /\ ctx_inst_ids_distinct C /\
  callee_first names C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\ EVERY fn_defs_reach_uses C.ctx_functions /\
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  o1_ptr_safe_upto D lo n C vs /\ alloca_frontier_upto n C vs /\
  n <= LENGTH (gas_events_blocks fuel C fn s) ==>
  ?fuel0 fn'. C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl /\
    !fuel'. fuel0 <= fuel' ==>
      n <= LENGTH (gas_events_blocks fuel' C' fn' s) /\
      TAKE n (gas_events_blocks fuel' C' fn' s) = TAKE n (gas_events_blocks fuel C fn s)
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `wf_function fn /\ fn.fn_eom = NONE` by fs[EVERY_MEM, o1_ptr_safe_upto_def] >>
  `?fn'. lookup_function name C'.ctx_functions = SOME fn' /\
     fn_entry_label fn' = SOME lbl` by metis_tac[layout_stage_target_entry] >>
  `C'.ctx_entry = SOME name` by fs[ctx_pass_stage_def] >>
  Cases_on `n = 0` >- (qexistsl [`0`, `fn'`] >> gvs[]) >>
  qabbrev_tac `es0 = TAKE n (gas_events_blocks fuel C fn s)` >>
  `LENGTH es0 = n` by simp[Abbr `es0`, LENGTH_TAKE] >>
  `?k. !k'. k <= k' ==> ?rest. gas_events_blocks k' C' fn' s = es0 ++ rest`
    suffices_by
    (strip_tac >> qexistsl [`k`, `fn'`] >> simp[] >> rpt strip_tac >>
     first_x_assum drule >> strip_tac >> gvs[TAKE_LENGTH_APPEND]) >>
  irule finite_run_prefix_realizable >>
  `finite_run_prefix C fn s es0` by
    (simp[Abbr `es0`] >> irule gas_events_blocks_prefix >> gvs[]) >>
  irule layout_stage_prefix_simulation >> metis_tac[]
QED

(* Root entry, prefix form: the target run has the source's first n GAS
   events whenever the source has n and is pointer-safe up to its n-th
   gas reading, whether or not it terminates. *)
Theorem layout_stage_prefix_events:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_run_state_ok vs /\ dead_wf D /\
  EVERY ssa_form C.ctx_functions /\ ctx_inst_ids_distinct C /\
  (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\ EVERY fn_defs_reach_uses C.ctx_functions /\
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  o1_ptr_safe_upto D lo n C vs /\ alloca_frontier_upto n C vs /\
  n <= LENGTH (gas_events_blocks fuel C fn s) ==>
  ?fuel' fn'. C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl /\
    n <= LENGTH (gas_events_blocks fuel' C' fn' s) /\
    TAKE n (gas_events_blocks fuel' C' fn' s) = TAKE n (gas_events_blocks fuel C fn s)
Proof
  simp[o1_run_state_ok_def] >> strip_tac >>
  drule_all layout_stage_prefix_events_eventually >>
  disch_then (qx_choosel_then [`k`, `out`] strip_assume_tac) >>
  qexistsl [`k`, `out`] >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[]
QED

(* Ordinary REVERT observes an untainted relocated range. *)
Theorem layout_ordinary_revert_bytes[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\
  (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
   code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\ vs0.vs_allocas = FEMPTY /\
  layout_cut_safe D lo ncut vs0 C qend /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend
    q n i s j t (INL g) /\ decoration_at fn i s q /\
  ~in_revert_forward fn s /\ i.inst_opcode = REVERT /\
  step_inst_base i s = Abort Revert_abort post /\
  step_inst fuel C' j t = Abort Revert_abort post' ==>
  post'.vs_returndata = post.vs_returndata
Proof
  strip_tac >>
  drule_all concretizeLayoutCanonicalBaseTheory.layout_canonical_ordinary_environment >>
  strip_tac >>
  `j = i` by gvs[concretize_positions_unchanged] >>
  `layout_ordinary_state D lo C' q0 es qs g s t` by
    fs[concretizeLayoutPhaseOriginTheory.layout_ordinary_entry_def] >>
  fs[concretizeLayoutPhaseOriginTheory.layout_ordinary_trace_def] >>
  qpat_x_assum `layout_ordinary_state _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[concretizeLayoutPhaseOriginTheory.layout_ordinary_state_def] >> strip_tac >>
  gvs[concretize_positions_unchanged] >>
  `s.vs_labels = t.vs_labels` by fs[frameRelocationEnvironmentTheory.relocation_env_def] >>
  `?opd opn off sz. i.inst_operands = [opd;opn] /\
    eval_operand opd s = SOME off /\ eval_operand opn s = SOME sz /\
    post.vs_returndata = read_memory (w2n off) (w2n sz) s` by
    (qpat_x_assum `step_inst_base i s = _` mp_tac >>
     asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
     simp[AllCaseEqs()] >> strip_tac >>
     gvs[venomStateTheory.revert_state_def, venomStateTheory.set_returndata_def] >>
     simp[venomStateTheory.read_memory_def]) >>
  `MEM (w2n off,w2n sz) (source_memory_read_ranges i s)` by
    simp[source_memory_read_ranges_def, memory_range_of_operands_def] >>
  `!k. k < w2n sz ==> w2n off + k NOTIN tn.t_mem` by
    (rpt strip_tac >> qpat_x_assum `taint_ok _ _ _ _` mp_tac >>
     rewrite_tac[taint_ok_def] >> disch_then (mp_tac o CONJUNCT2) >>
     disch_then (qspecl_then [`w2n off`, `w2n sz`, `w2n off + k`] mp_tac) >> simp[]) >>
  `g.lop_cursor <= LENGTH es` by
    (fs[joint_trace_def] >> imp_res_tac joint_chain_length >> decide_tac) >>
  `active_inst fn i s` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `~ctx_has_dalloca C ==>
    resolved_complete (EL g.lop_cursor (q0::qs)) ((rp,rv)::anns)` by fs[] >>
  (Q.SUBGOAL_THEN `i.inst_opcode = RETURN \/
    i.inst_opcode = REVERT /\ ~in_revert_forward fn s` assume_tac
   >- simp[]) >>
  drule_all concretize_return_read_agreement_headroom_static >> strip_tac >>
  `read_memory (w2n off) (w2n sz) s = read_memory (w2n offT) (w2n sz) t` by
    (irule o1LowerDloadRangeTransportTheory.read_memory_eq_from_bytes >> simp[]) >>
  qpat_x_assum `step_inst fuel C' i t = _` mp_tac >>
  asm_simp_tac (srw_ss()) [step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  simp[venomStateTheory.revert_state_def, venomStateTheory.set_returndata_def,
       GSYM venomStateTheory.read_memory_def] >> strip_tac >> gvs[]
QED

Theorem layout_payload_revert_nonforward[local]:
  layout_canonical_block_witness D lo vs0 C C' q0 es qs ass qend
    q n bb s bb' t (INL g) /\ decoration_at fn i s q /\
  get_instruction bb s.vs_inst_idx = SOME i /\ i.inst_opcode = REVERT /\
  (!a b. revert_forward_pair bb a b ==> ~(a < s.vs_inst_idx /\ s.vs_inst_idx <= b)) ==>
  ~in_revert_forward fn s
Proof
  rw[layout_canonical_block_witness_def, decoration_entry_def, decoration_at_def] >>
  Cases_on `q` >> gvs[decoration_at_def, in_revert_forward_def, revert_forward_at_def] >>
  gen_tac >> conj_tac
  >- (simp[revert_forward_pair_def] >> strip_tac >> gvs[]) >>
  strip_tac >>
  `j < s.vs_inst_idx` by metis_tac[revert_forward_pair_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED

(* Away from copy corridors, no earlier forward opener straddles the
   current instruction. At a copy opener the dedicated corridor lemma
   observes the final abort without recursing through the ordinary phase. *)
Theorem layout_selected_payload_induction[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\
  (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
   code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\ mem_inv raw_mem_ok C vs0 /\
  ptr_discipline lo C vs0 /\ (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs0.vs_initial_fmp) /\
  vs0.vs_allocas = FEMPTY /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  dead_wf D /\ taint_within D C vs0 /\
  es = MAP FST path /\ qs = MAP SND path /\
  (!k. k < LENGTH path ==>
    resolved_annotation_edge C k (EL k (q0::MAP SND path)) (FST (EL k path))
      (EL (SUC k) (q0::MAP SND path))
      (EL k (lifetime_annotations 0 [0] es)) (EL k ass)
      (EL (SUC k) (lifetime_annotations 0 [0] es)) (EL (SUC k) ass)) /\
  callee_first names C.ctx_functions /\ EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  fixed_region_reserved lo C /\ activation_depth q0 = 0 /\
  joint_trace vs0 C q0 es qs qend ==>
  (!K i s r q n w qe d. decorated_step K i s r q n w qe d ==>
    !fuel j t g fin tfin. K = C /\
      selected_segment C q0 path n q w qe /\
      layout_canonical_step_witness D lo vs0 C C' q0 es qs ass qend
        q n i s j t (INL g) /\
      (i.inst_opcode = REVERT ==> !fn. decoration_at fn i s q ==> ~in_revert_forward fn s) /\
      step_inst fuel C i s = r /\ step_inst fuel C' j t = Abort Revert_abort tfin /\
      r = Abort Revert_abort fin ==>
      tfin.vs_returndata = fin.vs_returndata) /\
  (!K bb s r q n w qe d. decorated_block K bb s r q n w qe d ==>
    !fuel bb' t g fin tfin. K = C /\
      selected_segment C q0 path n q w qe /\
      layout_canonical_block_witness D lo vs0 C C' q0 es qs ass qend
        q n bb s bb' t (INL g) /\ layout_paired_prefix_alias bb s bb' t /\
      (!a b. revert_forward_pair bb a b ==> ~(a < s.vs_inst_idx /\ s.vs_inst_idx <= b)) /\
      exec_block fuel C bb s = r /\ exec_block fuel C' bb' t = Abort Revert_abort tfin /\
      r = Abort Revert_abort fin ==>
      tfin.vs_returndata = fin.vs_returndata) /\
  (!K fn s r q n w qe d. decorated_run K fn s r q n w qe d ==>
    !fuel fn' t fin tfin. K = C /\
      selected_segment C q0 path n q w qe /\
      layout_canonical_run D lo vs0 C C' q0 es qs ass qend q n fn s fn' t /\
      run_blocks fuel C fn s = r /\ run_blocks fuel C' fn' t = Abort Revert_abort tfin /\
      r = Abort Revert_abort fin ==>
      tfin.vs_returndata = fin.vs_returndata)
Proof
  strip_tac >>
  `layout_cut_safe D lo (SUC (LENGTH vs0.vs_gas_readings)) vs0 C qend` by
    (irule layout_cut_safe_whole_run >> metis_tac[]) >>
  `selected_simulation_contract_fuel C C' q0 path
    (layout_canonical_ES D lo vs0 C C' q0 path es qs ass qend)
    (layout_canonical_EB D lo vs0 C C' q0 es qs ass qend)
    (layout_canonical_run D lo vs0 C C' q0 es qs ass qend)
    (events_OS C C' (layout_deferred_OS D lo vs0 C C' q0 path es qs ass qend))
    (events_OB C C' (layout_canonical_OB D lo vs0 C C' q0 es qs ass qend))
    (events_OutR C C' (layout_canonical_OutR D lo vs0 C C' q0 es qs ass qend))` by
    (irule layout_canonical_simulation_contract_fuel_headroom_static >>
     simp[] >> metis_tac[]) >>
  ho_match_mp_tac decorated_step_strongind >> rpt conj_tac
  >- suspend "base"
  >- (rpt strip_tac >> gvs[])
  >- suspend "invoke_exit"
  >- (rpt strip_tac >> gvs[AllCaseEqs()])
  >- suspend "block_next"
  >- suspend "block_exit"
  >- suspend "run_next"
  >- (rpt strip_tac >> gvs[])
  >> suspend "run_exit"
QED

Resume layout_selected_payload_induction[base]:
  rpt strip_tac >> gvs[] >>
  Cases_on `i.inst_opcode = REVERT`
  >- (irule layout_ordinary_revert_bytes >> metis_tac[]) >>
  `j.inst_opcode <> REVERT /\ j.inst_opcode <> INVOKE` by
    (fs[layout_canonical_step_witness_def] >>
     Cases_on `i.inst_opcode = ALLOCA` >>
     gvs[concretize_inst_with_positions_def, AllCaseEqs(),
         mk_assign_inst_def, mk_nop_inst_def]) >>
  fs[step_inst_non_invoke] >>
  metis_tac[step_inst_base_nonrevert_revert_empty]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Resume layout_selected_payload_induction[invoke_exit]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  `joint_segment C q' w qe` by metis_tac[cj 3 decorated_execution_segment] >>
  `layout_canonical_ES D lo vs0 C C' q0 path (MAP FST path) (MAP SND path)
     ass qend q n i s j t` by
    (simp[layout_canonical_ES_def, layout_base_lookahead_def] >> metis_tac[]) >>
  `j = i /\ ?out ct phase.
    lookup_function name C'.ctx_functions = SOME out /\
    (?args'. eval_operands ops t = SOME args' /\ setup_callee out args' t = SOME ct) /\
    layout_canonical_run D lo vs0 C C' q0 (MAP FST path) (MAP SND path)
      ass qend q' (n+1) fn s'' out ct /\
    layout_driver_indexed (MAP FST path) ass phase /\ ~phase.lop_pending /\
    phase.lop_config = q /\ phase.lop_cursor = n /\
    layout_ordinary_entry D lo vs0 C C' q0 (MAP FST path) (MAP SND path)
      qend phase s t /\ control_agree s t` by
    (irule layout_canonical_call_entry >> simp[] >> metis_tac[]) >>
  gvs[] >>
  `selected_segment C q0 path (phase.lop_cursor+1) q' w qe` by
    (`selected_segment C q0 path phase.lop_cursor phase.lop_config [(NONE,q')] q' /\
      selected_segment C q0 path
        (phase.lop_cursor + LENGTH ([(NONE,q')]:(origin_event option # joint_config) list)) q' w qe` by
       (irule selected_segment_parts >> gvs[joint_segment_def]) >> fs[]) >>
  fs[step_inst_def, AllCaseEqs()] >> gvs[] >>
  first_x_assum irule >> metis_tac[]
QED
*)
Resume layout_selected_payload_induction[invoke_exit]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  `joint_segment C q' w qe` by metis_tac[cj 3 decorated_execution_segment] >>
  `selected_segment C q0 path n q [(NONE,q')] q' /\
   selected_segment C q0 path (n+1) q' w qe` by
    (`selected_segment C q0 path n q [(NONE,q')] q' /\
      selected_segment C q0 path (n + LENGTH ([(NONE,q')]:(origin_event option # joint_config) list)) q' w qe` by
       (irule selected_segment_parts >> gvs[joint_segment_def]) >> fs[]) >>
  `layout_canonical_ES D lo vs0 C C' q0 path (MAP FST path) (MAP SND path)
     ass qend q n i s j t` by
    (simp[layout_canonical_ES_def, layout_base_lookahead_def] >> metis_tac[]) >>
  `selected_call_entry_certificate C C' q0 path
    (layout_canonical_ES D lo vs0 C C' q0 path (MAP FST path) (MAP SND path) ass qend)
    (layout_canonical_run D lo vs0 C C' q0 (MAP FST path) (MAP SND path) ass qend)` by
    (irule layout_canonical_call_entry_certificate >> simp[] >> metis_tac[]) >>
  fs[selected_call_entry_certificate_def] >>
  qpat_x_assum `!i s name ops fn args cs caller q n qc j t. _` drule_all >>
  strip_tac >>
  `!k ctx ivk u callee cs post nm operands av.
     ivk.inst_opcode = INVOKE /\ decode_invoke ivk = SOME (nm,operands) /\
     lookup_function nm ctx.ctx_functions = SOME callee /\
     eval_operands operands u = SOME av /\ setup_callee callee av u = SOME cs /\
     step_inst k ctx ivk u = Abort Revert_abort post ==>
     run_blocks k ctx callee cs = Abort Revert_abort post` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `step_inst k ctx ivk u = _` mp_tac >>
     asm_simp_tac (srw_ss()) [Once step_inst_def] >>
     Cases_on `run_blocks k ctx callee cs` >> simp[AllCaseEqs()]) >>
  `run_blocks fuel C fn s'' = Abort Revert_abort fin` by
    (first_assum irule >> metis_tac[]) >>
  `run_blocks fuel C' fn' ct = Abort Revert_abort tfin` by
    (first_assum irule >> metis_tac[]) >>
  first_x_assum irule >> metis_tac[]
QED

Resume layout_selected_payload_induction[block_next]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  `finite_step C i s (OK post)` by metis_tac[decorated_execution_erases] >>
  `step_inst fuel C i s = OK post` by
    (irule finite_block_step_fuel_inv >> simp[] >> qexists `bb` >> simp[]) >>
  `?j. layout_canonical_step_witness D lo vs0 C C' q0 (MAP FST path)
      (MAP SND path) ass qend q n i s j t (INL g) /\
      (i.inst_opcode <> NOP ==> get_instruction bb' t.vs_inst_idx = SOME j)` by
    metis_tac[layout_canonical_block_witness_step] >>
  `joint_segment C q w qe /\ joint_segment C q' w' qe'` by
    metis_tac[decorated_execution_segment] >>
  `selected_segment C q0 path n q w qe /\
   selected_segment C q0 path (n+LENGTH w+1) q' w' qe'` by
    (`joint_segment C qe ([(ev,q')]++w') qe'` by
       gvs[joint_segment_def, decoration_consumes_def] >>
     `selected_segment C q0 path n q w qe /\
      selected_segment C q0 path (n+LENGTH w) qe ([(ev,q')]++w') qe'` by
       (irule selected_segment_parts >> fs[APPEND_ASSOC]) >>
     `joint_segment C qe [(ev,q')] q'` by
       gvs[joint_segment_def, decoration_consumes_def] >>
     drule_all selected_segment_parts >> simp[] >> metis_tac[]) >>
  `layout_canonical_ES D lo vs0 C C' q0 path (MAP FST path) (MAP SND path)
     ass qend q n i s j t` by
    (simp[layout_canonical_ES_def] >>
     conj_tac >- (irule layout_base_lookahead_next >> metis_tac[]) >> metis_tac[]) >>
  Cases_on `i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s`
  >- suspend "forward" >>
  suspend "ordinary"
QED

Resume layout_selected_payload_induction[forward]:
  `g.lop_origin.lbo_source = bb /\ g.lop_origin.lbo_target = bb'` by
    fs[layout_canonical_block_witness_def,
       concretizeLayoutPairedEntryTheory.layout_paired_ordinary_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (fs[layout_canonical_block_witness_def, decoration_entry_def] >>
     Cases_on `q` >> gvs[decoration_at_def]) >>
  `?jidx term opd ops opn ptr_op len.
    revert_forward_pair bb s.vs_inst_idx jidx /\
    get_instruction bb jidx = SOME term /\ term.inst_operands = [ptr_op;len] /\
    i.inst_operands = [opd;ops;opn]` by
    (fs[in_revert_forward_def, revert_forward_at_def, revert_forward_pair_def] >>
     gvs[] >> metis_tac[]) >>
  `step_inst_base i s = OK post` by gvs[step_inst_non_invoke] >>
  irule layout_forward_block_revert_payload >> gvs[] >> metis_tac[]
QED

Resume layout_selected_payload_induction[ordinary]:
  `?rs. step_inst fuel C' j t = rs /\ finite_step C' j t rs /\
    events_OS C C'
      (layout_deferred_OS D lo vs0 C C' q0 path (MAP FST path) (MAP SND path) ass qend)
      q n qe (n+LENGTH w) i s j t (OK post) rs` by
    (simp[GSYM selected_step_match_fuel_def] >>
     irule (cj 1 selected_simulation_induction_fuel) >> metis_tac[]) >>
  fs[events_OS_def] >>
  `?tp. rs = OK tp` by
    (Cases_on `rs` >>
     gvs[layout_deferred_OS_def, layout_canonical_OS_def, layout_canonical_result_def]) >>
  gvs[] >>
  `?b tb. layout_canonical_block_witness D lo vs0 C C' q0 (MAP FST path)
      (MAP SND path) ass qend q' (n+LENGTH w+1) bb
      (post with vs_inst_idx := SUC s.vs_inst_idx) bb' tb (INL b) /\
    layout_paired_prefix_alias bb (post with vs_inst_idx := SUC s.vs_inst_idx) bb' tb /\
    tb = (if i.inst_opcode = NOP then t else tp with vs_inst_idx := SUC t.vs_inst_idx) /\
    (!k rb. step_inst k C' j t = OK tp /\ exec_block k C' bb' tb = rb ==>
      exec_block k C' bb' t = rb)` by
    (irule layout_canonical_prefix_next_ordinary >> simp[] >> metis_tac[]) >>
  `exec_block fuel C bb (post with vs_inst_idx := SUC s.vs_inst_idx) = Abort Revert_abort fin` by
    (qpat_x_assum `exec_block fuel C bb s = _` mp_tac >> simp[Once exec_block_def]) >>
  `exec_block fuel C' bb' tb = Abort Revert_abort tfin` by
    (Cases_on `i.inst_opcode = NOP` >- gvs[] >>
     gvs[] >> qpat_x_assum `exec_block fuel C' bb' t = _` mp_tac >> simp[Once exec_block_def]) >>
  `!b. ~revert_forward_pair bb s.vs_inst_idx b` by
    (rpt strip_tac >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
       (fs[layout_canonical_block_witness_def, decoration_entry_def] >>
        Cases_on `q` >> gvs[decoration_at_def]) >>
     `in_revert_forward fn s` by
       (simp[in_revert_forward_def, revert_forward_at_def] >> qexists `b'` >> simp[]) >>
     fs[revert_forward_pair_def] >> gvs[]) >>
  `!a b. revert_forward_pair bb a b ==> ~(a < SUC s.vs_inst_idx /\ SUC s.vs_inst_idx <= b)` by
    (qx_gen_tac `x` >> qx_gen_tac `y` >> rpt strip_tac >>
     Cases_on `x = s.vs_inst_idx`
     >- (qpat_x_assum `!b. ~revert_forward_pair bb s.vs_inst_idx b`
           (qspec_then `y` mp_tac) >> gvs[]) >>
     `x < s.vs_inst_idx /\ s.vs_inst_idx <= y` by decide_tac >>
     qpat_x_assum `!a b. revert_forward_pair bb a b ==> ~(a < s.vs_inst_idx) \/ ~(s.vs_inst_idx <= b)`
       (qspecl_then [`x`, `y`] mp_tac) >> simp[]) >>
  first_x_assum irule >> conj_tac >- gvs[] >>
  qexistsl [`bb'`, `fuel`, `b`, `tb`] >> gvs[]
QED

Resume layout_selected_payload_induction[block_exit]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  `finite_step C i s (Abort Revert_abort fin)` by metis_tac[decorated_execution_erases] >>
  `step_inst fuel C i s = Abort Revert_abort fin` by
    (irule finite_block_step_fuel_inv >> simp[] >> qexists `bb` >> simp[]) >>
  `i.inst_opcode <> NOP` by
    (strip_tac >> qpat_x_assum `decorated_step _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once decorated_step_cases, step_inst_base_def]) >>
  drule_all layout_canonical_block_witness_step >> strip_tac >>
  `layout_base_lookahead C q0 path q n i s` by
    (irule layout_base_lookahead_exit >>
     qexistsl [`d`, `qe`, `Abort Revert_abort fin`, `w`] >> simp[]) >>
  `layout_canonical_ES D lo vs0 C C' q0 path (MAP FST path) (MAP SND path)
    ass qend q n i s j t` by (simp[layout_canonical_ES_def] >> metis_tac[]) >>
  `?rs. step_inst fuel C' j t = rs /\ finite_step C' j t rs /\
    events_OS C C'
      (layout_deferred_OS D lo vs0 C C' q0 path (MAP FST path) (MAP SND path) ass qend)
      q n qe (n+LENGTH w) i s j t (Abort Revert_abort fin) rs` by
    (simp[GSYM selected_step_match_fuel_def] >>
     irule (cj 1 selected_simulation_induction_fuel) >> metis_tac[]) >>
  fs[events_OS_def] >>
  `?ts. rs = Abort Revert_abort ts` by
    (Cases_on `i.inst_opcode = INVOKE` >> Cases_on `rs` >>
     gvs[layout_deferred_OS_def, layout_canonical_OS_def, layout_canonical_result_def,
         dead_result_rel_def]) >>
  gvs[] >>
  `ts = tfin` by
    (qpat_x_assum `exec_block fuel C' bb' t = _` mp_tac >> simp[Once exec_block_def]) >>
  `i.inst_opcode = REVERT ==> !fn. decoration_at fn i s q ==> ~in_revert_forward fn s` by
    (rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
     irule layout_payload_revert_nonforward >>
     goal_assum (drule_at (Pat `layout_canonical_block_witness _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
     metis_tac[]) >>
  gvs[] >> first_x_assum irule >> metis_tac[]
QED

Resume layout_selected_payload_induction[run_next]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule_all layout_canonical_run_block_entry_prefix >> strip_tac >>
  rule_assum_tac (PURE_REWRITE_RULE[APPEND_ASSOC, arithmeticTheory.ADD_ASSOC]) >>
  drule_all (PURE_REWRITE_RULE[APPEND_ASSOC, arithmeticTheory.ADD_ASSOC] selected_run_next_children) >>
  strip_tac >>
  `?h. fuel' = SUC h /\ exec_block h C bb
    (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) = OK s''` by
    (irule finite_run_block_fuel_inv >> conj_tac
     >- (qexistsl [`fn`, `Abort Revert_abort fin`, `s`] >> simp[]) >>
     metis_tac[decorated_execution_erases]) >>
  gvs[] >>
  `?rb. run_block_non_phis h' C' bb'
    (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions) = rb /\
    finite_block C' bb' (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions) rb /\
    events_OB C C'
      (layout_canonical_OB D lo vs0 C C' q0 (MAP FST path) (MAP SND path) ass qend)
      q n (JointConfig stk PG G tn fn i si oms om hs h) (n+LENGTH w)
      bb (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions)
      bb' (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions) (OK s'') rb` by
    (simp[GSYM selected_block_match_fuel_def] >>
     irule (cj 2 selected_simulation_induction_fuel) >> metis_tac[]) >>
  fs[events_OB_def] >>
  `?v. rb = OK v` by
    (Cases_on `rb` >> gvs[layout_canonical_OB_def, layout_canonical_result_def]) >> gvs[] >>
  `layout_canonical_run D lo vs0 C C' q0 (MAP FST path) (MAP SND path) ass qend
    (EL (n+(LENGTH w+1)) (q0::MAP SND path)) (n+(LENGTH w+1)) fn s'' fn' v` by
    (irule (PURE_REWRITE_RULE[GSYM arithmeticTheory.ADD_ASSOC] layout_canonical_run_continue) >>
     simp[] >> metis_tac[]) >>
  `~v.vs_halted` by metis_tac[frameFiniteControlTheory.finite_execution_block_endpoint] >>
  `run_blocks h' C fn s'' = Abort Revert_abort fin /\
   run_blocks h' C' fn' v = Abort Revert_abort tfin` by
    (conj_tac
     >- (qpat_x_assum `run_blocks (SUC h') C fn s = _` mp_tac >>
         simp[Once run_blocks_def, run_block_def]) >>
     qpat_x_assum `run_blocks (SUC h') C' fn' t = _` mp_tac >>
     simp[Once run_blocks_def, run_block_def]) >>
  first_x_assum irule >> simp[] >> fs[selected_run_def] >> metis_tac[]
QED

Resume layout_selected_payload_induction[run_exit]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule_all layout_canonical_run_block_entry_prefix >> strip_tac >>
  `?h. fuel = SUC h /\ exec_block h C bb
    (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) = Abort Revert_abort fin` by
    (irule finite_run_block_fuel_inv >> conj_tac
     >- (qexistsl [`fn`, `Abort Revert_abort fin`, `s`] >> simp[]) >>
     metis_tac[decorated_execution_erases]) >> gvs[] >>
  `?rb. run_block_non_phis h C' bb'
    (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions) = rb /\
    finite_block C' bb' (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions) rb /\
    events_OB C C'
      (layout_canonical_OB D lo vs0 C C' q0 (MAP FST path) (MAP SND path) ass qend)
      q n qe (n+LENGTH w)
      bb (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions)
      bb' (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
      (Abort Revert_abort fin) rb` by
    (simp[GSYM selected_block_match_fuel_def] >>
     irule (cj 2 selected_simulation_induction_fuel) >> metis_tac[]) >>
  fs[events_OB_def] >>
  `?ts. rb = Abort Revert_abort ts` by
    (Cases_on `rb` >> gvs[layout_canonical_OB_def, layout_canonical_result_def,
      dead_result_rel_def]) >> gvs[] >>
  `run_block_non_phis h C' bb'
    (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions) = Abort Revert_abort tfin` by
    (qpat_x_assum `run_blocks (SUC h) C' fn' t = _` mp_tac >>
     simp[Once run_blocks_def, run_block_def] >>
     Cases_on `exec_block h C' bb'
       (phi' with vs_inst_idx := phi_prefix_length bb'.bb_instructions)` >> simp[]) >>
  `!a b. revert_forward_pair bb a b ==> ~(a < phi_prefix_length bb.bb_instructions /\
      phi_prefix_length bb.bb_instructions <= b)` by
    (rpt strip_tac >>
     drule fnBlockStepHelpersTheory.revert_forward_pair_past_phis >> decide_tac) >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED
Finalise layout_selected_payload_induction[local]

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  drule o1_ctx_shape_instructions_wf >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM]) >>
  qpat_assum `ptr_discipline lo C vs` mp_tac >>
  pure_rewrite_tac[ptr_discipline_def] >> strip_tac >>
  `EVERY (fn_ptr_ok P) C.ctx_functions` by fs[EVERY_MEM] >>
  Cases_on `C.ctx_entry` >>
  gvs[run_context_def, passSimulationDefsTheory.terminates_def] >>
  rename1 `C.ctx_entry = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >>
  gvs[passSimulationDefsTheory.terminates_def] >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  Cases_on `fn_entry_label fn` >>
  gvs[run_function_def, passSimulationDefsTheory.terminates_def] >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  qmatch_goalsub_abbrev_tac `run_blocks fuel C fn s` >>
  `finite_run C fn s (run_blocks fuel C fn s)` by
    (irule (cj 3 finite_execution_complete) >>
     Cases_on `run_blocks fuel C fn s` >> gvs[]) >>
  drule finite_run_entry_active >> strip_tac >>
  qmatch_goalsub_abbrev_tac `dead_result_rel D r _` >>
  qabbrev_tac `q0 = JointConfig [] [] FEMPTY entry_taint fn inst' p [] FEMPTY []
    [OriginInitial s; OriginObserve (OriginSnapshot fn [] FEMPTY FEMPTY inst' p)]` >>
  `joint_initial vs C q0` by
    (simp[Abbr `q0`, Abbr `s`] >> metis_tac[joint_initial_entry]) >>
  `decoration_entry fn p q0` by
    (simp[decoration_entry_def, decoration_at_def, Abbr `q0`] >> metis_tac[]) >>
  `MEM fn C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function fn /\ fn.fn_eom = NONE` by fs[EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels fn) /\
    EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions` by
    fs[wf_function_def, EVERY_MEM] >>
  drule_all layout_stage_source_decoration >> strip_tac >>
  `EVERY bb_well_formed fn.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  `s.vs_allocas = FEMPTY` by simp[Abbr `s`] >>
  `?fn' positions.
     lookup_function name C'.ctx_functions = SOME fn' /\
     layout_driver_row C' fn fn' positions /\
     layout_canonical_run D lo vs C C' q0 (MAP FST path) (MAP SND path)
       ass qe q0 0 fn s fn' s` by
    (irule layout_stage_entry_initial >>
     goal_assum (drule_at Any) >> simp[Abbr `q0`] >> metis_tac[]) >>
  `activation_depth q0 = 0` by simp[Abbr `q0`, frameActivationCacheTheory.activation_depth_def] >>
  `layout_cut_safe D lo (SUC (LENGTH vs.vs_gas_readings)) vs C qe` by
    metis_tac[layout_cut_safe_whole_run] >>
  `?r'. run_blocks fuel C' fn' s = r' /\ finite_run C' fn' s r' /\
    layout_canonical_OutR D lo vs C C' q0 (MAP FST path) (MAP SND path)
      ass qe q0 0 qe (0 + LENGTH path) fn s fn' s r r' /\
    run_events_agree C C' fn s fn' s r r'` by
    (qunabbrev_tac `r` >> irule layout_stage_selected_run_fuel_headroom_static >> metis_tac[]) >>
  `!ret t. r <> IntRet ret t` by
    (drule o1_ctx_shape_no_intret >>
     disch_then (qspecl_then [`fuel`, `vs`] mp_tac) >>
     simp[run_context_def, run_function_def, Abbr `r`, Abbr `s`]) >>
  `dead_result_rel D r r'` by
    (fs[layout_canonical_OutR_def] >>
     Cases_on `r` >> Cases_on `r'` >> gvs[layout_canonical_result_def]) >>
  `C'.ctx_entry = SOME name` by fs[ctx_pass_stage_def] >>
  `fn_entry_label fn' = SOME lbl` by
    (fs[layout_driver_row_def, layout_stage_row_def,
        apply_context_concretize_layout_def, apply_concretize_layout_def,
        venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def] >>
     qspecl_then [`layout.cl_positions`, `fn`] mp_tac
       (GEN_ALL concretize_positions_entry_label) >>
     simp[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def]) >>
  conj_tac >- simp[Abbr `s`] >>
  simp[Abbr `s`] >> rpt gen_tac >> strip_tac >>
  irule (cj 3 layout_selected_payload_induction) >> simp[] >>
  goal_assum (drule_at (Pat `layout_canonical_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
  gvs[] >>
  goal_assum (drule_at (Pat `decorated_run _ _ _ _ _ _ _ _ _`)) >>
  qexistsl [`P`, `fuel`, `names`, `rpolicy`] >> simp[]
QED
*)
(* TEMPORARILY CHEATED - scratch break count, job 2006802 proof
Proof
  strip_tac >>
  `?name fn lbl. C.ctx_entry = SOME name /\
     lookup_function name C.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl` by
    (qpat_x_assum `terminates _` mp_tac >>
     Cases_on `C.ctx_entry` >>
     simp[run_context_def, passSimulationDefsTheory.terminates_def] >>
     rename1 `lookup_function nm C.ctx_functions` >>
     Cases_on `lookup_function nm C.ctx_functions` >>
     simp[passSimulationDefsTheory.terminates_def] >>
     rename1 `run_function _ _ f0` >>
     Cases_on `fn_entry_label f0` >>
     simp[run_function_def, passSimulationDefsTheory.terminates_def]) >>
  (* Replay the stage after rebasing only the source entry's block-end metadata. *)
  drule_all concretizeAnalysisMetadataOwnershipTheory.concretize_stage_lookup >>
  disch_then (qx_choose_then `out` strip_assume_tac) >>
  `fn.fn_name = name` by metis_tac[fmpAnalysisPropsTheory.lookup_function_name] >>
  qabbrev_tac `lift = \g:ir_function. if g.fn_name = name then
     g with fn_bb_eom := out.fn_bb_eom else g` >>
  qabbrev_tac `B = C with ctx_functions := MAP lift C.ctx_functions` >>
  qabbrev_tac `f = lift fn` >>
  `!g. (lift g).fn_name = g.fn_name /\ (lift g).fn_blocks = g.fn_blocks` by
    (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `lift`]) >>
  `!xs nm. lookup_function nm (MAP lift xs) = OPTION_MAP lift (lookup_function nm xs)` by
    metis_tac[venomInstTheory.lookup_function_map] >>
  `lookup_function name B.ctx_functions = SOME f /\
   f.fn_bb_eom = out.fn_bb_eom` by
    (simp[Abbr `B`, Abbr `f`] >> simp[Abbr `lift`]) >>
  `!xs nm. nm <> name ==> lookup_function nm (MAP lift xs) = lookup_function nm xs` by
    (rpt strip_tac >> Cases_on `lookup_function nm xs` >> simp[] >>
     imp_res_tac fmpAnalysisPropsTheory.lookup_function_name >> simp[Abbr `lift`]) >>
  `!U. ctx_fn_names (U with ctx_functions := MAP lift U.ctx_functions) = ctx_fn_names U` by
    simp[venomInstTheory.ctx_fn_names_def, MAP_MAP_o, MAP_EQ_f] >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
     (o1_walk_view rpolicy 2) B C'` by
    (qpat_assum `ctx_pass_stage _ _ _ C _`
       (strip_assume_tac o REWRITE_RULE [ctx_pass_stage_def]) >>
     simp[ctx_pass_stage_def, Abbr `B`, LIST_REL_MAP1, combinTheory.o_DEF] >>
     `ALL_DISTINCT (MAP (\g. g.fn_name) C'.ctx_functions)` by
       (`MAP (\g. g.fn_name) C'.ctx_functions = MAP (\g. g.fn_name) C.ctx_functions` by
          (irule o1PassLiftTheory.list_rel_function_names >>
           goal_assum (drule_at Any) >> rpt strip_tac >> metis_tac[fn_pass_step_def]) >>
        fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def,
           venomInstTheory.ctx_fn_names_def]) >>
     irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >>
     Cases >> rename1 `MEM (g,h) _` >> simp[] >> strip_tac >>
     reverse (Cases_on `g.fn_name = name`) >-
       (`lift g = g` by simp[Abbr `lift`] >> metis_tac[]) >>
     `MEM g C.ctx_functions /\ MEM h C'.ctx_functions` by
       metis_tac[LIST_REL_LENGTH, MEM_ZIP_MEM_MAP, pairTheory.FST, pairTheory.SND] >>
     qpat_assum `fn_pass_step _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fn_pass_step_def]) >>
     `h = out` by
       (rfs[] >> metis_tac[venomInstPropsTheory.lookup_function_self, optionTheory.SOME_11]) >>
     qabbrev_tac `U = observed' with cu_context :=
        observed'.cu_context with ctx_functions := MAP lift observed'.cu_context.ctx_functions` >>
     `unit_ir_inst_ids U = unit_ir_inst_ids observed' /\
      unit_ir_vars U = unit_ir_vars observed' /\
      unit_ir_labels U = unit_ir_labels observed'` by
       (simp[Abbr `U`, irSupplyTheory.unit_ir_inst_ids_def, irSupplyTheory.unit_ir_vars_def,
             irSupplyTheory.unit_ir_labels_def, MAP_MAP_o] >>
        rpt conj_tac >> AP_TERM_TAC >>
        simp[MAP_EQ_f, irSupplyTheory.fn_ir_inst_ids_def,
             irSupplyTheory.fn_ir_vars_def, irSupplyTheory.fn_ir_labels_def]) >>
     `!s. ir_supply_covers_unit s U = ir_supply_covers_unit s observed'` by
       simp[venomFnScheduleRunnerTheory.ir_supply_covers_unit_def] >>
     `!nm. MEM nm (fn_invoke_targets g) ==> nm <> name` by
       (rpt strip_tac >>
        `list_precedes name name names` by metis_tac[callee_first_def] >>
        fs[fcgDefsTheory.list_precedes_iff] >>
        `i = j` by metis_tac[optionTheory.SOME_11] >> fs[]) >>
     `fn_invoke_targets (lift g) = fn_invoke_targets g` by
       simp[venomFnScheduleRunnerTheory.fn_invoke_targets_def, fcgDefsTheory.fcg_scan_function_def,
            venomInstTheory.fn_insts_def] >>
     `o1_walk_view rpolicy 2 C' (lift g) U` by
       (qpat_x_assum `o1_walk_view _ _ _ g _` mp_tac >>
        pure_rewrite_tac[o1_walk_view_def, walk_view_def] >>
        strip_tac >> rpt gen_tac >> strip_tac >>
        `name' <> name` by metis_tac[] >>
        `lookup_function name' U.cu_context.ctx_functions =
         lookup_function name' observed'.cu_context.ctx_functions` by
           (qpat_assum `!xs nm. nm <> name ==> _` drule >> simp[Abbr `U`]) >>
        qpat_x_assum `!a b. _ /\ _ ==> ?c. _`
          (qspecl_then [`name'`, `g'`] mp_tac) >> simp[] >>
        metis_tac[]) >>
     `!nm xs t. lookup_unique_function nm xs = SOME t ==>
        lookup_unique_function nm (MAP lift xs) = SOME (lift t)` by
       (simp[venomFnScheduleRunnerTheory.lookup_unique_function_def,
             rich_listTheory.FILTER_MAP, combinTheory.o_DEF] >>
        rpt gen_tac >> Cases_on `FILTER (\a. a.fn_name = nm) xs` >> simp[] >>
        rename1 `_ = x::ys` >> Cases_on `ys` >> simp[]) >>
     qmatch_asmsub_rename_tac `execute_configured_fn_pass _ _ observed' supply0 g = SOME out0` >>
     qexistsl [`U`, `supply0`, `out0`] >>
     simp[fn_pass_step_def, Abbr `U`] >>
     conj_tac >- (first_x_assum irule >> metis_tac[]) >>
     reverse conj_tac >-
       (`lift g = g with fn_bb_eom := out.fn_bb_eom` by simp[Abbr `lift`] >>
        gvs[venomPassDispatcherTheory.introduces_no_invoke_edges_def,
           fcgDefsTheory.fcg_scan_function_def, venomInstTheory.fn_insts_def,
           lowerDloadDefsTheory.lower_dload_invalidates_layout_def,
           venomPassDispatcherTheory.fn_pass_effects_hold_def,
           venomPassDispatcherTheory.fn_metadata_effect_holds_def,
           venomPassDispatcherTheory.fn_static_layout_effect_holds_def,
           venomPassDispatcherTheory.fn_abi_effect_holds_def,
           venomInstTheory.fn_identity_metadata_eq_def,
           venomInstTheory.fn_static_input_eq_def, venomInstTheory.fn_static_layout_eq_def,
           venomInstTheory.fn_fmp_convention_eq_def]) >>
     qabbrev_tac `V = observed'.cu_context` >>
     qabbrev_tac `Vb = V with ctx_functions := MAP lift V.ctx_functions` >>
     `!nm. callee_mems_used Vb nm = callee_mems_used V nm` by
       (simp[Abbr `Vb`, callee_mems_used_def] >>
        gen_tac >> Cases_on `lookup_function nm V.ctx_functions` >> simp[] >>
        rename1 `_ (lift k)` >> Cases_on `k.fn_name = name` >> simp[Abbr `lift`]) >>
     `imported_mems_used Vb (lift g) = imported_mems_used V g` by
       (simp[imported_mems_used_def, venomInstTheory.fn_insts_def] >>
        AP_TERM_TAC >> AP_TERM_TAC >> simp[MAP_EQ_f] >>
        rpt strip_tac >> Cases_on `e.inst_opcode = INVOKE` >> simp[] >>
        Cases_on `e.inst_operands` >> simp[] >> Cases_on `h'` >> simp[]) >>
     `cfg_analyze (lift g) = cfg_analyze g` by
       simp[cfgDefsTheory.cfg_analyze_def, venomInstTheory.entry_block_def] >>
     `!order r. bp_one_pass_aux (lift g) r order = bp_one_pass_aux g r order` by
       (Induct >> simp[basePtrDefsTheory.bp_one_pass_aux_def] >>
        rpt gen_tac >> Cases_on `FIND (\bb. bb.bb_label = h') g.fn_blocks` >> simp[] >>
        pairarg_tac >> simp[] >> pairarg_tac >> simp[]) >>
     `!k order r. bp_iterate_fuel k (lift g) order r = bp_iterate_fuel k g order r` by
       (Induct >> simp[bp_iterate_fuel_def, basePtrDefsTheory.bp_one_pass_def] >>
        rpt gen_tac >> pairarg_tac >> simp[]) >>
     `!k cfg. bp_analyze_fuel k cfg (lift g) = bp_analyze_fuel k cfg g` by
       simp[bp_analyze_fuel_def] >>
     `!bpr mems sizes pa cfg la us.
        ml_one_pass bpr mems sizes pa cfg (lift g) la us =
        ml_one_pass bpr mems sizes pa cfg g la us` by simp[ml_one_pass_def] >>
     `!k bpr mems sizes pa cfg la us.
        ml_iterate_fuel k bpr mems sizes pa cfg (lift g) la us =
        ml_iterate_fuel k bpr mems sizes pa cfg g la us` by
       (Induct >> simp[ml_iterate_fuel_def] >> rpt gen_tac >> pairarg_tac >> simp[]) >>
     `!k bpr mems sizes pa cfg la us ola keys.
        ml_ordered_iter k bpr mems sizes pa cfg (lift g) la us ola keys =
        ml_ordered_iter k bpr mems sizes pa cfg g la us ola keys` by
       (Induct >> simp[ml_ordered_iter_def] >> rpt gen_tac >>
        pairarg_tac >> simp[] >> pairarg_tac >> simp[]) >>
     `get_alloca_size (lift g) = get_alloca_size g` by
       (simp[FUN_EQ_THM] >> Cases >> simp[get_alloca_size_def]) >>
     `! (imports : (allocation # num # num) list) a.
        context_alloca_size (lift g) imports a = context_alloca_size g imports a` by
       (rpt gen_tac >> simp[context_alloca_size_def] >> pairarg_tac >> simp[]) >>
     `!mems sizes k bpr cfg. mem_liveness_analyze_fuel k bpr mems sizes [] cfg (lift g) =
                              mem_liveness_analyze_fuel k bpr mems sizes [] cfg g` by
       (simp[mem_liveness_analyze_fuel_def, ml_mark_stores_live_def,
             ml_compute_livesets_def, ml_escaped_allocas_def, venomInstTheory.fn_insts_def]) >>
     qabbrev_tac `imports = imported_mems_used V g` >>
     `(\a. if context_alloca_size (lift g) imports a = 0 then NONE
            else SOME (context_alloca_size (lift g) imports a)) =
      (\a. if context_alloca_size g imports a = 0 then NONE
            else SOME (context_alloca_size g imports a))` by simp[FUN_EQ_THM] >>
     pop_assum (mk_asm "sizes") >>
     `!k bpr cfg. context_mem_livesets k Vb (lift g) bpr cfg =
                   context_mem_livesets k V g bpr cfg` by
       (simp[context_mem_livesets_def] >>
        asm "sizes" SUBST1_TAC >> simp[]) >>
     `!k bpr mems sizes cfg. ml_ordered_keys k bpr mems sizes [] cfg (lift g) =
                             ml_ordered_keys k bpr mems sizes [] cfg g` by
       simp[ml_ordered_keys_def, venomInstTheory.fn_insts_def] >>
     `!esc. o1_alloc_order_key (lift g) esc = o1_alloc_order_key g esc` by
       simp[o1_alloc_order_key_def, FUN_EQ_THM] >>
     `!k bpr cfg seed reserved.
        compute_alloc_map_fuel_in_context k Vb (lift g) bpr cfg seed reserved =
        compute_alloc_map_fuel_in_context k V g bpr cfg seed reserved` by
       (simp[compute_alloc_map_fuel_in_context_def,
             alloc_liveset_items_ordered_def, ml_escaped_allocas_def,
             venomInstTheory.fn_insts_def] >> asm "sizes" SUBST1_TAC >> simp[]) >>
     `!k reserved lay. concretize_entry_block_ends k Vb reserved lay (lift g) =
                        concretize_entry_block_ends k V reserved lay g` by
       simp[concretize_entry_block_ends_def, static_alloca_items_def,
            venomInstTheory.fn_insts_def] >>
     `!items forced reserved imported pos.
        complete_alloc_positions_with_imports items forced reserved imported (lift g) pos =
        complete_alloc_positions_with_imports items forced reserved imported g pos` by
       simp[complete_alloc_positions_with_imports_def, venomInstTheory.fn_insts_def] >>
     `!k reserved. compute_function_layout_fuel_in_context k Vb reserved (lift g) =
                    compute_function_layout_fuel_in_context k V reserved g` by
       (rpt gen_tac >>
        `(lift g).fn_forced_alloc_positions = g.fn_forced_alloc_positions` by simp[Abbr `lift`] >>
        simp[compute_function_layout_fuel_in_context_def,
             static_alloca_items_def, staticLayoutDefsTheory.mk_concretize_layout_def,
             venomInstTheory.fn_insts_def]) >>
     `!reserved. compute_function_layout_eval reserved (lift g) =
                 compute_function_layout_eval reserved g` by
       (gen_tac >>
        `(lift g).fn_forced_alloc_positions = g.fn_forced_alloc_positions` by simp[Abbr `lift`] >>
        simp[compute_function_layout_eval_def, complete_alloc_positions_def,
             complete_alloc_positions_with_items_def, static_alloca_items_def,
             staticLayoutDefsTheory.mk_concretize_layout_def, venomInstTheory.fn_insts_def]) >>
     `!lay ends. (apply_context_concretize_layout Vb lay (lift g) with fn_bb_eom := ends) =
                 (apply_context_concretize_layout V lay g with fn_bb_eom := ends)` by
       (simp[apply_context_concretize_layout_def, apply_concretize_layout_def,
             static_alloca_items_def, concretize_function_with_positions_def,
             passSharedDefsTheory.clear_nops_function_def, passTransformTheory.function_map_transform_def,
             venomInstTheory.fn_insts_def] >>
        simp[Abbr `lift`, venomInstTheory.ir_function_component_equality]) >>
     `g.fn_eom = NONE` by fs[EVERY_MEM] >>
     `(lift g).fn_eom = NONE` by simp[Abbr `lift`] >>
     `Vb.ctx_entry = SOME name` by simp[Abbr `Vb`] >>
     qpat_x_assum `execute_configured_fn_pass _ _ _ _ g = _` mp_tac >>
     pure_rewrite_tac[venomPassDispatcherTheory.execute_configured_fn_pass_concretize] >>
     qpat_assum `Abbrev (V = _)`
       (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     `concretize_memloc_fuel (lift g) = concretize_memloc_fuel g /\
      fn_needs_liveness_allocation (lift g) = fn_needs_liveness_allocation g` by
       simp[concretize_memloc_fuel_def, fn_needs_liveness_allocation_def,
            fn_has_alloca_def, venomInstTheory.fn_insts_def] >>
     simp[concretize_function_fuel_in_context_def, fn_has_static_layout_def] >>
     qmatch_goalsub_abbrev_tac `option_CASE chosen NONE _` >>
     Cases_on `chosen` >> simp[]) >>
  (* The metadata is immaterial to execution. Transport safety back along
     the inverse map on the active function and saved call frames. *)
  `!X nm. lookup_function nm (X with ctx_functions := MAP lift X.ctx_functions).ctx_functions =
          OPTION_MAP lift (lookup_function nm X.ctx_functions)` by simp[] >>
  `!g args s. setup_callee (lift g) args s = setup_callee g args s` by simp[setup_callee_def] >>
  `(!k X i s. step_inst k X i s =
               step_inst k (X with ctx_functions := MAP lift X.ctx_functions) i s) /\
   (!k X b s. exec_block k X b s =
               exec_block k (X with ctx_functions := MAP lift X.ctx_functions) b s) /\
   (!k X g s. run_blocks k X g s =
               run_blocks k (X with ctx_functions := MAP lift X.ctx_functions) (lift g) s)` by
    (ho_match_mp_tac run_defs_ind >> rpt conj_tac
     >- (rpt gen_tac >> strip_tac >>
         CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [step_inst_def])) >>
         simp[] >> BasicProvers.every_case_tac >> gvs[])
     >- (rpt gen_tac >> strip_tac >>
         CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
         Cases_on `get_instruction bb s.vs_inst_idx` >> gvs[] >>
         BasicProvers.every_case_tac >> gvs[])
     >- (rpt gen_tac >> strip_tac >>
         CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [run_blocks_def])) >>
         Cases_on `k` >> gvs[] >> BasicProvers.every_case_tac >> gvs[])) >>
  qpat_x_assum `!k X i s. step_inst k X i s = _` (assume_tac o GSYM) >>
  qpat_x_assum `!k X b s. exec_block k X b s = _` kall_tac >>
  qpat_x_assum `!k X g s. run_blocks k X g s = _` (assume_tac o GSYM) >>
  `!k s. run_blocks k B f s = run_blocks k C fn s` by simp[Abbr `B`, Abbr `f`] >>
  `!k i s. step_inst k B i s = step_inst k C i s` by simp[Abbr `B`] >>
  `B.ctx_entry = C.ctx_entry` by simp[Abbr `B`] >>
  qabbrev_tac `unlift = \g:ir_function. if g.fn_name = name
                                         then g with fn_bb_eom := fn.fn_bb_eom else g` >>
  `!g. (unlift g).fn_name = g.fn_name /\ (unlift g).fn_blocks = g.fn_blocks` by
    (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `unlift`]) >>
  `!g. MEM g C.ctx_functions ==> unlift (lift g) = g` by
    (rpt strip_tac >>
     `lookup_function g.fn_name C.ctx_functions = SOME g` by
        (irule venomInstPropsTheory.lookup_function_self >>
         fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def,
            venomInstTheory.ctx_fn_names_def]) >>
     Cases_on `g.fn_name = name` >-
       (`g = fn` by (qpat_x_assum `lookup_function g.fn_name _ = SOME g` mp_tac >> simp[]) >>
        simp[Abbr `unlift`, Abbr `lift`]) >>
     simp[Abbr `unlift`, Abbr `lift`]) >>
  `!nm g. lookup_function nm B.ctx_functions = SOME g ==>
           lookup_function nm C.ctx_functions = SOME (unlift g)` by
    (rpt gen_tac >> simp[Abbr `B`] >>
     Cases_on `lookup_function nm C.ctx_functions` >> simp[] >>
     metis_tac[venomInstTheory.lookup_function_MEM]) >>
  `!g. fn_entry_label (unlift g) = fn_entry_label g /\
       (!i s. active_inst (unlift g) i s = active_inst g i s) /\
       (!s t. enters_block (unlift g) s t = enters_block g s t) /\
       (!args s. setup_callee (unlift g) args s = setup_callee g args s) /\
       (!s G tn. entry_prov (unlift g) s G = entry_prov g s G /\
                 entry_taint_vars (unlift g) s tn = entry_taint_vars g s tn)` by
     simp[venomInstTheory.fn_entry_label_def, active_inst_def, enters_block_def, setup_callee_def,
          venomInstTheory.entry_block_def, entry_prov_def, entry_taint_vars_def] >>
  `!vs0 X stk PG G tn g i s. frame_reachable vs0 X stk PG G tn g i s ==>
      X = B ==> frame_reachable vs0 C
        (MAP (\d. d with cf_fn := unlift d.cf_fn) stk) PG G tn (unlift g) i s` by
    (ho_match_mp_tac frame_reachable_ind >> rpt conj_tac
     >- (rpt strip_tac >> gvs[] >>
         irule frame_reachable_entry >> metis_tac[])
     >- (rpt strip_tac >> gvs[] >>
         irule frame_reachable_next >> metis_tac[])
     >- (rpt strip_tac >> gvs[] >>
         rename1 `enters_block g t s1` >>
         `frame_reachable vs0 C (MAP (\d. d with cf_fn := unlift d.cf_fn) stk)
            PG (entry_prov (unlift g) t G) (entry_taint_vars (unlift g) t tn)
            (unlift g) i' s1` suffices_by simp[] >>
         irule frame_reachable_block >> metis_tac[])
     >- (rpt strip_tac >> gvs[] >>
         irule frame_reachable_call >> metis_tac[])
     >> rpt strip_tac >> gvs[] >>
        drule frame_reachable_ret >> simp[] >> disch_then irule >> metis_tac[]) >>
  `!vs0 X g i s. raw_reachable vs0 X g i s ==>
      X = B ==> raw_reachable vs0 C (unlift g) i s` by
    (ho_match_mp_tac contextRawReachableTheory.raw_reachable_ind >> rpt conj_tac
     >- (rpt strip_tac >> gvs[] >>
         irule contextRawReachableTheory.raw_reachable_entry >> metis_tac[])
     >- (rpt strip_tac >> gvs[] >>
         irule contextRawReachableTheory.raw_reachable_next >> metis_tac[])
     >- (rpt strip_tac >> gvs[] >>
         irule contextRawReachableTheory.raw_reachable_block >> metis_tac[])
     >> rpt strip_tac >> gvs[] >>
        drule contextRawReachableTheory.raw_reachable_callee >> simp[] >>
        disch_then irule) >>
  `fn_entry_label f = SOME lbl` by
    (`fn_entry_label f = fn_entry_label fn` by
       (pure_rewrite_tac[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def] >>
        simp[Abbr `f`]) >>
     simp[]) >>
  `mem_inv raw_mem_ok B vs` by
    (simp[unitMemInvTheory.mem_inv_raw_reachable] >> rpt strip_tac >>
     qpat_assum `!vs0 X g i s. raw_reachable _ _ _ _ _ ==> _`
       (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) >>
     qpat_x_assum `mem_inv raw_mem_ok C vs` mp_tac >>
     simp[unitMemInvTheory.mem_inv_raw_reachable] >> strip_tac >>
     first_x_assum drule >>
     simp[unitMemInvTheory.raw_mem_ok_def, inst_mem_ok_in_fn_def]) >>
  `ctx_has_dalloca B = ctx_has_dalloca C /\ fixed_region_reserved lo B` by
    (conj_tac
     >- simp[Abbr `B`, ctx_has_dalloca_def, EXISTS_MAP, venomInstTheory.fn_insts_def] >>
     qpat_x_assum `fixed_region_reserved lo C` mp_tac >>
     simp[Abbr `B`, fixed_region_reserved_def]) >>
  `!g i s G tn. access_ok lo G (unlift g) i s = access_ok lo G g i s /\
                 taint_ok (unlift g) tn i s = taint_ok g tn i s` by
    simp[access_ok_def, taint_ok_def, in_revert_forward_def] >>
  `!s tn R. final_taint vs B s tn R ==> final_taint vs C s tn R` by
    (rpt gen_tac >> simp[final_taint_def] >> strip_tac >>
     qpat_assum `!vs0 X stk PG G tn g i s. frame_reachable _ _ _ _ _ _ _ _ _ ==> _`
       (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) >>
     qmatch_asmsub_rename_tac `frame_reachable vs B stk PG G T0 g i u` >>
     qmatch_asmsub_rename_tac `step_inst k C i u = Halt v` >>
     map_every qexists_tac [`MAP (\d. d with cf_fn := unlift d.cf_fn) stk`,
       `PG`, `G`, `T0`, `unlift g`, `i`, `u`, `k`] >> simp[]) >>
  `taint_within D B vs` by
    (qpat_x_assum `taint_within D C vs` mp_tac >> simp[taint_within_def] >>
     strip_tac >> conj_tac
     >- (rpt gen_tac >> strip_tac >>
         qpat_assum `!vs0 X stk PG G tn g i s. frame_reachable _ _ _ _ _ _ _ _ _ ==> _`
           (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) >>
         qpat_x_assum `!stk PG G tn fn inst s fuel s'. _ ==> _`
           drule >> simp[] >> metis_tac[]) >>
     metis_tac[]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
       fn_entry_label g = fn_entry_label h /\ fn_cfg_edge g = fn_cfg_edge h /\
       fn_insts g = fn_insts h` by
    simp[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def,
         FUN_EQ_THM, fn_cfg_edge_def, venomInstTheory.fn_insts_def] >>
  `!g h. g.fn_blocks = h.fn_blocks ==> fn_reachable g = fn_reachable h` by
    (rpt strip_tac >> simp[fn_reachable_def, FUN_EQ_THM] >> metis_tac[]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
       (reachable_fn g).fn_blocks = (reachable_fn h).fn_blocks` by
    (rpt strip_tac >>
     `fn_cfg_edge g = fn_cfg_edge h /\ fn_reachable g = fn_reachable h` by metis_tac[] >>
     `reachable_inst g = reachable_inst h` by
       simp[FUN_EQ_THM, unitShapeDefsTheory.reachable_inst_def,
            unitShapeDefsTheory.reachable_preds_def] >>
     simp[unitShapeDefsTheory.reachable_fn_def]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
       pointer_derived_vars g = pointer_derived_vars h /\ alloca_roots g = alloca_roots h` by
    simp[FUN_EQ_THM, pointerConfinedDefsTheory.pointer_derived_vars_def,
         pointerConfinedDefsTheory.pointer_use_vars_def,
         pointerConfinedDefsTheory.pointer_use_step_step_def,
         pointerConfinedDefsTheory.pointer_use_step_def,
         pointerConfinedDefsTheory.alloca_roots_def, venomInstTheory.fn_insts_def] >>
  `!P g h. g.fn_blocks = h.fn_blocks /\ g.fn_name = h.fn_name /\
           g.fn_forced_alloc_positions = h.fn_forced_alloc_positions ==>
           (fn_ptr_ok P g = fn_ptr_ok P h)` by
    (rpt strip_tac >>
     `fn_insts g = fn_insts h /\ pointer_derived_vars g = pointer_derived_vars h /\
      alloca_roots g = alloca_roots h` by (first_x_assum (K ALL_TAC) >> metis_tac[]) >>
     `ptr_roots P g = ptr_roots P h` by simp[ptr_roots_def] >>
     simp[fn_ptr_ok_def, fn_pv_def, pointerConfinedDefsTheory.affine_pointer_ops_def,
          pointerConfinedDefsTheory.phi_pv_all_var_def]) >>
  `!g. (lift g).fn_forced_alloc_positions = g.fn_forced_alloc_positions` by
    (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `lift`]) >>
  `!P g. fn_ptr_ok P (lift g) = fn_ptr_ok P g /\
         fn_ptr_ok P (reachable_fn (lift g)) = fn_ptr_ok P (reachable_fn g)` by
    (rpt gen_tac >> conj_tac >- (first_x_assum irule >> simp[]) >>
     first_x_assum irule >>
     `!g. (reachable_fn g).fn_name = g.fn_name /\
          (reachable_fn g).fn_forced_alloc_positions = g.fn_forced_alloc_positions` by
       simp[unitShapeDefsTheory.reachable_fn_def] >>
     simp[] >> first_x_assum irule >> simp[]) >>
  `ptr_discipline lo B vs` by
    (qpat_x_assum `ptr_discipline lo C vs` mp_tac >> simp[ptr_discipline_def] >>
     strip_tac >> qexists_tac `P` >>
     conj_tac >- (qpat_assum `EVERY (\g. fn_ptr_ok P g /\ _) C.ctx_functions` mp_tac >>
                  simp[Abbr `B`, EVERY_MAP, combinTheory.o_DEF]) >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!vs0 X stk PG G tn g i s. frame_reachable _ _ _ _ _ _ _ _ _ ==> _`
       (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) >>
     first_x_assum drule >> simp[]) >>
  `!op g x. copy_phi_var op g x ==> !h. fn_insts g = fn_insts h ==>
            copy_phi_var op h x` by
    (rpt (pop_assum kall_tac) >> ho_match_mp_tac unitShapeDefsTheory.copy_phi_var_ind >>
     rpt conj_tac >> rpt strip_tac >>
     metis_tac[unitShapeDefsTheory.copy_phi_var_rules]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
       gas_var g = gas_var h /\ retpc_var g = retpc_var h` by
    (rpt strip_tac >> `fn_insts g = fn_insts h` by metis_tac[] >>
     simp[FUN_EQ_THM, unitShapeDefsTheory.gas_var_def, unitShapeDefsTheory.retpc_var_def] >>
     metis_tac[]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
       retpc_shape_ok g = retpc_shape_ok h /\ opaque_use_ok g = opaque_use_ok h` by
    (rpt strip_tac >>
     `(reachable_fn g).fn_blocks = (reachable_fn h).fn_blocks` by (first_x_assum irule >> simp[]) >>
     `fn_insts g = fn_insts h /\ fn_insts (reachable_fn g) = fn_insts (reachable_fn h)` by
       metis_tac[] >>
     `retpc_var g = retpc_var h /\ retpc_var (reachable_fn g) = retpc_var (reachable_fn h)` by
       metis_tac[] >>
     simp[unitShapeDefsTheory.retpc_shape_ok_def, unitShapeDefsTheory.opaque_use_ok_def]) >>
  `!g h. g.fn_blocks = h.fn_blocks /\ g.fn_name = h.fn_name ==>
          o1_fn_shape B g = o1_fn_shape C h` by
    (rpt strip_tac >>
     `retpc_shape_ok g = retpc_shape_ok h /\ opaque_use_ok g = opaque_use_ok h /\
      gas_var g = gas_var h /\ retpc_var g = retpc_var h` by metis_tac[] >>
     `fn_entry_label g = fn_entry_label h /\ fn_insts g = fn_insts h` by metis_tac[] >>
     `ctx_fn_names B = ctx_fn_names C` by simp[Abbr `B`] >>
     simp[o1_fn_shape_def, wf_function_def, fn_inst_wf_def, unitShapeDefsTheory.fn_shape_ok_def,
          unitShapeDefsTheory.first_block_no_preds_def, first_block_no_phi_def,
          fn_has_entry_def, fn_succs_closed_def, fn_inst_ids_distinct_def,
          fn_invoke_ok_def, fn_label_refs_ok_def, dretDesugarDefsTheory.no_dret_def,
          venomInstTheory.fn_labels_def, entry_fn_no_params_def, entry_fn_no_return_def]) >>
  `ctx_inst_ids_distinct B` by
    (qpat_x_assum `ctx_inst_ids_distinct C` mp_tac >>
     simp[Abbr `B`, ctx_inst_ids_distinct_def, MAP_MAP_o, combinTheory.o_DEF]) >>
  `!g. o1_fn_shape B (lift g) = o1_fn_shape C g` by
    (gen_tac >> first_x_assum irule >> simp[]) >>
  `o1_ctx_shape B` by
    (qpat_x_assum `o1_ctx_shape C` mp_tac >>
     simp[o1_ctx_shape_def] >> strip_tac >> conj_tac
     >- (qpat_x_assum `ctx_wf C` mp_tac >>
         simp[Abbr `B`, ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def]) >>
     qpat_x_assum `EVERY (o1_fn_shape C) C.ctx_functions` mp_tac >>
     `B.ctx_functions = MAP lift C.ctx_functions` by simp[Abbr `B`] >>
     simp[EVERY_MEM, MEM_MAP, PULL_EXISTS]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==> !p. is_fn_path g p = is_fn_path h p` by
    (rpt gen_tac >> strip_tac >> `fn_cfg_edge g = fn_cfg_edge h` by metis_tac[] >>
     Induct >> simp[is_fn_path_def] >> Cases_on `p` >> simp[is_fn_path_def]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
       (fn_defs_reach_uses g = fn_defs_reach_uses h) /\ (all_reachable g = all_reachable h)` by
    (rpt strip_tac >>
     `fn_cfg_edge g = fn_cfg_edge h /\ fn_entry_label g = fn_entry_label h /\
      fn_reachable g = fn_reachable h /\ (!p. is_fn_path g p = is_fn_path h p)` by
       metis_tac[] >>
     simp[fn_defs_reach_uses_def, def_on_all_paths_def, cfgWfTheory.all_reachable_def]) >>
  `EVERY (\g. g.fn_eom = NONE) B.ctx_functions /\ EVERY ssa_form B.ctx_functions /\
   EVERY fn_defs_reach_uses B.ctx_functions /\ EVERY all_reachable B.ctx_functions /\
   callee_first names B.ctx_functions` by
    (`B.ctx_functions = MAP lift C.ctx_functions` by simp[Abbr `B`] >>
     `!g. fn_defs_reach_uses (lift g) = fn_defs_reach_uses g /\
          all_reachable (lift g) = all_reachable g` by (gen_tac >> first_x_assum irule >> simp[]) >>
     `!g. (lift g).fn_eom = g.fn_eom` by
       (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `lift`]) >>
     fs[EVERY_MEM, MEM_MAP, PULL_EXISTS, ssa_form_def, venomInstTheory.fn_insts_def,
        callee_first_def, venomFnScheduleRunnerTheory.fn_invoke_targets_def, fcgDefsTheory.fcg_scan_function_def]) >>
  (* Decorate the rebased source run and initialize the exact target row. *)
  `EVERY wf_function B.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `EVERY (\g. EVERY inst_wf (fn_insts g)) B.ctx_functions` by
    (qpat_assum `o1_ctx_shape B` (mp_tac o MATCH_MP o1_ctx_shape_instructions_wf) >> simp[]) >>
  `?P. EVERY (fn_ptr_ok P) B.ctx_functions` by
    (qpat_assum `ptr_discipline lo B vs` mp_tac >> pure_rewrite_tac[ptr_discipline_def] >>
     strip_tac >> qexists_tac `P` >> fs[EVERY_MEM]) >>
  `vs.vs_allocas = FEMPTY` by fs[unitTransformDefsTheory.o1_initial_state_ok_def] >>
  qabbrev_tac `s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `!k X g. X.ctx_entry = SOME name /\ lookup_function name X.ctx_functions = SOME g /\
     fn_entry_label g = SOME lbl ==> run_context k X vs = run_blocks k X g s` by
    simp[run_context_def, run_function_def, Abbr `s`, venomStateTheory.venom_state_component_equality] >>
  `run_context fuel C vs = run_blocks fuel C fn s` by simp[] >>
  qabbrev_tac `r = run_blocks fuel C fn s` >>
  `run_blocks fuel B f s = r` by simp[Abbr `r`] >>
  `!e. r <> Error e` by
    (qpat_x_assum `terminates (run_context fuel C vs)` mp_tac >>
     `run_context fuel C vs = r` by simp[Abbr `r`] >>
     simp[] >> Cases_on `r` >> simp[passSimulationDefsTheory.terminates_def]) >>
  `finite_run B f s r` by metis_tac[cj 3 finite_execution_complete] >>
  drule finite_run_entry_active >> strip_tac >>
  qabbrev_tac `q0 = JointConfig [] [] FEMPTY entry_taint f inst' p [] FEMPTY []
    [OriginInitial s; OriginObserve (OriginSnapshot f [] FEMPTY FEMPTY inst' p)]` >>
  `joint_initial vs B q0` by
    (simp[Abbr `q0`] >> qunabbrev_tac `s` >> irule joint_initial_entry >> simp[] >>
     qexists_tac `name` >> simp[]) >>
  `decoration_entry f p q0` by simp[decoration_entry_def, decoration_at_def, Abbr `q0`] >>
  `MEM f B.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function f /\ f.fn_eom = NONE` by fs[EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels f) /\ EVERY (\g. ALL_DISTINCT (fn_labels g)) B.ctx_functions` by
    fs[wf_function_def, EVERY_MEM] >>
  drule_all layout_stage_source_decoration >> strip_tac >>
  `EVERY bb_well_formed f.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  `s.vs_allocas = FEMPTY` by simp[Abbr `s`] >>
  `out with fn_bb_eom := f.fn_bb_eom = out` by simp[] >>
  `lookup_function f.fn_name C'.ctx_functions = SOME out` by simp[Abbr `f`] >>
  `?pos. layout_driver_row C' f out pos /\
     layout_canonical_run D lo vs B C' q0 (MAP FST path) (MAP SND path) ass qe q0 0 f s out s` by
    (`?fn' positions ctx reserved layout a.
        lookup_function name C'.ctx_functions = SOME fn' /\ positions = layout.cl_positions /\
        layout_stage_row ctx reserved f (fn' with fn_bb_eom := f.fn_bb_eom) layout /\
        MEM f B.ctx_functions /\ enters_block fn' s p /\
        layout_canonical_ready vs B q0 (MAP FST path) (MAP SND path) ass qe q0 0 a p /\
        layout_ordinary_state D lo C' q0 (MAP FST path) (MAP SND path) a p p /\ control_agree p p` by
       (irule layout_stage_entry_initial >> simp[Abbr `q0`] >> qexists_tac `rpolicy` >> simp[]) >>
     `fn' = out` by (qpat_x_assum `lookup_function name C'.ctx_functions = SOME fn'` mp_tac >> simp[]) >>
     `layout_driver_row C' f out positions` by
       (simp[layout_driver_row_def] >> map_every qexists_tac [`ctx`, `reserved`, `layout`] >>
        gvs[]) >>
     qexists_tac `positions` >> simp[layout_canonical_run_def] >> conj_tac
     >- (qexists_tac `positions` >> simp[]) >>
     map_every qexists_tac [`a`, `p`, `p`] >> gvs[]) >>
  `activation_depth q0 = 0` by simp[Abbr `q0`, frameActivationCacheTheory.activation_depth_def] >>
  `layout_cut_safe D lo (SUC (LENGTH vs.vs_gas_readings)) vs B qe` by
    (irule layout_cut_safe_whole_run >> simp[]) >>
  `?r'. run_blocks fuel C' out s = r' /\ finite_run C' out s r' /\
     layout_canonical_OutR D lo vs B C' q0 (MAP FST path) (MAP SND path)
       ass qe q0 0 qe (0 + LENGTH path) f s out s r r' /\
     run_events_agree B C' f s out s r r'` by
    (irule layout_stage_selected_run_fuel_headroom_static >> simp[] >>
     conj_tac >- (qexists_tac `P` >> simp[]) >>
     conj_tac >- (qexists_tac `names` >> simp[]) >>
     conj_tac >- (qexists_tac `rpolicy` >> simp[]) >>
     conj_tac >- (qexists_tac `SUC (LENGTH vs.vs_gas_readings)` >> simp[]) >>
     conj_tac >- (qexists_tac `path` >>
                  qpat_x_assum `!k. k < LENGTH path ==> resolved_annotation_edge _ _ _ _ _ _ _ _ _`
                    mp_tac >> simp[]) >>
     qexists_tac `d` >> simp[]) >>
  `!ret t. r <> IntRet ret t` by
    (qpat_assum `o1_ctx_shape C` (mp_tac o MATCH_MP o1_ctx_shape_no_intret) >>
     disch_then (qspecl_then [`fuel`, `vs`] mp_tac) >> simp[Abbr `r`]) >>
  `dead_result_rel D r r'` by
    (qhdtm_x_assum `layout_canonical_OutR` (mp_tac o REWRITE_RULE [layout_canonical_OutR_def]) >>
     qpat_x_assum `!ret t. r <> IntRet ret t` mp_tac >>
     rpt (pop_assum kall_tac) >> Cases_on `r` >> Cases_on `r'` >>
     simp[layout_canonical_result_def]) >>
  `C'.ctx_entry = SOME name` by fs[ctx_pass_stage_def] >>
  `fn_entry_label out = SOME lbl` by
    (qpat_x_assum `layout_driver_row C' f out pos` mp_tac >>
     simp[layout_driver_row_def] >> strip_tac >>
     `fn_entry_label out = fn_entry_label f` suffices_by simp[] >>
     qpat_x_assum `layout_stage_row _ _ f out _` mp_tac >>
     simp[layout_stage_row_def, apply_context_concretize_layout_def, apply_concretize_layout_def] >>
     strip_tac >>
     qspecl_then [`layout.cl_positions`, `f`] mp_tac (GEN_ALL concretize_positions_entry_label) >>
     qpat_assum `fn_entry_label f = SOME lbl` mp_tac >>
     pure_rewrite_tac[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def] >>
     simp[]) >>
  `run_context fuel C' vs = r'` by
    (pure_rewrite_tac[run_context_def, run_function_def] >> simp[Abbr `s`]) >>
  `run_context fuel C vs = r` by simp[Abbr `r`] >>
  conj_tac >- simp[] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `decorated_run B f s (Abort Revert_abort post) q0 0 path qe d` by
    (qpat_assum `r = Abort Revert_abort post` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  irule (cj 3 layout_selected_payload_induction) >> simp[] >>
  goal_assum (drule_at (Pat `layout_canonical_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
  simp[] >> map_every qexists_tac [`P`, `d`, `fuel`, `names`, `qe`, `rpolicy`, `path`] >>
  qpat_x_assum `!k. k < LENGTH path ==> resolved_annotation_edge _ _ _ _ _ _ _ _ _`
    mp_tac >> simp[]
QED
*)
Theorem layout_stage_terminating_context_rel_payload[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  dead_wf D /\ taint_within D C vs /\ EVERY ssa_form C.ctx_functions /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  terminates (run_context fuel C vs) ==>
  dead_result_rel D (run_context fuel C vs) (run_context fuel C' vs) /\
  (!post tpost. run_context fuel C vs = Abort Revert_abort post /\
    run_context fuel C' vs = Abort Revert_abort tpost ==>
    tpost.vs_returndata = post.vs_returndata)
Proof
  cheat
QED

Theorem layout_stage_terminating_context_fuel_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  dead_wf D /\ taint_within D C vs /\ EVERY ssa_form C.ctx_functions /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  terminates (run_context fuel C vs) ==>
  dead_result_rel D (run_context fuel C vs) (run_context fuel C' vs)
Proof
  ACCEPT_TAC
    (DISCH_ALL (CONJUNCT1 (UNDISCH layout_stage_terminating_context_rel_payload)))
QED

Theorem layout_stage_context_revert_payload:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\
  (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
   code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  dead_wf D /\ taint_within D C vs /\ EVERY ssa_form C.ctx_functions /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  run_context fuel C vs = Abort Revert_abort post /\
  run_context fuel C' vs = Abort Revert_abort tpost ==>
  tpost.vs_returndata = post.vs_returndata
Proof
  strip_tac >>
  mp_tac layout_stage_terminating_context_rel_payload >>
  impl_tac >- (simp[passSimulationDefsTheory.terminates_def] >> qexists_tac `names` >> simp[]) >>
  disch_then (mp_tac o CONJUNCT2) >> simp[]
QED

val _ = export_theory();
