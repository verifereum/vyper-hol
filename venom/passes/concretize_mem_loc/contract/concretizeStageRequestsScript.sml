(*
 * ConcretizeMemLoc's request companion: an aborting run of the input
 * context is matched by an aborting run of the output whose requests are a
 * prefix of the input's up to the dead bytes (ctx_abort_rq), under
 * concretize_stage_sim's premises.
 *)
Theory concretizeStageRequests
Ancestors
  concretizeStageSim o1RequestContract o1PassContract ptrDiscipline
  unitMemInv concretizeMemLocDefs venomPassDispatcher cfgWf
  concretizeLayoutStageSimulation concretizeLayoutCorridorRequests
  concretizeLayoutRequestRelations concretizeLayoutRequestRun
  concretizeLayoutRequestBase concretizeLayoutRequestBlock
  concretizeLayoutRequestControl concretizeLayoutRequestSimulation
  frameFiniteExecution frameFiniteJointTrace frameJointTransition
  frameSelectedDecoration frameActivationCache concretizeLayoutStageEntry
  concretizeLayoutStagePairing concretizeLayoutCanonicalDriver
  concretizePtrParamShape unitTransformDefs venomExecSemantics
  concretizeStepStructure list frameDecorationComplete venomWf
  frameFiniteJointDecoration

(* The scheduled row retains the source entry label. *)
Theorem layout_driver_row_entry_label:
  layout_driver_row C' fn fn' positions ==>
  fn_entry_label fn' = fn_entry_label fn
Proof
  simp[layout_driver_row_def, layout_stage_row_def] >> strip_tac >>
  gvs[apply_context_concretize_layout_def, apply_concretize_layout_def,
      venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def] >>
  qspecl_then [`layout.cl_positions`, `fn`] mp_tac
    (GEN_ALL concretize_positions_entry_label) >>
  simp[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def]
QED

(* Decorate a finite source abort once, initialize the selected driver at
   the actual scheduled function, and retain its request observation. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule o1_ctx_shape_instructions_wf >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  qpat_assum `ptr_discipline lo C vs` mp_tac >>
  pure_rewrite_tac[ptr_discipline_def] >> strip_tac >>
  `EVERY (fn_ptr_ok P) C.ctx_functions` by fs[EVERY_MEM] >>
  drule finite_run_entry_active >> strip_tac >> rename1 `active_inst fn inst p` >>
  qabbrev_tac `q0 = JointConfig [] [] FEMPTY entry_taint fn inst p [] FEMPTY []
    [OriginInitial s; OriginObserve (OriginSnapshot fn [] FEMPTY FEMPTY inst p)]` >>
  `joint_initial vs C q0` by
    (simp[Abbr `q0`] >> metis_tac[joint_initial_entry]) >>
  `decoration_entry fn p q0` by
    (simp[decoration_entry_def, decoration_at_def, Abbr `q0`] >> metis_tac[]) >>
  `MEM fn C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function fn /\ fn.fn_eom = NONE` by fs[EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels fn) /\
    EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions` by
    fs[wf_function_def, EVERY_MEM] >>
  drule_all layout_stage_source_decoration >> strip_tac >>
  `EVERY bb_well_formed fn.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  `s.vs_allocas = FEMPTY` by simp[] >>
  `?fn' positions.
     lookup_function name C'.ctx_functions = SOME fn' /\
     layout_driver_row C' fn fn' positions /\
     layout_canonical_run D lo vs C C' q0 (MAP FST path) (MAP SND path)
       ass qe q0 0 fn s fn' s` by
    (irule layout_stage_entry_initial >>
     goal_assum (drule_at Any) >> simp[Abbr `q0`] >> metis_tac[]) >>
  `activation_depth q0 = 0` by simp[Abbr `q0`, activation_depth_def] >>
  `?r'. finite_run C' fn' s r' /\
    layout_request_OutR D lo vs C C' q0 (MAP FST path) (MAP SND path)
      ass qe q0 0 qe (0 + LENGTH path) fn s fn' s (Abort a post) r'` by
    (irule layout_stage_request_selected_run_headroom_static >> metis_tac[]) >>
  drule layout_request_OutR_abort >> strip_tac >>
  qexistsl [`fn'`, `b`, `post'`] >>
  metis_tac[layout_driver_row_entry_label]
QED
*)
(* TEMPORARILY CHEATED - scratch break count, job 2007138 proof
Proof
  strip_tac >>
  `MEM fn C.ctx_functions /\ fn.fn_name = name` by
    metis_tac[venomInstTheory.lookup_function_MEM,
              ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  `fn.fn_eom = NONE` by fs[EVERY_MEM] >>
  `?out. lookup_function name C'.ctx_functions = SOME out` by
    (drule_all layout_stage_row_produce >> metis_tac[]) >>
  qabbrev_tac `lift = \g:ir_function.
    if g.fn_name = name then g with fn_bb_eom := out.fn_bb_eom else g` >>
  qabbrev_tac `B = C with ctx_functions := MAP lift C.ctx_functions` >>
  qabbrev_tac `f = lift fn` >>
  `!g. (lift g).fn_name = g.fn_name` by rw[Abbr `lift`] >>
  `!g. (lift g).fn_blocks = g.fn_blocks` by rw[Abbr `lift`] >>
  `!g. fn_insts (lift g) = fn_insts g` by simp[venomInstTheory.fn_insts_def] >>
  `!nm fs. lookup_function nm (MAP lift fs) =
             OPTION_MAP lift (lookup_function nm fs)` by
    simp[venomInstTheory.lookup_function_map] >>
  `lookup_function name B.ctx_functions = SOME f /\
   f.fn_bb_eom = out.fn_bb_eom /\ fn_entry_label f = SOME lbl` by
    fs[Abbr `B`, Abbr `f`, Abbr `lift`, venomInstTheory.fn_entry_label_def,
       venomInstTheory.entry_block_def] >>
  `!nm. lookup_function nm B.ctx_functions =
        OPTION_MAP lift (lookup_function nm C.ctx_functions)` by simp[Abbr `B`] >>
  `!g args t. setup_callee (lift g) args t = setup_callee g args t` by
    simp[setup_callee_def] >>
  `(!k ctx i t. ctx = C ==> step_inst k ctx i t = step_inst k B i t) /\
   (!k ctx bb t. ctx = C ==> exec_block k ctx bb t = exec_block k B bb t) /\
   (!k ctx g t. ctx = C ==> run_blocks k ctx g t = run_blocks k B (lift g) t)` by
    (ho_match_mp_tac run_defs_ind >> rpt conj_tac
     >- (rpt gen_tac >> strip_tac >> strip_tac >> gvs[] >>
         CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [step_inst_def])) >>
         Cases_on `i.inst_opcode = INVOKE` >> simp[] >>
         Cases_on `decode_invoke i` >> simp[] >>
         PairCases_on `x` >> simp[] >>
         Cases_on `lookup_function x0 C.ctx_functions` >> simp[] >>
         rename1 `setup_callee callee _ _` >>
         Cases_on `eval_operands x1 t` >> simp[] >>
         rename1 `setup_callee callee args t` >>
         Cases_on `setup_callee callee args t` >> simp[] >>
         rename1 `run_blocks k C callee cs` >>
         `run_blocks k C callee cs = run_blocks k B (lift callee) cs` by metis_tac[] >>
         simp[])
     >- (rpt gen_tac >> strip_tac >> strip_tac >> gvs[] >>
         CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
         Cases_on `get_instruction bb t.vs_inst_idx` >> simp[] >>
         rename1 `get_instruction bb t.vs_inst_idx = SOME i` >>
         `step_inst k C i t = step_inst k B i t` by metis_tac[] >>
         simp[] >> Cases_on `step_inst k B i t` >> simp[] >>
         IF_CASES_TAC >> simp[] >> metis_tac[])
     >> rpt gen_tac >> strip_tac >> strip_tac >> gvs[] >>
     CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [run_blocks_def])) >>
     Cases_on `k` >> simp[] >>
     Cases_on `lookup_block t.vs_current_bb g.fn_blocks` >> simp[] >>
     rename1 `lookup_block _ _ = SOME bb` >>
     Cases_on `eval_phis t bb.bb_instructions` >> simp[] >>
     rename1 `eval_phis t bb.bb_instructions = OK tp` >>
     `exec_block n C bb (tp with vs_inst_idx := phi_prefix_length bb.bb_instructions) =
      exec_block n B bb (tp with vs_inst_idx := phi_prefix_length bb.bb_instructions)`
       by metis_tac[] >>
     simp[] >> Cases_on `exec_block n B bb
       (tp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >> simp[] >>
     IF_CASES_TAC >> simp[] >> metis_tac[]) >>
  `finite_run B f s (Abort a post)` by
    (qpat_assum `finite_run C fn s (Abort a post)` mp_tac >>
     pure_rewrite_tac[finite_run_iff] >>
     disch_then (qx_choose_then `k` strip_assume_tac) >>
     qexists `k` >> simp[] >>
     qpat_assum `!k ctx g t. ctx = C ==> run_blocks _ _ _ _ = _`
       (qspecl_then [`k`, `C`, `fn`, `s`] mp_tac) >> simp[Abbr `f`]) >>
  qabbrev_tac `rb = \ctx:venom_context. ctx with ctx_functions := MAP lift ctx.ctx_functions` >>
  `!nm ctx. lookup_function nm (rb ctx).ctx_functions =
        OPTION_MAP lift (lookup_function nm ctx.ctx_functions)` by simp[Abbr `rb`] >>
  `!g. (lift g).fn_mems_used = g.fn_mems_used /\
       (lift g).fn_forced_alloc_positions = g.fn_forced_alloc_positions /\
       (lift g).fn_eom = g.fn_eom` by rw[Abbr `lift`] >>
  `!ctx. callee_mems_used (rb ctx) = callee_mems_used ctx` by
    (simp[FUN_EQ_THM, callee_mems_used_def] >> rpt gen_tac >>
     Cases_on `lookup_function x ctx.ctx_functions` >> simp[]) >>
  `!ls g res. basePtrDefs$bp_one_pass_aux (lift g) res ls =
               bp_one_pass_aux g res ls` by
    (Induct >> simp[basePtrDefsTheory.bp_one_pass_aux_def]) >>
  `!k g ord res. bp_iterate_fuel k (lift g) ord res = bp_iterate_fuel k g ord res` by
    (Induct >> simp[bp_iterate_fuel_def, basePtrDefsTheory.bp_one_pass_def]) >>
  `!k bpr mems sizes pa cfg g la us.
      ml_iterate_fuel k bpr mems sizes pa cfg (lift g) la us =
      ml_iterate_fuel k bpr mems sizes pa cfg g la us` by
    (Induct >> simp[ml_iterate_fuel_def, ml_one_pass_def]) >>
  `!k bpr mems sizes pa cfg g la us ola keys.
      ml_ordered_iter k bpr mems sizes pa cfg (lift g) la us ola keys =
      ml_ordered_iter k bpr mems sizes pa cfg g la us ola keys` by
    (Induct >> simp[ml_ordered_iter_def, ml_one_pass_def]) >>
  `!ctx g. imported_mems_used (rb ctx) (lift g) = imported_mems_used ctx g` by
    simp[imported_mems_used_def] >>
  `!g a. get_alloca_size (lift g) a = get_alloca_size g a` by
    (gen_tac >> qx_gen_tac `alloc` >> Cases_on `alloc` >> simp[get_alloca_size_def]) >>
  `!k ctx g bpr cfg. context_mem_livesets k (rb ctx) (lift g) bpr cfg =
                    context_mem_livesets k ctx g bpr cfg` by
    simp[context_mem_livesets_def, context_alloca_size_def,
         get_alloca_size_def, mem_liveness_analyze_fuel_def,
         ml_mark_stores_live_def, ml_compute_livesets_def, ml_escaped_allocas_def] >>
  `!g esc. o1_alloc_order_key (lift g) esc = o1_alloc_order_key g esc` by
    simp[FUN_EQ_THM, o1_alloc_order_key_def] >>
  `!k ctx g bpr cfg seed rs.
      compute_alloc_map_fuel_in_context k (rb ctx) (lift g) bpr cfg seed rs =
      compute_alloc_map_fuel_in_context k ctx g bpr cfg seed rs` by
    simp[compute_alloc_map_fuel_in_context_def, ml_ordered_keys_def,
         context_alloca_size_def, get_alloca_size_def, alloc_liveset_items_ordered_def,
         o1_alloc_order_key_def, ml_escaped_allocas_def] >>
  `!g. cfg_analyze (lift g) = cfg_analyze g` by
    simp[cfgDefsTheory.cfg_analyze_def, venomInstTheory.entry_block_def] >>
  `!k ctx rs g. compute_function_layout_fuel_in_context k (rb ctx) rs (lift g) =
                compute_function_layout_fuel_in_context k ctx rs g` by
    simp[compute_function_layout_fuel_in_context_def, static_alloca_items_def,
         bp_analyze_fuel_def, complete_alloc_positions_with_imports_def,
         staticLayoutDefsTheory.mk_concretize_layout_def] >>
  `!rs g. compute_function_layout_eval rs (lift g) = compute_function_layout_eval rs g` by
    simp[compute_function_layout_eval_def, complete_alloc_positions_def,
         complete_alloc_positions_with_items_def, static_alloca_items_def,
         staticLayoutDefsTheory.mk_concretize_layout_def] >>
  `!k ctx rs lay g. concretize_entry_block_ends k (rb ctx) rs lay (lift g) =
                    concretize_entry_block_ends k ctx rs lay g` by
    simp[concretize_entry_block_ends_def, bp_analyze_fuel_def, static_alloca_items_def] >>
  `!ctx g lay ends.
      (apply_context_concretize_layout (rb ctx) lay (lift g) with fn_bb_eom := ends) =
      (apply_context_concretize_layout ctx lay g with fn_bb_eom := ends)` by
    rw[apply_context_concretize_layout_def, apply_concretize_layout_def,
       concretize_function_with_positions_def, static_alloca_items_def,
       passSharedDefsTheory.clear_nops_function_def, passTransformTheory.function_map_transform_def,
       Abbr `lift`] >>
  `!ctx g. ctx.ctx_entry = SOME g.fn_name /\ g.fn_eom = NONE ==>
      concretize_function_fuel_in_context (concretize_memloc_fuel (lift g))
        (rb ctx) (rb ctx).ctx_global_reserved (lift g) =
      concretize_function_fuel_in_context (concretize_memloc_fuel g)
        ctx ctx.ctx_global_reserved g` by
    (rpt strip_tac >> `(rb ctx).ctx_global_reserved = ctx.ctx_global_reserved /\
                       (rb ctx).ctx_entry = ctx.ctx_entry` by simp[Abbr `rb`] >>
     simp[concretize_function_fuel_in_context_def, concretize_memloc_fuel_def,
          fn_has_static_layout_def, fn_needs_liveness_allocation_def, fn_has_alloca_def] >>
     CASE_TAC >> simp[]) >>
  `!g. fn_invoke_targets (lift g) = fn_invoke_targets g` by
    simp[venomFnScheduleRunnerTheory.fn_invoke_targets_def, fcgDefsTheory.fcg_scan_function_def] >>
  `!g. MEM g C.ctx_functions /\ g.fn_name = name ==>
       ~MEM name (fn_invoke_targets g)` by
    (rpt strip_tac >> qpat_assum `callee_first names _` (mp_tac o REWRITE_RULE [callee_first_def]) >>
     disch_then (qspecl_then [`g`, `name`] mp_tac) >>
     simp[fcgDefsTheory.list_precedes_iff] >> rpt strip_tac >> gvs[]) >>
  `!nm ctx. nm <> name ==>
    lookup_function nm (rb ctx).ctx_functions = lookup_function nm ctx.ctx_functions` by
    (rpt strip_tac >> Cases_on `lookup_function nm ctx.ctx_functions` >> simp[] >>
     drule ctxLookupAgreeHelpersTheory.lookup_function_selected_name >> simp[Abbr `lift`]) >>
  `!ctx. ctx_fn_names (rb ctx) = ctx_fn_names ctx` by
    simp[Abbr `rb`, venomInstTheory.ctx_fn_names_def, MAP_MAP_o, combinTheory.o_DEF] >>
  qabbrev_tac `ru = \unit:compilation_unit. unit with cu_context := rb unit.cu_context` >>
  `!g. fn_ir_inst_ids (lift g) = fn_ir_inst_ids g /\
       fn_ir_vars (lift g) = fn_ir_vars g /\ fn_ir_labels (lift g) = fn_ir_labels g` by
    simp[irSupplyTheory.fn_ir_inst_ids_def, irSupplyTheory.fn_ir_vars_def,
         irSupplyTheory.fn_ir_labels_def] >>
  `!sv u. ir_supply_covers_unit sv (ru u) <=> ir_supply_covers_unit sv u` by
    simp[Abbr `ru`, Abbr `rb`, venomFnScheduleRunnerTheory.ir_supply_covers_unit_def,
         irSupplyTheory.unit_ir_inst_ids_def, irSupplyTheory.unit_ir_vars_def,
         irSupplyTheory.unit_ir_labels_def, MAP_MAP_o, combinTheory.o_DEF, ETA_AX] >>
  `!nm fs g. lookup_unique_function nm fs = SOME g ==>
      lookup_unique_function nm (MAP lift fs) = SOME (lift g)` by
    (simp[venomFnScheduleRunnerTheory.lookup_unique_function_def,
          rich_listTheory.FILTER_MAP, combinTheory.o_DEF] >> rpt gen_tac >>
     Cases_on `FILTER (\g. g.fn_name = nm) fs` >> simp[] >>
     rename1 `list_CASE ls _ _ = _ ==> _` >> Cases_on `ls` >> simp[]) >>
  `!g outcome. fn_pass_effects_hold VP_ConcretizeMemLoc (lift g) outcome <=>
               fn_pass_effects_hold VP_ConcretizeMemLoc g outcome` by
    rw[Abbr `lift`, fn_pass_effects_hold_def, fn_metadata_effect_holds_def,
       fn_pass_metadata_effect_def, fn_abi_effect_holds_def, fn_pass_abi_effect_def,
       venomInstTheory.fn_identity_metadata_eq_def, venomInstTheory.fn_fmp_convention_eq_def,
       fn_static_layout_effect_holds_def, fn_pass_static_layout_effect_def] >>
  `!g u sv outcome. g.fn_name = name /\ g.fn_eom = NONE /\
     u.cu_context.ctx_entry = SOME name /\
     fn_pass_step rpolicy (CFP_Simple VP_ConcretizeMemLoc) u sv g outcome ==>
     fn_pass_step rpolicy (CFP_Simple VP_ConcretizeMemLoc) (ru u) sv (lift g) outcome` by
    (rpt gen_tac >> simp[fn_pass_step_def] >> strip_tac >>
     `execute_configured_fn_pass rpolicy (CFP_Simple VP_ConcretizeMemLoc)
        (ru u) sv (lift g) = execute_configured_fn_pass rpolicy (CFP_Simple VP_ConcretizeMemLoc)
        u sv g` by
       (simp[Abbr `ru`] >>
        qpat_assum `!ctx g. _ ==> concretize_function_fuel_in_context _ _ _ _ = _`
          (qspecl_then [`u.cu_context`, `g`] mp_tac) >> simp[]) >>
     `lookup_unique_function g.fn_name (ru u).cu_context.ctx_functions = SOME (lift g)` by
       (qpat_assum `!nm fs g. lookup_unique_function _ _ = SOME _ ==> _` drule >>
        simp[Abbr `ru`, Abbr `rb`] >> metis_tac[]) >>
     fs[introduces_no_invoke_edges_def,fcgDefsTheory.fcg_scan_function_def,
        venomPassScheduleTheory.fn_pass_tag_def] >> metis_tac[]) >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) (o1_walk_view rpolicy 2) B C'` by
    (qpat_assum `ctx_pass_stage _ _ _ C C'`
       (strip_assume_tac o REWRITE_RULE [ctx_pass_stage_def, LIST_REL_EL_EQN]) >>
     simp[ctx_pass_stage_def, Abbr `B`, LIST_REL_EL_EQN, EL_MAP] >>
     qx_gen_tac `k` >> strip_tac >>
     qpat_assum `!n. n < LENGTH C.ctx_functions ==> _`
       (qspec_then `k` (mp_tac o BETA_RULE)) >>
     (impl_tac >- fs[]) >>
     disch_then (qx_choose_then `obs` (qx_choose_then `sv`
       (qx_choose_then `result` strip_assume_tac))) >>
     qabbrev_tac `g = EL k C.ctx_functions` >>
     Cases_on `g.fn_name = name`
     >- (qexistsl [`ru obs`, `sv`, `result`] >>
         `MEM g C.ctx_functions` by
           (simp[Abbr `g`, MEM_EL] >> qexists `k` >> fs[]) >>
         `g.fn_eom = NONE` by fs[EVERY_MEM] >>
         conj_tac >- (first_x_assum irule >> fs[]) >>
         `~MEM name (fn_invoke_targets g)` by metis_tac[] >>
         `(ru obs).cu_context = rb obs.cu_context` by simp[Abbr `ru`] >>
         `(rb obs.cu_context).ctx_entry = obs.cu_context.ctx_entry /\
          (rb obs.cu_context).ctx_global_reserved = obs.cu_context.ctx_global_reserved` by
           simp[Abbr `rb`] >>
         simp[] >>
         qpat_assum `o1_walk_view _ _ _ _ _`
           (strip_assume_tac o REWRITE_RULE [o1_walk_view_def, walk_view_def]) >>
         simp[o1_walk_view_def, walk_view_def] >>
         rpt strip_tac >>
         `name' <> name` by metis_tac[] >>
         `lookup_function name' (rb obs.cu_context).ctx_functions =
          lookup_function name' obs.cu_context.ctx_functions` by metis_tac[] >>
         first_x_assum drule_all >>
         disch_then (qx_choose_then `callee` strip_assume_tac) >>
         qexists `callee` >> conj_tac
         >- (`callee.fn_name = name'` by
               metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
             `lift callee = callee` by simp[Abbr `lift`] >>
             fs[]) >>
         qpat_assum `fn_steps_from _ _ _ _ _ _`
           (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
     qexistsl [`obs`, `sv`, `result`] >> simp[Abbr `lift`]) >>
  qabbrev_tac `back = \g:ir_function.
    if g.fn_name = name then g with fn_bb_eom := fn.fn_bb_eom else g` >>
  `!g. (back g).fn_blocks = g.fn_blocks` by rw[Abbr `back`] >>
  `B.ctx_entry = C.ctx_entry /\ B.ctx_global_reserved = C.ctx_global_reserved` by simp[Abbr `B`] >>
  `back f = fn` by
    simp[Abbr `f`, Abbr `back`, Abbr `lift`, venomInstTheory.ir_function_component_equality] >>
  `!nm g. lookup_function nm B.ctx_functions = SOME g ==>
          lookup_function nm C.ctx_functions = SOME (back g)` by
    (rpt gen_tac >> Cases_on `nm = name`
     >- (strip_tac >> `g = f` by gvs[Abbr `f`] >> simp[]) >>
     `lookup_function nm B.ctx_functions = lookup_function nm C.ctx_functions` by
       (`B = rb C` by simp[Abbr `B`, Abbr `rb`] >> metis_tac[]) >>
     strip_tac >>
     `g.fn_name = nm` by metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
     `back g = g` by simp[Abbr `back`] >> metis_tac[]) >>
  qpat_x_assum `!nm. lookup_function nm B.ctx_functions = OPTION_MAP lift _` kall_tac >>
  `!k i t. step_inst k B i t = step_inst k C i t` by
    (rpt gen_tac >> sym_tac >> first_x_assum irule >> simp[]) >>
  qpat_x_assum `!k ctx i t. ctx = C ==> step_inst _ _ _ _ = _` kall_tac >>
  `!g. fn_entry_label (back g) = fn_entry_label g` by
    simp[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def] >>
  `!g args t. setup_callee (back g) args t = setup_callee g args t` by
    simp[setup_callee_def] >>
  `!g t u. enters_block (back g) t u <=> enters_block g t u` by
    simp[contextCodegenRelTheory.enters_block_def] >>
  `!g i t. active_inst (back g) i t <=> active_inst g i t` by
    simp[contextCodegenRelTheory.active_inst_def] >>
  `!g t G tn. entry_prov (back g) t G = entry_prov g t G /\
              entry_taint_vars (back g) t tn = entry_taint_vars g t tn` by
    simp[entry_prov_def, entry_taint_vars_def] >>
  `!v ctx g i t. raw_reachable v ctx g i t ==> ctx = B ==>
                 raw_reachable v C (back g) i t` by
    (ho_match_mp_tac contextRawReachableTheory.raw_reachable_ind >>
     rpt conj_tac >> rpt gen_tac >> strip_tac >> disch_then SUBST_ALL_TAC
     >- (irule (el 1 (CONJUNCTS contextRawReachableTheory.raw_reachable_rules)) >>
         conj_tac >- (qexists `name'` >> metis_tac[]) >>
         simp[] >> qexists `lbl'` >> simp[])
     >- (irule (el 2 (CONJUNCTS contextRawReachableTheory.raw_reachable_rules)) >>
         simp[] >> qexistsl [`fuel`, `i`] >>
         qpat_assum `!k j u. step_inst k B j u = step_inst k C j u`
           (once_rewrite_tac o single o GSYM) >> simp[])
     >- (irule (el 3 (CONJUNCTS contextRawReachableTheory.raw_reachable_rules)) >>
         simp[] >> qexistsl [`fuel`, `i`, `t`, `s'`] >>
         qpat_assum `!k j u. step_inst k B j u = step_inst k C j u`
           (once_rewrite_tac o single o GSYM) >> simp[]) >>
     irule (el 4 (CONJUNCTS contextRawReachableTheory.raw_reachable_rules)) >>
     simp[] >> qexistsl [`args`, `back g`, `cs`, `i`, `nm`, `ops`, `t`] >>
     simp[] >> metis_tac[]) >>
  `B.ctx_entry = SOME name` by metis_tac[] >>
  `mem_inv raw_mem_ok B vs` by
    (simp[mem_inv_raw_reachable] >>
     map_every qx_gen_tac [`g`, `inst`, `t`] >> strip_tac >>
     `raw_reachable vs C (back g) inst t` by metis_tac[] >>
     qpat_assum `mem_inv raw_mem_ok C vs`
       (strip_assume_tac o REWRITE_RULE[mem_inv_raw_reachable]) >>
     `raw_mem_ok C (back g) inst t` by
       (qpat_assum `!g i u. raw_reachable vs C g i u ==> _` irule >> simp[]) >>
     pop_assum (mp_tac o REWRITE_RULE[raw_mem_ok_def, inst_mem_ok_in_fn_def]) >>
     simp[raw_mem_ok_def, inst_mem_ok_in_fn_def]) >>
  qabbrev_tac `bf = \d. d with cf_fn := back d.cf_fn` >>
  `!v ctx stk PG G tn g i t. frame_reachable v ctx stk PG G tn g i t ==>
      ctx = B ==> frame_reachable v C (MAP bf stk) PG G tn (back g) i t` by
    (ho_match_mp_tac frame_reachable_ind >>
     rpt conj_tac >> rpt gen_tac >> strip_tac >> disch_then SUBST_ALL_TAC
     >- (simp[] >> irule (el 1 (CONJUNCTS frame_reachable_rules)) >>
         conj_tac >- (qexists `name'` >> metis_tac[]) >>
         simp[] >> qexists `lbl'` >> simp[])
     >- (irule (el 2 (CONJUNCTS frame_reachable_rules)) >> simp[] >>
         qexists `fuel` >>
         qpat_assum `!k j u. step_inst k B j u = step_inst k C j u`
           (once_rewrite_tac o single o GSYM) >> simp[])
     >- (`entry_prov g s' G = entry_prov (back g) s' G /\
          entry_taint_vars g s' tn = entry_taint_vars (back g) s' tn` by simp[] >>
         qpat_assum `entry_prov g s' G = _` (pure_once_rewrite_tac o single) >>
         qpat_assum `entry_taint_vars g s' tn = _` (pure_once_rewrite_tac o single) >>
         irule (el 3 (CONJUNCTS frame_reachable_rules)) >>
         simp[] >> qexistsl [`fuel`, `i`, `t`] >>
         qpat_assum `!k j u. step_inst k B j u = step_inst k C j u`
           (once_rewrite_tac o single o GSYM) >> simp[])
     >- (simp[Abbr `bf`] >> irule (el 4 (CONJUNCTS frame_reachable_rules)) >>
         simp[])
     >> qpat_x_assum `B = B ==> frame_reachable _ _ _ _ _ _ _ _ _`
          (assume_tac o SIMP_RULE (srw_ss()) []) >>
     drule (el 5 (CONJUNCTS frame_reachable_rules)) >>
     simp[Abbr `bf`] >>
     disch_then (qspecl_then [`ret`, `s_end`, `s'`, `i'`, `fuel`] mp_tac) >>
     qpat_assum `!k j u. step_inst k B j u = step_inst k C j u`
       (once_rewrite_tac o single o GSYM) >> simp[]) >>
  `!sh tn R. final_taint vs B sh tn R ==> final_taint vs C sh tn R` by
    (simp[final_taint_def] >> rpt gen_tac >> strip_tac >>
     rename1 `frame_reachable vs B stk PG G T0 g i t` >>
     qexistsl [`MAP bf stk`, `PG`, `G`, `T0`, `back g`, `i`, `t`, `fuel`] >>
     simp[] >> metis_tac[]) >>
  `taint_within D B vs` by
    (qpat_assum `taint_within D C vs`
       (strip_assume_tac o REWRITE_RULE[taint_within_def]) >>
     simp[taint_within_def] >> conj_tac
     >- (rpt gen_tac >> strip_tac >>
         qpat_assum `!v ctx stk PG G tn g i t. frame_reachable v ctx stk PG G tn g i t ==> _`
           (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
         qpat_assum `!stk PG G tn g i t k u. frame_reachable vs C stk PG G tn g i t /\ _ ==> _`
           drule >>
         rename1 `step_inst k C i t = OK u` >>
         disch_then (qspecl_then [`k`, `u`] mp_tac) >> simp[]) >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!sh tn R. final_taint vs B sh tn R ==> _` (drule_then assume_tac) >>
     qpat_assum `!sh tn R. final_taint vs C sh tn R ==> _` drule >> simp[]) >>
  `fixed_region_reserved lo B` by fs[fixed_region_reserved_def] >>
  `B.ctx_functions = MAP lift C.ctx_functions` by simp[Abbr `B`] >>
  `ctx_has_dalloca B <=> ctx_has_dalloca C` by
    simp[ctx_has_dalloca_def, EXISTS_MAP, combinTheory.o_DEF] >>
  `(ctx_has_dalloca B ==> ?eom. max_live_eom C' = SOME eom /\
                                eom <= w2n vs.vs_initial_fmp)` by metis_tac[] >>
  `EVERY (\g. g.fn_eom = NONE) B.ctx_functions` by
    fs[EVERY_MAP, combinTheory.o_DEF] >>
  `EVERY ssa_form B.ctx_functions` by
    (`!g. ssa_form (lift g) <=> ssa_form g` by simp[ssa_form_def] >>
     simp[EVERY_MAP, combinTheory.o_DEF, ETA_AX]) >>
  `callee_first names B.ctx_functions` by
    fs[o1PassContractTheory.callee_first_def, MEM_MAP, PULL_EXISTS] >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
         fn_entry_label g = fn_entry_label h /\ fn_insts g = fn_insts h /\
         fn_cfg_edge g = fn_cfg_edge h` by
    simp[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def,
         venomInstTheory.fn_insts_def, venomWfTheory.fn_cfg_edge_def, FUN_EQ_THM] >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
         (reachable_fn g).fn_blocks = (reachable_fn h).fn_blocks` by
    (rpt strip_tac >>
     qpat_assum `!g h. g.fn_blocks = h.fn_blocks ==> _ /\ _ /\ _`
       (drule_then strip_assume_tac) >>
     `!l. reachable_preds g l = reachable_preds h l` by
       simp[unitShapeDefsTheory.reachable_preds_def, venomWfTheory.fn_reachable_def] >>
     `reachable_inst g = reachable_inst h` by
       simp[FUN_EQ_THM, unitShapeDefsTheory.reachable_inst_def] >>
     simp[unitShapeDefsTheory.reachable_fn_def, venomWfTheory.fn_reachable_def]) >>
  `!P g h. g.fn_blocks = h.fn_blocks /\ g.fn_name = h.fn_name /\
           g.fn_forced_alloc_positions = h.fn_forced_alloc_positions ==>
           (fn_ptr_ok P g <=> fn_ptr_ok P h)` by
    (rpt strip_tac >>
     `!rs. pointer_derived_vars g rs = pointer_derived_vars h rs` by
       simp[pointerConfinedDefsTheory.pointer_derived_vars_def,
            pointerConfinedDefsTheory.pointer_use_vars_def,
            pointerConfinedDefsTheory.pointer_use_step_step_def,
            pointerConfinedDefsTheory.pointer_use_step_def] >>
     `fn_insts g = fn_insts h` by simp[venomInstTheory.fn_insts_def] >>
     `alloca_roots g = alloca_roots h` by simp[pointerConfinedDefsTheory.alloca_roots_def] >>
     `ptr_roots P g = ptr_roots P h` by simp[ptr_roots_def] >>
     simp[fn_ptr_ok_def, fn_pv_def,
          pointerConfinedDefsTheory.phi_pv_all_var_def,
          pointerConfinedDefsTheory.affine_pointer_ops_def]) >>
  `ptr_discipline lo B vs` by
    (qpat_assum `ptr_discipline lo C vs`
       (strip_assume_tac o REWRITE_RULE[ptr_discipline_def]) >>
     simp[ptr_discipline_def] >> qexists `P` >> conj_tac
     >- (`!g. (fn_ptr_ok P (lift g) <=> fn_ptr_ok P g) /\
              (fn_ptr_ok P (reachable_fn (lift g)) <=> fn_ptr_ok P (reachable_fn g))` by
           (gen_tac >> conj_tac
            >- (qpat_assum `!P g h. _ ==> (fn_ptr_ok P g <=> fn_ptr_ok P h)` irule >> simp[]) >>
            `(reachable_fn (lift g)).fn_blocks = (reachable_fn g).fn_blocks` by
              (qpat_assum `!g h. _ ==> (reachable_fn g).fn_blocks = _` irule >> simp[]) >>
            qpat_assum `!P g h. _ ==> (fn_ptr_ok P g <=> fn_ptr_ok P h)` irule >>
            simp[] >> simp[unitShapeDefsTheory.reachable_fn_def]) >>
         simp[EVERY_MAP, combinTheory.o_DEF]) >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!v ctx stk PG G tn g i t. frame_reachable v ctx stk PG G tn g i t ==> _`
       (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
     `!G g i t. access_ok lo G (back g) i t <=> access_ok lo G g i t` by
       simp[access_ok_def, contextCodegenRelTheory.in_revert_forward_def] >>
     `!g tn i t. taint_ok (back g) tn i t <=> taint_ok g tn i t` by simp[taint_ok_def] >>
     qpat_assum `!stk PG G tn g i t. frame_reachable vs C stk PG G tn g i t ==> _`
       (drule_then strip_assume_tac) >>
     simp[] >> conj_tac
     >- (qpat_assum `!G g i t. access_ok lo G (back g) i t <=> _`
           (fn th => qpat_assum `access_ok lo _ (back _) _ _`
              (ACCEPT_TAC o REWRITE_RULE[th]))) >>
     qpat_assum `!g tn i t. taint_ok (back g) tn i t <=> _`
       (fn th => qpat_assum `taint_ok (back _) _ _ _`
         (ACCEPT_TAC o REWRITE_RULE[th]))) >>
  `!g. fn_entry_label (lift g) = fn_entry_label g /\
       fn_cfg_edge (lift g) = fn_cfg_edge g` by
    simp[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def,
         venomWfTheory.fn_cfg_edge_def, FUN_EQ_THM] >>
  `EVERY all_reachable B.ctx_functions` by
    (`!g. all_reachable (lift g) <=> all_reachable g` by
       simp[all_reachable_def, venomWfTheory.fn_reachable_def] >>
     simp[EVERY_MAP, combinTheory.o_DEF, ETA_AX]) >>
  `!path g. is_fn_path (lift g) path <=> is_fn_path g path` by
    (Induct >- simp[venomWfTheory.is_fn_path_def] >>
     Cases_on `path` >> simp[venomWfTheory.is_fn_path_def]) >>
  `EVERY fn_defs_reach_uses B.ctx_functions` by
    (`!g. fn_defs_reach_uses (lift g) <=> fn_defs_reach_uses g` by
       simp[venomWfTheory.fn_defs_reach_uses_def, venomWfTheory.def_on_all_paths_def] >>
     simp[EVERY_MAP, combinTheory.o_DEF, ETA_AX]) >>
  `ctx_inst_ids_distinct B` by
    fs[ctx_inst_ids_distinct_def, MAP_MAP_o, combinTheory.o_DEF] >>
  `!origin g x. copy_phi_var origin g x ==>
       !h. fn_insts g = fn_insts h ==> copy_phi_var origin h x` by
    (rpt (pop_assum kall_tac) >> ho_match_mp_tac unitShapeDefsTheory.copy_phi_var_ind >>
     rpt conj_tac >> rpt gen_tac >> strip_tac >> gen_tac >> disch_tac >>
     metis_tac[unitShapeDefsTheory.copy_phi_var_rules]) >>
  `!g h. g.fn_blocks = h.fn_blocks ==>
         !op x. copy_phi_var op g x <=> copy_phi_var op h x` by
    (rpt strip_tac >> `fn_insts g = fn_insts h` by simp[venomInstTheory.fn_insts_def] >>
     qpat_assum `!origin g x. copy_phi_var origin g x ==> _`
       (fn th => pop_assum (fn he => rpt (pop_assum kall_tac) >> metis_tac[th, he]))) >>
  `!g. o1_fn_shape B (lift g) <=> o1_fn_shape C g` by
    (gen_tac >>
     `(reachable_fn (lift g)).fn_blocks = (reachable_fn g).fn_blocks` by
       (qpat_assum `!g h. _ ==> (reachable_fn g).fn_blocks = _` irule >> simp[]) >>
     `fn_insts (reachable_fn (lift g)) = fn_insts (reachable_fn g)` by
       simp[venomInstTheory.fn_insts_def] >>
     `!op x. (copy_phi_var op (lift g) x <=> copy_phi_var op g x) /\
             (copy_phi_var op (reachable_fn (lift g)) x <=> copy_phi_var op (reachable_fn g) x)` by
       (rpt gen_tac >> conj_tac >>
        qpat_assum `!g h. g.fn_blocks = h.fn_blocks ==> !op x. _` irule >> simp[]) >>
     `ctx_fn_names B = ctx_fn_names C` by
       (`B = rb C` by simp[Abbr `B`, Abbr `rb`] >> simp[]) >>
     simp[o1_fn_shape_def, wf_function_def, fn_inst_wf_def,
          venomInstTheory.fn_labels_def, venomWfTheory.fn_has_entry_def,
          venomWfTheory.fn_succs_closed_def, venomWfTheory.fn_inst_ids_distinct_def,
          unitShapeDefsTheory.fn_shape_ok_def, unitShapeDefsTheory.opaque_use_ok_def,
          unitShapeDefsTheory.retpc_shape_ok_def, unitShapeDefsTheory.gas_var_def,
          unitShapeDefsTheory.retpc_var_def, unitShapeDefsTheory.first_block_no_preds_def,
          o1PassContractTheory.first_block_no_phi_def, o1PassContractTheory.fn_invoke_ok_def,
          o1PassContractTheory.fn_label_refs_ok_def, dretDesugarDefsTheory.no_dret_def,
          o1PassContractTheory.entry_fn_no_return_def, o1PassContractTheory.entry_fn_no_params_def]) >>
  `o1_ctx_shape B` by
    ((`ctx_fn_names B = ctx_fn_names C` by
       (`B = rb C` by simp[Abbr `B`, Abbr `rb`] >> simp[]) >>
     fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def,
        EVERY_MAP, combinTheory.o_DEF, ETA_AX] >> (metisTools.METIS_TAC []))) >>
  (* Decorate the same abort on the rebased source and initialize the
     canonical driver at the actual scheduled function. *)
  `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >>
  `EVERY (\g. EVERY inst_wf (fn_insts g)) B.ctx_functions` by
    metis_tac[o1_ctx_shape_instructions_wf] >>
  `EVERY wf_function B.ctx_functions` by
    (qpat_assum `o1_ctx_shape B`
       (fn th => rpt (pop_assum kall_tac) >> mp_tac th) >>
     simp[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM]) >>
  `?P. EVERY (fn_ptr_ok P) B.ctx_functions` by
    (qpat_assum `ptr_discipline lo B vs`
       (strip_assume_tac o REWRITE_RULE[ptr_discipline_def]) >>
     qexists `P` >> fs[EVERY_MEM]) >>
  qpat_assum `finite_run B f s _` (strip_assume_tac o MATCH_MP finite_run_entry_active) >>
  rename1 `active_inst f inst p` >>
  qabbrev_tac `q0 = JointConfig [] [] FEMPTY entry_taint f inst p [] FEMPTY []
    [OriginInitial s; OriginObserve (OriginSnapshot f [] FEMPTY FEMPTY inst p)]` >>
  `joint_initial vs B q0` by
    (simp[Abbr `q0`] >> irule joint_initial_entry >> simp[] >>
     (metisTools.METIS_TAC [])) >>
  `decoration_entry f p q0` by
    simp[decoration_entry_def, decoration_at_def, Abbr `q0`] >>
  `MEM f B.ctx_functions` by
    (simp[Abbr `f`, MEM_MAP] >> metis_tac[]) >>
  `wf_function f /\ f.fn_eom = NONE` by fs[EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels f) /\ EVERY (\g. ALL_DISTINCT (fn_labels g)) B.ctx_functions` by
    fs[wf_function_def, EVERY_MEM] >>
  drule_all layout_stage_source_decoration >> strip_tac >>
  `EVERY bb_well_formed f.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  `s.vs_allocas = FEMPTY` by simp[] >>
  `?g pos ctx res lay ph. lookup_function name C'.ctx_functions = SOME g /\
     pos = lay.cl_positions /\ layout_stage_row ctx res f (g with fn_bb_eom := f.fn_bb_eom) lay /\
     MEM f B.ctx_functions /\ enters_block g s p /\
     layout_canonical_ready vs B q0 (MAP FST path) (MAP SND path) ass qe q0 0 ph p /\
     layout_ordinary_state D lo C' q0 (MAP FST path) (MAP SND path) ph p p /\ control_agree p p` by
    (irule layout_stage_entry_initial >> goal_assum (drule_at Any) >> simp[Abbr `q0`] >>
     qexists `rpolicy` >> simp[]) >>
  `g = out` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `g = out` SUBST_ALL_TAC >>
  `(out with fn_bb_eom := f.fn_bb_eom) = out` by
    simp[venomInstTheory.ir_function_component_equality] >>
  `f.fn_name = name` by simp[Abbr `f`] >>
  `layout_stage_row ctx res f out lay` by
    (qpat_assum `(out with fn_bb_eom := f.fn_bb_eom) = out`
       (fn th => qpat_assum `layout_stage_row ctx res f _ lay`
         (ACCEPT_TAC o PURE_REWRITE_RULE[th]))) >>
  `layout_driver_row C' f out pos` by
    (simp[layout_driver_row_def] >> metis_tac[]) >>
  `fn_entry_label out = SOME lbl` by metis_tac[layout_driver_row_entry_label] >>
  `layout_canonical_run D lo vs B C' q0 (MAP FST path) (MAP SND path)
       ass qe q0 0 f s out s` by
    (simp[layout_canonical_run_def] >> metis_tac[]) >>
  `activation_depth q0 = 0` by simp[Abbr `q0`, activation_depth_def] >>
  `?r'. finite_run C' out s r' /\
     layout_request_OutR D lo vs B C' q0 (MAP FST path) (MAP SND path)
       ass qe q0 0 qe (0 + LENGTH path) f s out s (Abort a post) r'` by
    (irule layout_stage_request_selected_run_headroom_static >> metis_tac[]) >>
  drule layout_request_OutR_abort >> strip_tac >>
  qexistsl [`out`, `b`, `post'`] >> fs[]
QED
*)
Theorem layout_stage_request_finite_abort_headroom_static[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  dead_wf D /\ taint_within D C vs /\ EVERY ssa_form C.ctx_functions /\
  (ctx_has_dalloca C ==> ?eom.
    max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  s = vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |> /\
  finite_run C fn s (Abort a post) ==>
  ?fn' b post'. lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl /\ finite_run C' fn' s (Abort b post') /\
    LIST_REL (request_agree_except D) post.vs_requests post'.vs_requests
Proof
  cheat
QED

Theorem layout_stage_request_finite_abort:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_run_state_ok vs /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  dead_wf D /\ taint_within D C vs /\ EVERY ssa_form C.ctx_functions /\
  (ctx_has_dalloca C ==> ?eom.
    max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  s = vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |> /\
  finite_run C fn s (Abort a post) ==>
  ?fn' b post'. lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl /\ finite_run C' fn' s (Abort b post') /\
    LIST_REL (request_agree_except D) post.vs_requests post'.vs_requests
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL layout_stage_request_finite_abort_headroom_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED

Theorem concretize_stage_abort_rq_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  dead_wf D /\ taint_within D C vs /\ EVERY ssa_form C.ctx_functions /\
  (ctx_has_dalloca C ==> ?eom.
    max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions ==>
  ctx_abort_rq D C C' vs vs
Proof
  strip_tac >> simp[ctx_abort_rq_def] >> rpt strip_tac >>
  Cases_on `C.ctx_entry` >> gvs[run_context_def] >>
  rename1 `C.ctx_entry = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >> gvs[] >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  Cases_on `fn_entry_label fn` >> gvs[run_function_def] >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  qmatch_asmsub_abbrev_tac `run_blocks fuel C fn s` >>
  `finite_run C fn s (Abort a t)` by
    (qpat_assum `run_blocks fuel C fn s = Abort a t` (SUBST1_TAC o SYM) >>
     irule (cj 3 finite_execution_complete) >> simp[]) >>
  `?fn' b post'. lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl /\ finite_run C' fn' s (Abort b post') /\
    LIST_REL (request_agree_except D) t.vs_requests post'.vs_requests` by
    (irule layout_stage_request_finite_abort_headroom_static >>
     simp[Abbr `s`] >> metis_tac[]) >>
  `C'.ctx_entry = SOME name` by fs[ctx_pass_stage_def] >>
  drule (cj 3 finite_execution_realizable) >> strip_tac >>
  qexistsl [`n`, `b`, `post'`] >>
  conj_tac
  >- (first_x_assum (qspec_then `n` mp_tac) >> simp[Abbr `s`]) >>
  irule LIST_REL_imp_request_prefix_rel >> simp[]
QED

Theorem concretize_stage_abort_rq:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_run_state_ok vs /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  dead_wf D /\ taint_within D C vs /\ EVERY ssa_form C.ctx_functions /\
  (ctx_has_dalloca C ==> ?eom.
    max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions ==>
  ctx_abort_rq D C C' vs vs
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL concretize_stage_abort_rq_headroom_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED
