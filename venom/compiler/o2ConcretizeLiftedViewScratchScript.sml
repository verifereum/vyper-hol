Theory o2ConcretizeLiftedViewScratch
Ancestors
  o1PassContract o2PassContract o1PassLift venomWf venomInst concretizeMemLocDefs dfgDefs
  concretizeAnalysisMetadataSchedule list rich_list

Definition lift_view_def:
  lift_view lift lift_unit view C_tgt fb ob <=>
    view C_tgt fb ob \/ (?g obs. fb = lift g /\ ob = lift_unit obs /\ view C_tgt g obs)
End

Theorem concretize_stage_lift_view:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  concretize_view_mems_kept view C' /\
  C.ctx_entry = SOME name /\
  EVERY (\g. g.fn_eom = NONE) C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ lookup_function name C'.ctx_functions = SOME out /\
  lift = (\g:ir_function. if g.fn_name = name then
           g with fn_bb_eom := out.fn_bb_eom else g) /\
  lift_unit = (\obs:compilation_unit. obs with cu_context :=
    obs.cu_context with ctx_functions := MAP lift obs.cu_context.ctx_functions) /\
  B = C with ctx_functions := MAP lift C.ctx_functions ==>
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (lift_view lift lift_unit view) B C' /\
  concretize_view_mems_kept (lift_view lift lift_unit view) C'
Proof
  strip_tac >>
  qpat_x_assum `B = _` SUBST_ALL_TAC >>
  qpat_x_assum `lift_unit = _` SUBST_ALL_TAC >>
  qpat_x_assum `lift = _` SUBST_ALL_TAC >>
  qabbrev_tac `lift = \g:ir_function. if g.fn_name = name then
     g with fn_bb_eom := out.fn_bb_eom else g` >>
  qabbrev_tac `lift_unit = \obs:compilation_unit. obs with cu_context :=
     obs.cu_context with ctx_functions := MAP lift obs.cu_context.ctx_functions` >>
  qabbrev_tac `B = C with ctx_functions := MAP lift C.ctx_functions` >>
  `!g. (lift g).fn_name = g.fn_name /\ (lift g).fn_blocks = g.fn_blocks` by
    (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `lift`]) >>
  `!xs nm. lookup_function nm (MAP lift xs) = OPTION_MAP lift (lookup_function nm xs)` by
    metis_tac[venomInstTheory.lookup_function_map] >>
  `!U. ctx_fn_names (U with ctx_functions := MAP lift U.ctx_functions) = ctx_fn_names U` by
    simp[venomInstTheory.ctx_fn_names_def, MAP_MAP_o, MAP_EQ_f] >>
  `!g. fn_invoke_targets (lift g) = fn_invoke_targets g` by
    simp[venomFnScheduleRunnerTheory.fn_invoke_targets_def, fcgDefsTheory.fcg_scan_function_def,
         venomInstTheory.fn_insts_def] >>
  `!g. (lift g).fn_mems_used = g.fn_mems_used` by
    (gen_tac >> Cases_on `g.fn_name = name` >> simp[Abbr `lift`]) >>
  reverse conj_tac
  >- (fs[concretize_view_mems_kept_def, lift_view_def] >> rpt strip_tac
      >- (qpat_x_assum `!fn obs nm h. view _ _ _ /\ _ ==> _`
            (drule_all_then ACCEPT_TAC)) >>
      gvs[] >> rename1 `view C' src obs` >>
      rename1 `lookup_function nm C'.ctx_functions = SOME tgt` >>
      `?orig. lookup_function nm obs.cu_context.ctx_functions = SOME orig /\
              orig.fn_name = tgt.fn_name /\ orig.fn_mems_used = tgt.fn_mems_used` by
        (qpat_x_assum `!fn obs nm h. view _ _ _ /\ _ ==> _`
            (qspecl_then [`src`, `obs`, `nm`, `tgt`] mp_tac) >> simp[]) >>
      qexists_tac `lift orig` >> simp[Abbr `lift_unit`]) >>
  qpat_assum `ctx_pass_stage _ _ _ C _`
    (strip_assume_tac o REWRITE_RULE [ctx_pass_stage_def]) >>
  simp[ctx_pass_stage_def, Abbr `B`, LIST_REL_MAP1, combinTheory.o_DEF] >>
  `ALL_DISTINCT (MAP (\g. g.fn_name) C'.ctx_functions)` by
    (`MAP (\g. g.fn_name) C'.ctx_functions = MAP (\g. g.fn_name) C.ctx_functions` by
       (irule o1PassLiftTheory.list_rel_function_names >>
        goal_assum (drule_at Any) >> rpt strip_tac >> metis_tac[fn_pass_step_def]) >>
     fs[o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def,
        venomInstTheory.ctx_fn_names_def]) >>
  irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >>
  Cases >> rename1 `MEM (g,h) _` >> simp[] >> strip_tac >>
  reverse (Cases_on `g.fn_name = name`)
  >- (`lift g = g` by simp[Abbr `lift`] >> metis_tac[lift_view_def]) >>
  `MEM g C.ctx_functions /\ MEM h C'.ctx_functions` by
    metis_tac[LIST_REL_LENGTH, MEM_ZIP_MEM_MAP, pairTheory.FST, pairTheory.SND] >>
  qpat_assum `fn_pass_step _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fn_pass_step_def]) >>
  `h = out` by
    (rfs[] >> metis_tac[venomInstPropsTheory.lookup_function_self, optionTheory.SOME_11]) >>
  rename1 `view C' g obs0` >>
  qabbrev_tac `U = obs0 with cu_context :=
     obs0.cu_context with ctx_functions := MAP lift obs0.cu_context.ctx_functions` >>
  `unit_ir_inst_ids U = unit_ir_inst_ids obs0 /\
   unit_ir_vars U = unit_ir_vars obs0 /\
   unit_ir_labels U = unit_ir_labels obs0` by
    (simp[Abbr `U`, irSupplyTheory.unit_ir_inst_ids_def, irSupplyTheory.unit_ir_vars_def,
          irSupplyTheory.unit_ir_labels_def, MAP_MAP_o] >>
     rpt conj_tac >> AP_TERM_TAC >>
     simp[MAP_EQ_f, irSupplyTheory.fn_ir_inst_ids_def,
          irSupplyTheory.fn_ir_vars_def, irSupplyTheory.fn_ir_labels_def]) >>
  `!s. ir_supply_covers_unit s U = ir_supply_covers_unit s obs0` by
    simp[venomFnScheduleRunnerTheory.ir_supply_covers_unit_def] >>
  `lift_view lift lift_unit view C' (lift g) U` by
    (simp[lift_view_def] >> disj2_tac >> qexistsl [`g`, `obs0`] >>
     simp[Abbr `lift_unit`, Abbr `U`]) >>
  `!nm xs t. lookup_unique_function nm xs = SOME t ==>
     lookup_unique_function nm (MAP lift xs) = SOME (lift t)` by
    (simp[venomFnScheduleRunnerTheory.lookup_unique_function_def,
          rich_listTheory.FILTER_MAP, combinTheory.o_DEF] >>
     rpt gen_tac >> Cases_on `FILTER (\a. a.fn_name = nm) xs` >> simp[] >>
     rename1 `_ = x::ys` >> Cases_on `ys` >> simp[]) >>
  qmatch_asmsub_rename_tac `execute_configured_fn_pass _ _ obs0 supply0 g = SOME out0` >>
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
  qabbrev_tac `V = obs0.cu_context` >>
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
          ml_compute_livesets_def, ml_escaped_allocas_def, dfg_build_function_def, venomInstTheory.fn_insts_def]) >>
  qabbrev_tac `imports = imported_mems_used V g` >>
  `(\a. if context_alloca_size (lift g) imports a = 0 then NONE
         else SOME (context_alloca_size (lift g) imports a)) =
   (\a. if context_alloca_size g imports a = 0 then NONE
         else SOME (context_alloca_size g imports a))` by simp[FUN_EQ_THM] >>
  pop_assum (mk_asm "sizes") >>
  `!k bpr cfg. context_mem_livesets k Vb (lift g) bpr cfg =
                context_mem_livesets k V g bpr cfg` by
    (simp[context_mem_livesets_def, dfg_build_function_def, venomInstTheory.fn_insts_def] >>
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
          alloc_liveset_items_ordered_def, ml_escaped_allocas_def, dfg_build_function_def,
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
  Cases_on `chosen` >> simp[]
QED
