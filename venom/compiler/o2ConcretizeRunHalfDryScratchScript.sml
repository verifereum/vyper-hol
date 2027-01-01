Theory o2ConcretizeRunHalfDryScratch
Ancestors
  o2ConcretizeInputsScratch o2ConcretizeCutScratch o1SafeUptoOf o1SafeUpto
  o1PassContract o2PassContract o2FnRowCheck concretizePtrRow
  concretizeAnalysisMetadataSchedule[qualified] concretizeStageShape
  ptrDiscipline gasEvents venomState venomInst venomPassSchedule list rich_list
  passSimulationDefs frameDecoratedEndpoints frameFiniteJointDecoration
  frameFiniteExecution concretizeLayoutCutSafe gasCount venomExecSemantics
  unitMemInv

Theorem o2_run_half_cut_transfer[local]:
  (m <= n \/ LENGTH vs.vs_gas_readings < n) /\
  o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs /\
  alloca_frontier_upto n C vs ==>
  o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo m C vs /\
  alloca_frontier_upto m C vs
Proof
  strip_tac >>
  `!s. gas_cut m vs s ==> gas_cut n vs s` by
    (simp[gas_cut_def] >> decide_tac) >>
  fs[o1_ptr_safe_upto_of_def, ptr_discipline_upto_of_def,
     taint_within_upto_def, alloca_frontier_upto_def] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

fun close tm = list_mk_forall (free_vars tm, tm);

val g_body = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\
  (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  dead_wf D /\
  EVERY ssa_form C.ctx_functions /\ ctx_inst_ids_distinct C /\
  callee_first names C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\ EVERY fn_defs_reach_uses C.ctx_functions /\
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs /\ alloca_frontier_upto n C vs /\
  n <= LENGTH (gas_events_blocks fuel C fn s) ==>
  ?fuel0 fn'. C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl /\
    !fuel'. fuel0 <= fuel' ==>
      n <= LENGTH (gas_events_blocks fuel' C' fn' s) /\
      TAKE n (gas_events_blocks fuel' C' fn' s) = TAKE n (gas_events_blocks fuel C fn s)``;

val r_body = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  alloca_frontier_upto n C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_upto_of F fn_concretize_ptr_ok lo n C vs /\
  dead_wf D /\ taint_within_upto F D n C vs /\ EVERY ssa_form C.ctx_functions /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  ends_before n vs (run_context fuel C vs) ==>
  dead_result_rel D (run_context fuel C vs) (run_context fuel C' vs) /\
  (!post tpost. run_context fuel C vs = Abort Revert_abort post /\
    run_context fuel C' vs = Abort Revert_abort tpost ==>
    tpost.vs_returndata = post.vs_returndata)``;

val G = close g_body;
val R = close r_body;

Theorem dead_result_rel_revert_arm:
  dead_result_rel D (Abort Revert_abort u) r' ==>
  ?u'. r' = Abort Revert_abort u'
Proof
  Cases_on `r'` >> simp[dead_result_rel_def]
QED

Theorem concretize_cut_runs_agree_from_weak:
  ^G /\ ^R /\ ^(fst (dest_imp (concl (SPEC_ALL concretize_cut_runs_agree)))) ==>
  runs_agree_upto D n C C' vs
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions /\ ctx_inst_ids_distinct C` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `alloca_frontier_upto n C vs` by metis_tac[o2_safe_cut_alloca_frontier] >>
  `EVERY ssa_form C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
   EVERY fn_defs_reach_uses C.ctx_functions` by
    (fs[EVERY_MEM] >> metis_tac[o2_fn_row_36_ssa_facts]) >>
  `EVERY pre_fmp_syntax_ok C.ctx_functions` by
    (fs[EVERY_MEM, o2_fn_row_djmp_inv_def, o2_fn_row_def] >> metis_tac[]) >>
  `concretize_view_mems_kept
     (walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)) C'` by
    (simp[concretizeAnalysisMetadataScheduleTheory.concretize_view_mems_kept_def] >>
     metis_tac[o2_walk_view_mems_kept]) >>
  `o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs` by
    (fs[o2_safe_cut_def, ptr_run_where_def, o1_ptr_safe_upto_of_def,
        ptr_discipline_upto_of_def, EVERY_MEM] >>
     metis_tac[o2_ptr_ok_concretize_clause]) >>
  `reserved_intervals_wf C.ctx_global_reserved` by fs[o2_safe_cut_def] >>
  `?eom. max_live_eom C' = SOME eom` by
    metis_tac[concretize_stage_max_live_eom] >>
  `(!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
   (ctx_has_dalloca C ==> ?eom. max_live_eom C' = SOME eom /\
                               eom <= w2n vs.vs_initial_fmp)` by
    (fs[fmp_variant_room_def] >> metis_tac[]) >>
  `o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
   code_layout_valid vs` by fs[o1_run_state_ok_def] >>
  `EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\ fixed_region_reserved lo C /\
   ptr_discipline_upto_of F fn_concretize_ptr_ok lo n C vs /\
   taint_within_upto F D n C vs` by fs[o1_ptr_safe_upto_of_def] >>
  `!fuel. ends_before n vs (run_context fuel C vs) ==>
     dead_result_rel D (run_context fuel C vs) (run_context fuel C' vs) /\
     (!post tpost. run_context fuel C vs = Abort Revert_abort post /\
       run_context fuel C' vs = Abort Revert_abort tpost ==>
       tpost.vs_returndata = post.vs_returndata)` by
    (gen_tac >> mp_tac (Q.INST [
       `view` |-> `walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)`]
       (SPEC_ALL (ASSUME R))) >> simp[] >> metis_tac[]) >>
  PURE_REWRITE_TAC [runs_agree_upto_def] >> rpt conj_tac
  >- (rpt strip_tac >> first_x_assum (qspec_then `fuel` mp_tac) >> simp[])
  >- (rpt strip_tac >>
      `ends_before n vs (run_context fuel C vs)` by simp[concretizeLayoutCutSafeTheory.ends_before_def] >>
      qpat_assum `!fuel. ends_before n vs (run_context fuel C vs) ==> _`
        (qspec_then `fuel` (fn th => strip_assume_tac
          (MATCH_MP th (ASSUME ``ends_before n vs (run_context fuel C vs)``)))) >>
      qpat_assum `run_context fuel C vs = Abort Revert_abort u` (fn eq =>
        qpat_assum `dead_result_rel D (run_context fuel C vs) _`
          (mp_tac o MATCH_MP dead_result_rel_revert_arm o REWRITE_RULE [eq])) >>
      strip_tac >> goal_assum (drule_at Any) >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `prefix = if n <= LENGTH vs.vs_gas_readings then TAKE n evs else evs` >>
  qabbrev_tac `m = if n <= LENGTH vs.vs_gas_readings then MIN n (LENGTH evs)
                       else LENGTH evs` >>
  `prefix = TAKE m evs` by
    (rw[Abbr `prefix`, Abbr `m`, arithmeticTheory.MIN_DEF] >>
     simp[TAKE_LENGTH_TOO_LONG]) >>
  `m <= LENGTH evs /\ (m <= n \/ LENGTH vs.vs_gas_readings < n)` by
    (simp[Abbr `m`, arithmeticTheory.MIN_DEF] >> decide_tac) >>
  `o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo m C vs /\
   alloca_frontier_upto m C vs` by metis_tac[o2_run_half_cut_transfer] >>
  mp_tac (Q.INST [
    `view` |-> `walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)`,
    `n` |-> `m`,
    `s` |-> `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`]
    (SPEC_ALL (ASSUME G))) >>
  simp[] >> strip_tac >>
  qpat_x_assum `lbl' = lbl` SUBST_ALL_TAC >>
  qpat_x_assum `!fuel'. fuel0 <= fuel' ==> _`
    (qspec_then `fuel0` mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`fuel0`,
    `DROP m (gas_events_blocks fuel0 C' fn'
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))`] >>
  qmatch_goalsub_abbrev_tac `DROP m actual` >>
  `TAKE m actual = TAKE m evs` by simp[Abbr `actual`] >>
  qpat_assum `TAKE m actual = TAKE m evs`
    (fn eq => ONCE_REWRITE_TAC [GSYM eq]) >>
  simp[]
QED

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
