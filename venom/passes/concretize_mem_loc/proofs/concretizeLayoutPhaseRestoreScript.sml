Theory concretizeLayoutPhaseRestore
Ancestors concretizePtrRow o2PassContract[qualified]
  ptrSafeRun[qualified] concretizeLayoutPhaseSuccess concretizeLayoutPhaseOrigin
  concretizeLayoutCutSafe concretizeLayoutSupplement concretizeLayoutReaderContext
  concretizeLayoutPositions o1ScheduleDecomp o1SafeUpto
  concretizePtrRestoreOwnership fmpRestoreEraseProps fmpRestoreRuntime ptrDiscipline
  frameRelocationEnvironment frameRelocationCleanOperands frameRelocationAllocationSteps
  frameRelocationLocal
  frameRelocationBinding frameRelocationTaintOrder frameRelocationDemand frameRelocationCopyTaint
  frameRelocationGuardedValues frameRelocationGhostCopy frameJointDemand frameAllocationOwnership
  frameJointTaint frameJointTrace frameJointTransition frameOriginHistory frameOriginReachable
  frameResolvedTrace frameResolvedOrigins frameOriginUpdates venomState venomExecSemantics
  venomInst o1PassContract memLocDefs codegenRel finite_map list pred_set

Theorem layout_resolved_restore_mark[local]:
  origin_frame_reachable vs0 C stk PG G tn fn i s oms om /\
  resolved_frame_ok dyn birth s.vs_allocas PG G om rp rv ids frames /\
  FILTER (\d. MEM v d.inst_outputs) (fn_insts fn) = [d] /\ d.inst_opcode = DALLOCA ==>
  FLOOKUP rv v = NONE
Proof
  strip_tac >> fs[resolved_frame_ok_def] >>
  Cases_on `FLOOKUP om v`
  >- (drule_all resolution_none >> simp[]) >>
  PairCases_on `x` >> drule_all origin_reachable_dalloca_definition >> strip_tac >>
  gvs[] >> drule_all resolution_lookup >> simp[resolve_tag_def]
QED

Theorem layout_restore_trace_step:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\ ctx_inst_ids_distinct C /\
  (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs0.vs_initial_fmp) /\
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C q /\
  ~g.lop_pending /\ layout_ordinary_entry D lo vs0 C C' q0 es qs q g s t /\
  g.lop_config = JointConfig stk PG G tn fn inst s oms om hs h /\
  g.lop_ids = birth::ids /\ g.lop_anns = (rp,rv)::anns /\
  g.lop_cursor < LENGTH es /\
  EL g.lop_cursor es = SOME (OriginOrdinary fuel post) /\
  inst.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn /\
  o1_fn_shape_at ShapeO2 C fn /\ fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  get_instruction g.lop_origin.lbo_source s.vs_inst_idx = SOME inst /\
  step_inst_base inst s = OK post ==>
  ?k tpost. step_inst_base inst t = OK tpost /\ k.lop_pending /\
    k.lop_cursor = SUC g.lop_cursor /\
    k.lop_origin = g.lop_origin /\ k.lop_ids = g.lop_ids /\
    k.lop_config = EL (SUC g.lop_cursor) (q0::qs) /\
    resolved_annotation_update g.lop_config (EL g.lop_cursor es)
      g.lop_ids g.lop_anns k.lop_anns /\
    layout_phase_ok_abort D lo vs0 C C' q0 es qs q
      (INL g) (INL k) (OK post) (OK tpost)
Proof
  strip_tac >>
  `layout_ordinary_trace vs0 C q0 es qs q g s /\
   layout_ordinary_state D lo C' q0 es qs g s t` by fs[layout_ordinary_entry_def] >>
  `joint_trace vs0 C q0 es qs q /\
   EL g.lop_cursor (q0::qs) = g.lop_config /\
   resolved_config_ok g.lop_config g.lop_ids g.lop_anns` by
    fs[layout_ordinary_trace_def] >>
  drule_all joint_trace_edge_at >> strip_tac >>
  `EL g.lop_cursor (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h`
    by metis_tac[] >>
  `origin_frame_reachable vs0 C stk PG G tn fn inst s oms om` by
    (qpat_assum `joint_config_reachable _ _ (EL g.lop_cursor (q0::qs))` mp_tac >>
     qpat_assum `EL g.lop_cursor (q0::qs) = JointConfig _ _ _ _ _ _ _ _ _ _ _`
       (fn eq => PURE_REWRITE_TAC [eq, joint_config_reachable_def]) >>
     metis_tac[joint_origin_history_erasure]) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     gvs[listTheory.MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def] >>
     metis_tac[origin_frame_erasure]) >>
  `taint_ok fn tn inst s` by (drule_all layout_cut_safe_ptr_edge >> simp[]) >>
  drule_all layout_cut_safe_ptr_edge >> strip_tac >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  `ctx_has_dalloca C` by
    (`MEM fn C.ctx_functions` by metis_tac[origin_frame_erasure, ptrSafeRunTheory.frame_reachable_functions_member] >>
     `MEM alloc (fn_insts fn)` by metis_tac[MEM, MEM_FILTER] >>
     simp[ctx_has_dalloca_def, EXISTS_MEM] >> qexists_tac `fn` >> simp[] >>
     qexists_tac `alloc` >> simp[]) >>
  `g.lop_cursor <= LENGTH es` by simp[] >>
  `w2n s.vs_initial_fmp <= w2n s.vs_fmp` by fs[allocas_below_fmp_def] >>
  `w2n s.vs_initial_fmp = w2n vs0.vs_initial_fmp` by
    (drule_all joint_initial_fmp_trace >> gvs[joint_initial_fmp_def]) >>
  `?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs0.vs_initial_fmp` by metis_tac[] >>
  `SUC g.lop_cursor <= LENGTH es` by simp[] >>
  `!d owner aid b sz.
     activation_cache (EL (SUC g.lop_cursor) (q0::qs)) d owner aid (b,sz) ==>
     concretize_positions C' owner aid + sz <= w2n s.vs_initial_fmp` by
    (rpt strip_tac >>
     drule_at (Pat `activation_cache _ _ _ _ _`)
       concretize_positions_cache_room_static >>
     disch_then drule_all >> simp[]) >>
  `FLOOKUP rv v = NONE` by
    (qpat_assum `resolved_config_ok _ _ _` mp_tac >>
     map_every (fn pat => qpat_assum pat (PURE_REWRITE_TAC o single))
       [`g.lop_config = _`, `g.lop_ids = _`, `g.lop_anns = _`] >>
     disch_then (mp_tac o MATCH_MP resolved_config_current) >> simp[] >> strip_tac >>
     drule_all layout_resolved_restore_mark >> simp[]) >>
  qpat_x_assum `layout_ordinary_state _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[layout_ordinary_state_def] >> strip_tac >> gvs[] >> fs[ETA_AX] >>
  `lookup_var v s = lookup_var v t` by
    (drule_at (Pat `local_rel _ _ _ _ _ _ _`) disciplined_scalar_operand >>
     disch_then (drule_at (Pat `fn_concretize_ptr_ok _ _`)) >>
     disch_then (qspecl_then [`Var v`, `inst`, `C`] mp_tac) >>
     fs[relocation_env_def, eval_operand_def]) >>
  `?w. lookup_var v s = SOME w /\ post = s with vs_fmp := w` by
    (drule_all setfmp_var_execution >> disch_then (fn eq => fs[eq])) >>
  qabbrev_tac `tpost = t with vs_fmp := w` >>
  `step_inst_base inst t = OK tpost` by
    (drule_all setfmp_var_execution >> disch_then (fn eq => simp[eq, Abbr `tpost`]) >> qexists_tac `w` >> fs[]) >>
  `step_inst fuel C inst s = OK post` by
    (simp[step_inst_non_invoke] >> drule_all setfmp_var_execution >>
     disch_then (fn eq => simp[eq]) >> metis_tac[]) >>
  `s.vs_fmp = t.vs_fmp` by fs[relocation_reader_context_def] >>
  `!a b. joint_relocation_demand lo (concretize_positions C') q0 es qs (SUC g.lop_cursor) a b /\
         w2n s.vs_fmp <= b ==> a = b` by
    (simp[joint_relocation_demand_def] >> rpt strip_tac >> gvs[] >>
     qpat_x_assum `!d owner aid b sz. activation_cache _ _ _ _ _ ==> _`
       (drule_then assume_tac) >> decide_tac) >>
  `!a b. joint_relocation_demand lo (concretize_positions C') q0 es qs (SUC g.lop_cursor) a b ==>
         joint_relocation_demand lo (concretize_positions C') q0 es qs g.lop_cursor a b` by
    (rpt strip_tac >> irule joint_relocation_demand_retained >>
     rpt (goal_assum (drule_at Any)) >>
     simp[joint_writes_def, step_writes_def, source_memory_write_ranges_def, range_bytes_def] >>
     qexistsl_tac [`C`, `q`, `vs0`] >> simp[]) >>
  suspend "advance"
QED

Resume layout_restore_trace_step[advance]:
  `local_rel (\u. F)
    (guarded_ptr (retpc_var fn)
      (activation_lookup 0 (concretize_positions C')
        (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
    (guarded_bytes (retpc_var fn) rv tn)
    (joint_relocation_demand lo (concretize_positions C') q0 es qs (SUC g.lop_cursor))
    concretize_local_obs post tpost` by
    (irule local_rel_field_frame >> conj_tac
     >- (drule local_rel_observation >>
         simp[Abbr `tpost`, concretize_local_obs_def, dead_result_rel_def]) >>
     qexistsl_tac [`concretize_local_obs`,
       `joint_relocation_demand lo (concretize_positions C') q0 es qs g.lop_cursor`,
       `s`, `t`] >> simp[Abbr `tpost`, ETA_AX]) >>
  `relocation_taint_le
    (joint_relocation_demand lo (concretize_positions C') q0 es qs (SUC g.lop_cursor))
    (step_taint inst s post tn) (step_taint inst t tpost g.lop_target_taint)` by
    (simp[Abbr `tpost`, setfmp_var_taint, relocation_taint_le_def,
          demand_taint_def, op_taint_def] >>
     fs[relocation_taint_le_def, demand_taint_def, op_taint_def] >> metis_tac[]) >>
  `?k. k.lop_pending /\ k.lop_cursor = SUC g.lop_cursor /\
    k.lop_target_taint = step_taint inst t tpost g.lop_target_taint /\ k.lop_origin = g.lop_origin /\
    k.lop_ids = g.lop_ids /\ k.lop_config = EL (SUC g.lop_cursor) (q0::qs) /\
    resolved_annotation_update g.lop_config (EL g.lop_cursor es)
      g.lop_ids g.lop_anns k.lop_anns /\
    layout_phase_ok_abort D lo vs0 C C' q0 es qs q
      (INL g) (INL k) (OK post) (OK tpost)` suffices_by
    (strip_tac >> qexistsl_tac [`k`, `tpost`] >> simp[] >>
     qpat_x_assum `resolved_annotation_update _ _ _ _ k.lop_anns` mp_tac >> simp[]) >>
  irule layout_ordinary_success_phase >>
  fs[Abbr `tpost`, relocation_env_def, relocation_reader_context_def,
     is_terminator_def, origin_set_def, DRESTRICT_UNIV, ETA_AX] >>
  qexists_tac `t` >> simp[] >>
  qpat_x_assum `post = s with vs_fmp := w` SUBST_ALL_TAC >>
  fs[concretize_supplement_def, setfmp_var_taint] >>
  qpat_assum `local_rel _ _ _ _ concretize_local_obs
      (s with vs_fmp := w) (t with vs_fmp := w)`
    (fn fact => fn (assumptions, goal) =>
      let
        val fact_args = snd (strip_comb (concl fact))
        val goal_args = snd (strip_comb goal)
        val guard_eq = mk_eq (List.nth (goal_args, 2), List.nth (fact_args, 2))
      in
        SUBGOAL_THEN guard_eq SUBST1_TAC (assumptions, goal)
      end)
  >- simp[FUN_EQ_THM, guarded_bytes_def, copy_bytes_def, op_taint_def] >>
  first_assum ACCEPT_TAC
QED
Finalise layout_restore_trace_step
