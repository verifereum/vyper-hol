Theory o2FmpHandoffInvoke
Ancestors
  o2FmpHandoffOrdinary o2FmpHandoffFrame o2FmpFrameInvariant o2FmpInvokeSplice
  o2FmpCallEntry o2FmpBackward o2FmpSplice o2FmpLoweringHandoffDefs
  fmpStageFocus fmpStageRel fmpStageReclaimSound fmpStageBlockSim fmpStageFmpStepsInvokePosition
  fmpEntryRootPhase fmpRestoreCheck o1LowerDloadShared
  o1PassLift o1PassContract o2PassContract o2UnitShapeDefs o2UnitShapeProps unitShapeDefs stackPlanTypes
  contextCodegenRel contextActiveInstProps contextCodegenRelProps
  ptrDiscipline decodeStopReach decodeAbortDefs dftGasToListReplay
  o1LowerDloadRunnerBoundary venomInstProps runInstsProps
  o2MiddleStretchDefs ctxLookupAgreeHelpers gasOracleReplay rich_list arithmetic dftGasToListReachBoundary
  venomExecProofs venomExecSemantics venomWf venomState venomInst
  passSimulationDefs finite_map list
  frameContinuationReplay gasEvents o2RunStackEvents

Theorem fmp_handoff_frame_requests:
  fmp_handoff_frame fr restored D sm lo fl G tn s t ==>
  LIST_REL (request_agree_except D) s.vs_requests t.vs_requests /\
  (!D'. LIST_REL (request_agree_except D') s.vs_requests t.vs_requests ==>
    fmp_handoff_frame fr restored D' sm lo fl G tn s t)
Proof
  rw[fmp_handoff_frame_def] >>
  gvs[fmp_focus_rel_at_def, ld_shared_agree_def] >>
  qexists_tac `seed` >> simp[]
QED

Theorem fmp_handoff_frame_transport_proved:
  fmp_handoff_frame_transport fr
Proof
  rw[fmp_handoff_frame_transport_def]
  >- metis_tac[fmp_handoff_frame_requests]
  >- metis_tac[fmp_handoff_frame_requests] >>
  gvs[fmp_handoff_frame_def] >>
  qexists_tac `seed` >>
  fs[fmp_focus_rel_at_def, ld_shared_agree_def, fmp_frame_rel_at_readings,
     fmp_stretch_frame_inv_def]
QED

Theorem fmp_handoff_invoke_fetch[local]:
  fmp_handoff_frame fr T D sm lo fl G tn s t /\
  lookup_block s.vs_current_bb fr.hfr_fn.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\ i.inst_opcode = INVOKE /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' ==>
  ?i'. get_instruction b' t.vs_inst_idx = SOME i' /\
       i'.inst_opcode = INVOKE /\ active_inst fr.hfr_fn' i' t /\
       (i'.inst_outputs = i.inst_outputs \/
        i'.inst_outputs = i.inst_outputs ++ [fr.hfr_runner])
Proof
  strip_tac >>
  `s.vs_inst_idx < LENGTH b.bb_instructions /\
    EL s.vs_inst_idx b.bb_instructions = i` by fs[get_instruction_def, AllCaseEqs()] >>
  fs[fmp_handoff_frame_def, fmp_focus_rel_at_def, fmp_frame_rel_at_def, LET_THM] >>
  `(EL s.vs_inst_idx b.bb_instructions).inst_opcode = INVOKE` by simp[] >>
  drule_all fmp_stage_invoke_at >>
  disch_then (qx_choosel_then [`bt`, `idx`] (map_every assume_tac o CONJUNCTS)) >>
  `bt = b'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bt = b'` SUBST_ALL_TAC >>
  qabbrev_tac `j = EL idx b'.bb_instructions` >>
  `get_instruction b' t.vs_inst_idx = SOME j` by
    gvs[Abbr `j`, get_instruction_def, arithmeticTheory.ADD_COMM] >>
  `active_inst fr.hfr_fn' j t` by metis_tac[lookup_instruction_active] >>
  qexists_tac `j` >> conj_tac >-
    gvs[get_instruction_def, ADD_COMM, Abbr `j`] >>
  qpat_x_assum `_ \/ (?sp sp'. fmp_lower_inst _ _ _ _ _ = _)` strip_assume_tac
  >- metis_tac[] >>
  `?sp sp'. fmp_lower_inst fr.hfr_infos (strip_ctx_dalloca_restores fr.hfr_context)
     fr.hfr_runner sp i = SOME ([j],sp')` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  drule_all fmp_lower_invoke_inst >> strip_tac >>
  Cases_on `info.fi_publishes_fmp` >> gvs[]
QED

Theorem fmp_handoff_invoke_source[local]:
  lookup_function fr.hfr_fn.fn_name fr.hfr_source.ctx_functions = SOME fr.hfr_fn /\
  fmp_stretch_root D fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom
    fr.hfr_filling /\
  frame_reachable F (fmp_src_root fr.hfr_root fr.hfr_raw_fmp gs)
    fr.hfr_source stk fr.hfr_params G tn fr.hfr_fn i s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root fr.hfr_root fr.hfr_raw_fmp fr.hfr_filling)
       fr.hfr_source stk1 fr.hfr_params G tn fr.hfr_fn i (s with vs_gas_readings := zs0)) /\
  active_inst fr.hfr_fn i s /\ i.inst_opcode = INVOKE ==>
  ?nm ops args.
    decode_invoke i = SOME (nm,ops) /\ fr.hfr_source.ctx_entry <> SOME nm /\
    eval_operands ops s = SOME args
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `MEM i (fn_insts fr.hfr_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `MEM fr.hfr_fn fr.hfr_source.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `fn_invoke_ok (ctx_fn_names fr.hfr_source) fr.hfr_fn` by
    fs[fmp_stretch_root_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `?nm ops. i.inst_operands = Label nm::ops` by
    metis_tac[fn_invoke_ok_def] >>
  `inst_shape_ok_at ShapeO2 i` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, fn_shape_ok_at_def,
        EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\op. ~is_label_operand op) ops` by
    metis_tac[inst_shape_ok_at_invoke_args] >>
  `decode_invoke i = SOME (nm,ops)` by simp[decode_invoke_def] >>
  drule_all fmp_stretch_source_call_facts >> strip_tac >>
  drule_all fmp_stretch_invoke_not_entry >> strip_tac >>
  `!v. MEM (Var v) ops ==> IS_SOME (lookup_var v s)` by
    (rpt strip_tac >>
     `MEM (Var v) i.inst_operands /\ i.inst_opcode <> PHI` by simp[] >>
     drule_all fmp_stretch_src_defined >> simp[]) >>
  `IS_SOME (eval_operands ops s)` by
    (simp[eval_operands_IS_SOME_EVERY, EVERY_MEM] >>
     rpt strip_tac >> Cases_on `op` >> simp[eval_operand_def]
     >- (rename1 `MEM (Label lbl) ops` >>
         qpat_assum `EVERY (\op. ~is_label_operand op) ops`
           (mp_tac o Q.SPEC `Label lbl` o REWRITE_RULE [EVERY_MEM]) >>
         simp[is_label_operand_def]) >>
     metis_tac[]) >>
  qexistsl_tac [`nm`, `ops`] >> fs[optionTheory.IS_SOME_EXISTS]
QED

Theorem fmp_handoff_invoke_invariant[local]:
  fmp_stretch_root D X X' vs' fmp eom gr /\ MEM g X.ctx_functions /\
  fmp_stage_lowered infos ctx runner g g' /\ active_inst g i s /\
  i.inst_opcode = INVOKE /\ u.vs_current_bb = s.vs_current_bb /\
  fmp_stretch_frame_inv infos ctx runner seed X g g' (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom sm stk fl elo lo s /\
  fmp_stretch_floor sm (w2n fmp) lo eom (f::stk1) u.vs_fmp fl /\
  stack_gas_variant stk stk1 ==>
  fmp_stretch_frame_inv infos ctx runner seed X g g' (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom sm stk fl elo lo (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  `i.inst_opcode <> PHI` by simp[] >>
  Cases_on `fn_is_context_entry X g`
  >- (drule_all fmp_context_phase_suc >> strip_tac >>
      fs[fmp_stretch_frame_inv_def] >>
      Cases_on `fl` >> gvs[fmp_stretch_floor_def]) >>
  `fmp_stretch_floor sm (w2n fmp) lo eom stk u.vs_fmp fl` by
    (Cases_on `fl` >- fs[fmp_stretch_floor_def] >>
     Cases_on `stk` >> Cases_on `stk1` >> fs[stack_gas_variant_def]
     >- fs[fmp_stretch_frame_inv_def, fmp_stretch_floor_def] >>
     rename1 `LIST_REL _ rest rest1` >>
     rename1 `fmp_stretch_floor _ _ _ _ _ _ (SOME floor)` >>
     rename1 `fmp_stretch_floor _ _ _ _ (f::head1::rest1) _ _` >>
     rename1 `head1 = head0 with cf_state := _` >>
     `stack_gas_variant (head0::rest) (head1::rest1)` by simp[stack_gas_variant_def] >>
     `fmp_stretch_floor sm (w2n fmp) lo eom (head1::rest1) u.vs_fmp (SOME floor)` by
       fs[fmp_stretch_floor_def, LAST_DEF] >>
     metis_tac[fmp_stack_gas_variant_floor]) >>
  fs[fmp_stretch_frame_inv_def]
QED

Theorem fmp_handoff_invoke_post[local]:
  fmp_handoff_point fr D p sm0 lo0 fl G tn i b b' s t /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fmp_handoff_prefix fr b' t n t0 0 /\ t0.vs_current_bb = t.vs_current_bb /\
  fmp_handoff_frame_pre fr T D p sm lo fl G tn i (fmp_handoff_align s t) t0 /\
  DRESTRICT sm {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
    fr.hfr_entry_sites /\
  i.inst_opcode = INVOKE /\ get_instruction b' t0.vs_inst_idx = SOME i' /\
  step_inst ks fr.hfr_source i s = OK u /\
  step_inst kt fr.hfr_target i' t0 = OK v /\
  fmp_handoff_frame fr F D sm lo fl G1 tn1
    (u with <| vs_inst_idx := SUC s.vs_inst_idx;
               vs_gas_readings := v.vs_gas_readings |>)
    (v with vs_inst_idx := SUC t0.vs_inst_idx) /\
  (!zs. ?ss. stack_gas_variant fr.hfr_stack ss /\
    frame_reachable F (fmp_src_root fr.hfr_root fr.hfr_raw_fmp ((p ++ pre) ++ zs))
      fr.hfr_source ss fr.hfr_params G1 tn1 fr.hfr_fn j
      (u with <|vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := zs|>)) /\
  active_inst fr.hfr_fn j (u with vs_inst_idx := SUC s.vs_inst_idx) ==>
  fmp_handoff_point fr D (p ++ pre) sm lo fl G1 tn1 j b b'
    (u with vs_inst_idx := SUC s.vs_inst_idx) (v with vs_inst_idx := SUC t0.vs_inst_idx)
Proof
  strip_tac >>
  qpat_x_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `u1 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `v1 = v with vs_inst_idx := SUC t0.vs_inst_idx` >>
  `u.vs_current_bb = s.vs_current_bb` by
    (qpat_assum `step_inst ks _ _ _ = OK u`
       (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] (SPEC_ALL step_preserves_control_flow))) >>
     simp[is_terminator_def]) >>
  `u1.vs_current_bb = s.vs_current_bb /\ u1.vs_inst_idx = SUC s.vs_inst_idx /\
   u1.vs_gas_readings = u.vs_gas_readings` by simp[Abbr `u1`] >>
  `v1.vs_current_bb = s.vs_current_bb` by
    (drule fmp_handoff_frame_sync >> simp[Abbr `v1`]) >>
  `s.vs_current_bb = t.vs_current_bb /\ ~s.vs_halted` by
    (qpat_x_assum `fmp_handoff_frame_pre fr F _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[fmp_handoff_frame_pre_def] >> strip_tac >>
     qpat_assum `fmp_handoff_frame fr F _ _ _ _ _ _ (fmp_handoff_align s t) t`
       (mp_tac o MATCH_MP fmp_handoff_frame_sync) >>
     fs[fmp_handoff_align_def]) >>
  `~u1.vs_halted` by
    (qpat_assum `step_inst ks _ _ _ = OK u` (mp_tac o MATCH_MP ld_step_ok_halted) >>
     simp[Abbr `u1`]) >>
  `fmp_handoff_reach fr (p ++ pre) j G1 tn1 (fmp_handoff_align u1 v1)` by
    (rw[fmp_handoff_reach_def, fmp_handoff_align_def, Abbr `u1`] >>
     qpat_assum `!zs. ?ss. stack_gas_variant _ ss /\ frame_reachable F _ _ ss _ _ _ _ _ _`
       (qspec_then `zs` strip_assume_tac) >>
     qexists_tac `ss` >> simp[] >>
     irule (Q.INST [`bb` |-> `b`] frame_reachable_after_nonwindow_while_not_decode_stop) >>
     gvs[get_instruction_def, AllCaseEqs(), pure_decode_opcode_def, operand_only_opcode_def]) >>
  `!x y. same_after_assigns (REVERSE (TAKE t0.vs_inst_idx b'.bb_instructions)) x y ==>
      eval_operand x t0 = eval_operand y t0` by
    (mp_tac (Q.INST [`k` |-> `0`, `C'` |-> `fr.hfr_target`, `t` |-> `t`,
       `u` |-> `t0`, `name` |-> `fr.hfr_fn'.fn_name`, `fn'` |-> `fr.hfr_fn'`,
       `bb'` |-> `b'`] fmp_payload_alias_run) >>
     fs[fmp_handoff_prefix_def]) >>
  `lookup_block t0.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b'` by simp[] >>
  `fmp_target_run kt fr.hfr_target fr.hfr_fn'.fn_name t0 1 v1` by
    (gvs[fmp_target_run_def, TAKE1_DROP, get_instruction_def, AllCaseEqs(),
         run_insts_singleton, Abbr `v1`, ADD1] >>
     decide_tac) >>
  `!x y. same_after_assigns (REVERSE (TAKE v1.vs_inst_idx b'.bb_instructions)) x y ==>
      eval_operand x v1 = eval_operand y v1` by
    (mp_tac (Q.INST [`k` |-> `kt`, `C'` |-> `fr.hfr_target`, `t` |-> `t0`,
       `u` |-> `v1`, `n` |-> `1`, `name` |-> `fr.hfr_fn'.fn_name`,
       `fn'` |-> `fr.hfr_fn'`, `bb'` |-> `b'`] fmp_payload_alias_run) >>
     gvs[]) >>
  `~in_revert_forward fr.hfr_fn s` by
    (fs[in_revert_forward_def, revert_forward_at_def] >>
     strip_tac >> gvs[revert_forward_pair_def]) >>
  `!x y. revert_forward_pair b x y ==> ~(x < u1.vs_inst_idx /\ u1.vs_inst_idx <= y)` by
    (mp_tac (Q.INST [`fn` |-> `fr.hfr_fn`, `s` |-> `s`, `bb` |-> `b`]
       fmp_forward_position_next) >>
     simp[] >> metis_tac[]) >>
  `?bb. lookup_block u1.vs_current_bb fr.hfr_fn.fn_blocks = SOME bb /\
       get_instruction bb u1.vs_inst_idx = SOME j` by
    (qpat_assum `fmp_handoff_frame_pre fr T _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o MATCH_MP fmp_handoff_pre_reachable) >>
     drule fmp_stretch_root_wf >> simp[EVERY_MEM] >> strip_tac >>
     mp_tac (Q.SPECL [`fr.hfr_fn`, `j`, `u1`] active_inst_lookup_distinct) >>
     fs[wf_function_def] >> metis_tac[]) >>
  `bb = b` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bb = b` SUBST_ALL_TAC >>
  fs[fmp_handoff_point_def, fmp_handoff_frame_pre_def] >>
  simp[fmp_handoff_align_def, Abbr `u1`, Abbr `v1`, active_inst_def] >>
  fs[active_inst_def] >> metis_tac[]
QED

Theorem fmp_handoff_runs_rel_step[local]:
  (!k. terminates (step_inst k X i s) ==>
    terminates (step_inst k X' i' t) /\ R (step_inst k X i s) (step_inst k X' i' t)) /\
  (!k. terminates (step_inst k X' i' t) ==> ?j. terminates (step_inst j X i s)) ==>
  runs_rel R (\k. step_inst k X i s) (\k. step_inst k X' i' t)
Proof
  rw[runs_rel_def] >>
  qpat_assum `!k. terminates (step_inst k X' i' t) ==> _` drule >>
  disch_then (qx_choose_then `j` assume_tac) >>
  qpat_assum `!k. terminates (step_inst k X i s) ==> _` drule >> strip_tac >>
  `step_inst j X' i' t = step_inst k X' i' t` by
    (Cases_on `j <= k` >>
     metis_tac[CONJUNCT1 fuel_mono, terminates_not_error, NOT_LESS_EQUAL, LESS_IMP_LESS_OR_EQ]) >>
  qexists_tac `j` >> metis_tac[]
QED

Theorem fmp_invoke_frame_inv_readings[local]:
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
    sm stk fl elo lo (s with vs_gas_readings := gs) <=>
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom sm stk fl elo lo s
Proof
  simp[fmp_stretch_frame_inv_def]
QED

Theorem fmp_handoff_invoke_sites_events:
  fr.hfr_context = observed.cu_context /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_source.ctx_functions = SOME fr.hfr_fn /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fr.hfr_fn out /\
  out.fpo_function = fr.hfr_fn' /\
  fmp_lowering_view fr.hfr_target fr.hfr_fn observed /\
  fmp_stretch_callees fr.hfr_del fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom fr.hfr_fn ==>
    !p sm lo fl G tn i b b' s t.
       (?D. fmp_handoff_point fr D p sm lo fl G tn i b b' s t) /\ i.inst_opcode = INVOKE /\
       (fr.hfr_filling = p ++ s.vs_gas_readings \/
        s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
        EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
       (!fuel. gas_event_pad (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
                 (frame_events_rest fuel fr.hfr_source fr.hfr_fn s)
                 s.vs_gas_readings t.vs_gas_readings) ==>
       ?n t0 i' sm0 cut.
         fmp_handoff_prefix fr b' t n t0 0 /\ i'.inst_opcode = INVOKE /\
         (i'.inst_outputs = i.inst_outputs \/
          i'.inst_outputs = i.inst_outputs ++ [fr.hfr_runner]) /\
         get_instruction b' t0.vs_inst_idx = SOME i' /\
         t0.vs_current_bb = t.vs_current_bb /\ t0.vs_requests = t.vs_requests /\
         ((n = 0 /\ t0 = t) \/
          (n = 1 /\ ?id v. TAKE 1 (DROP t.vs_inst_idx b'.bb_instructions) =
             [mk_inst id ASSIGN [Var v] [fr.hfr_runner]])) /\
         (?D. sm0 SUBMAP sm /\ fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
           fmp_handoff_frame_pre fr T D p sm0 cut fl G tn i (fmp_handoff_align s t0) t0) /\
         !D. fmp_handoff_point fr D p sm lo fl G tn i b b' s t ==>
           runs_rel
             (\r r'. case (r,r') of
               (OK u,OK v) =>
                 ?pre sm1 lo1 j tn1 ns nt.
                   u.vs_gas_readings = DROP ns s.vs_gas_readings /\
                   v.vs_gas_readings = DROP nt t0.vs_gas_readings /\
                   (!fuel. gas_event_pad (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
                      (frame_events_rest fuel fr.hfr_source fr.hfr_fn (u with vs_inst_idx := SUC s.vs_inst_idx))
                      u.vs_gas_readings v.vs_gas_readings) /\
                   (u.vs_gas_readings <> [] ==>
                    !k w. step_inst k fr.hfr_source i s = OK w ==>
                      pre = gas_prefix
                        (gas_count_step k fr.hfr_source i s) s.vs_gas_readings) /\
                   (u.vs_gas_readings = [] ==>
                    ?m. pre = s.vs_gas_readings ++ REPLICATE m 0w) /\
                   sm1 = sm0 /\ fmp_handoff_point fr D (p ++ pre) sm1 lo1 fl
                     (DRESTRICT G (COMPL (set i.inst_outputs))) tn1 j b b'
                     (u with vs_inst_idx := SUC s.vs_inst_idx)
                     (v with vs_inst_idx := SUC t0.vs_inst_idx)
             | _ => fmp_handoff_stop_rel D r r')
             (\k. step_inst k fr.hfr_source i s)
             (\k. step_inst k fr.hfr_target i' t0) /\
           (!ks kt.
              ((?u. step_inst ks fr.hfr_source i s = OK u) \/
               (?u. step_inst ks fr.hfr_source i s = Halt u)) /\
              ((?u. step_inst kt fr.hfr_target i' t0 = OK u) \/
               (?u. step_inst kt fr.hfr_target i' t0 = Halt u)) ==>
              gas_events_step kt fr.hfr_target fr.hfr_fn'.fn_name i' t0 =
                FILTER (\e. ~(FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e))
                  (gas_events_step ks fr.hfr_source fr.hfr_fn.fn_name i s)) /\
           (!ks. ?kt extra. gas_events_step kt fr.hfr_target fr.hfr_fn'.fn_name i' t0 =
              FILTER (\e. ~(FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e))
                (gas_events_step ks fr.hfr_source fr.hfr_fn.fn_name i s) ++ extra)
Proof
  strip_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?D. fmp_handoff_point _ D _ _ _ _ _ _ _ _ _ _ _`
    (qx_choose_then `D0` assume_tac) >>
  qpat_assum `fmp_handoff_point _ D0 _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  drule_all fmp_handoff_restore_prefix_sites >>
  disch_then (qx_choosel_then [`n`, `t0`, `sm1`, `cut`]
    (map_every assume_tac o CONJUNCTS)) >>
  `(if n = 0 then t0 = t else n = 1 /\ ?id v.
      TAKE 1 (DROP t.vs_inst_idx b'.bb_instructions) =
        [mk_inst id ASSIGN [Var v] [fr.hfr_runner]])` by
    (Cases_on `n = 0` >> gvs[] >> metis_tac[]) >>
  qpat_x_assum `n = 0 /\ _ \/ n = 1 /\ _` kall_tac >>
  qpat_assum `fmp_handoff_frame_pre fr T D0 _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
  `a.vs_inst_idx = s.vs_inst_idx /\ a.vs_current_bb = s.vs_current_bb /\
   !rs. (a with vs_gas_readings := rs) = (s with vs_gas_readings := rs)` by
    simp[Abbr `a`, fmp_handoff_align_def] >>
  `lookup_block a.vs_current_bb fr.hfr_fn.fn_blocks = SOME b /\
   get_instruction b a.vs_inst_idx = SOME i /\
   lookup_block t0.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b'` by simp[] >>
  drule_all fmp_handoff_invoke_fetch >>
  disch_then (qx_choose_then `i'` (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `fmp_handoff_frame_pre fr T D0 _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o MATCH_MP fmp_handoff_pre_reachable) >>
  qpat_x_assum `?seed stk. _` (qx_choosel_then [`seed`, `stk`] strip_assume_tac) >>
  `!zs. ?ss. stack_gas_variant fr.hfr_stack ss /\
     frame_reachable F (fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ zs))
       fr.hfr_source ss fr.hfr_params G tn fr.hfr_fn i (s with vs_gas_readings := zs)` by
    (fs[fmp_handoff_reach_def] >> metis_tac[frame_reachable_while_unrestricted]) >>
  `?ss. stack_gas_variant fr.hfr_stack ss /\
     frame_reachable F (fmp_src_root fr.hfr_root fr.hfr_raw_fmp fr.hfr_filling)
       fr.hfr_source ss fr.hfr_params G tn fr.hfr_fn i s` by
    (mp_tac (Q.INST [`root` |-> `fmp_src_root fr.hfr_root fr.hfr_raw_fmp []`,
       `gf` |-> `fr.hfr_filling`,`zs0` |-> `s.vs_gas_readings`,
       `C` |-> `fr.hfr_source`,`stk` |-> `fr.hfr_stack`,`PG` |-> `fr.hfr_params`,
       `fn` |-> `fr.hfr_fn`,`s` |-> `s`,`p` |-> `p`,`i` |-> `i`] frame_reachable_at_filling) >>
     fs[fmp_src_root_def,stack_gas_variant_def] >> metis_tac[]) >>
  `?nm ops args. decode_invoke i = SOME (nm,ops) /\ fr.hfr_source.ctx_entry <> SOME nm /\
      eval_operands ops s = SOME args` by
    (mp_tac (Q.INST [`s` |-> `a`,`gs` |-> `p ++ t.vs_gas_readings`,
       `zs0` |-> `s.vs_gas_readings`,`D` |-> `D0`] fmp_handoff_invoke_source) >>
     impl_tac >- (simp[Abbr `a`,fmp_handoff_align_def] >>
       conj_tac >- (qpat_assum `t0.vs_gas_readings = t.vs_gas_readings` (fn th =>
         qpat_assum `frame_reachable F _ _ stk _ _ _ _ _ _`
           (ACCEPT_TAC o REWRITE_RULE [th,fmp_handoff_align_def]))) >>
       qexists_tac `ss` >> simp[] >>
       metis_tac[fmp_stack_gas_variant_equiv]) >>
     simp[Abbr `a`,fmp_handoff_align_def,gas_eval_operands]) >>
  qabbrev_tac `saved = <| cf_fn := fr.hfr_fn; cf_inst := i; cf_state := s;
    cf_params := fr.hfr_params; cf_prov := G; cf_tvar := tn.t_var |>` >>
  `fmp_focus_rel_at fr.hfr_infos observed.cu_context fr.hfr_runner seed D0 sm1
    (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
    (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack) fr.hfr_entry_lo cut T
    fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn a t0 fl` by
    (`fmp_frame_base (w2n fr.hfr_raw_fmp) stk = fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack` by
       (irule fmp_stack_gas_variant_base >> simp[]) >>
     metis_tac[]) >>
  `fmp_stage_lowered fr.hfr_infos observed.cu_context fr.hfr_runner fr.hfr_fn fr.hfr_fn'` by
    fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
  `fr.hfr_stack = [] <=> fn_is_context_entry fr.hfr_source fr.hfr_fn` by
    metis_tac[fmp_stretch_reachable_entry_stack, stack_gas_variant_def, LIST_REL_LENGTH, LENGTH_NIL] >>
  `fmp_stretch_floor sm1 (w2n fr.hfr_raw_fmp) cut fr.hfr_eom
    (saved::fr.hfr_stack) a.vs_fmp fl /\
   (!z. fl = SOME z ==> w2n fr.hfr_root.vs_initial_fmp <= z)` by
    (qpat_assum `fmp_stretch_frame_inv _ _ _ _ _ _ _ _ _ _ _ _ fl _ _ a` mp_tac >>
     qpat_assum `fr.hfr_stack = [] <=> fn_is_context_entry fr.hfr_source fr.hfr_fn` mp_tac >>
     Cases_on `fr.hfr_stack` >> Cases_on `fl` >>
     simp[NoAsms, fmp_stretch_frame_inv_def, fmp_stretch_floor_def, Abbr `saved`, LAST_DEF] >>
     rpt strip_tac >>
     qhdtm_assum `fmp_focus_rel_at`
       (strip_assume_tac o SIMP_RULE bool_ss [fmp_focus_rel_at_def, optionTheory.option_case_def]) >>
     metis_tac[]) >>
  `~fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    ?h rest. fr.hfr_stack = h::rest /\
      fmp_frontier_rel (case fl of NONE => w2n fr.hfr_root.vs_initial_fmp | SOME z => z)
        (w2n fr.hfr_raw_fmp) fr.hfr_entry_lo h.cf_state.vs_fmp /\
      (fmp_sig_flag (\sig. sig.fms_has_fmp_param) fr.hfr_fn' ==> fl <> NONE)` by
    (Cases_on `fr.hfr_stack` >> gvs[fmp_stretch_frame_inv_def, fmp_frame_base_def]) >>
  `fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_stack = [] /\
    case fl of
      NONE =>
        fmp_stage_entry_phase fr.hfr_infos observed.cu_context fr.hfr_fn
          a.vs_current_bb a.vs_inst_idx <> FmpAfterUse
    | SOME z =>
        z = seed /\ fmp_stage_entry_phase fr.hfr_infos observed.cu_context fr.hfr_fn
          a.vs_current_bb a.vs_inst_idx = FmpAfterUse /\
        fmp_entry_floor_witness fr.hfr_infos observed.cu_context fr.hfr_runner
          fr.hfr_fn fr.hfr_fn' (w2n fr.hfr_root.vs_initial_fmp) a.vs_current_bb seed` by
    (strip_tac >>
     conj_tac >- asm_simp_tac bool_ss [] >>
     qpat_assum `fmp_stretch_frame_inv _ _ _ _ _ _ _ _ _ _ _ _ fl _ _ a`
       (mp_tac o cj 3 o PURE_REWRITE_RULE [fmp_stretch_frame_inv_def]) >>
     asm_simp_tac bool_ss [] >>
     Cases_on `fl` >>
     Cases_on `fmp_stage_entry_phase fr.hfr_infos observed.cu_context fr.hfr_fn
       s.vs_current_bb s.vs_inst_idx` >> simp[]) >>
  mp_tac (Q.INST [`X` |-> `fr.hfr_source`, `X'` |-> `fr.hfr_target`,
    `vs'` |-> `fr.hfr_root`, `fmp` |-> `fr.hfr_raw_fmp`, `eom` |-> `fr.hfr_eom`,
    `fn` |-> `fr.hfr_fn`, `fn'` |-> `fr.hfr_fn'`, `infos` |-> `fr.hfr_infos`,
    `runner` |-> `fr.hfr_runner`, `elo` |-> `fr.hfr_entry_lo`, `lo` |-> `cut`,
    `sm` |-> `sm1`, `stk` |-> `fr.hfr_stack`, `PG` |-> `fr.hfr_params`,
    `seed` |-> `seed`, `ivk` |-> `i`, `ivk'` |-> `i'`, `p` |-> `p`,
    `s` |-> `s`, `t` |-> `t0`, `f` |-> `saved`,
    `gs` |-> `fr.hfr_filling`, `Del` |-> `fr.hfr_del`,
    `fmp0` |-> `w2n fr.hfr_root.vs_initial_fmp`, `raw0` |-> `w2n fr.hfr_raw_fmp`]
    fmp_stretch_invoke_splice_sites_events) >>
  impl_tac >- (fs[Abbr `saved`,Abbr `a`,fmp_handoff_align_def] >>
    Cases_on `fl` >> fs[]) >>
  strip_tac >>
  qexistsl_tac [`n`, `t0`, `i'`, `sm1`, `cut`] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  conj_tac >- (Cases_on `n = 0` >> fs[] >> metis_tac[]) >>
  conj_tac >- (qexists_tac `D0` >> fs[Abbr `a`, fmp_handoff_align_def]) >>
  qx_gen_tac `D` >> strip_tac >>
  `fmp_handoff_root fr D /\ fmp_handoff_frame fr F D sm lo fl G tn a t` by
    fs[Abbr `a`, fmp_handoff_point_def, fmp_handoff_frame_pre_def] >>
  `LIST_REL (request_agree_except D) a.vs_requests t0.vs_requests` by
    (qpat_assum `fmp_handoff_frame fr F D _ _ _ _ _ a t`
       (mp_tac o MATCH_MP fmp_handoff_frame_requests) >> simp[]) >>
  `fmp_focus_rel_at fr.hfr_infos observed.cu_context fr.hfr_runner seed D sm1
    (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
    (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack) fr.hfr_entry_lo cut T
    fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn a t0 fl` by
    fs[fmp_focus_rel_at_def, ld_shared_agree_def] >>
  `fmp_handoff_frame_pre fr T D p sm1 cut fl G tn i a t0` by
    (fs[fmp_handoff_frame_pre_def] >> metis_tac[fmp_handoff_frame_requests]) >>
  `(a with vs_gas_readings := t0.vs_gas_readings) = a` by simp[venom_state_component_equality] >>
  qpat_x_assum `!D. _ ==> runs_rel _ _ _ /\ _` (qspec_then `D` mp_tac) >>
  impl_tac >- (conj_tac >- fs[fmp_handoff_root_def] >>
     qpat_assum `Abbrev (a = _)` (fn th =>
       qpat_assum `fmp_focus_rel_at _ _ _ _ D _ _ _ _ _ _ _ T _ _ _ _ _ a t0 fl`
         (mp_tac o REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] th,fmp_handoff_align_def])) >>
     simp[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  reverse conj_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `runs_rel _ _ _` (map_every assume_tac o CONJUNCTS o BETA_RULE o REWRITE_RULE [runs_rel_def]) >>
  irule fmp_handoff_runs_rel_step >>
  (reverse conj_tac
    >- (rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >> simp[] >> metis_tac[]) >>
    qx_gen_tac `ks` >> strip_tac >>
    qpat_x_assum `!k. terminates (step_inst k fr.hfr_source i _) ==> _`
      (qspec_then `ks` mp_tac) >>
    simp[] >>
    Cases_on `step_inst ks fr.hfr_source i (s)` >>
    Cases_on `step_inst ks fr.hfr_target i' t0` >>
    simp[terminates_def, fmp_handoff_stop_rel_def] >>
    gvs[terminates_def] >>
    rpt strip_tac >>
    rename1 `step_inst ks fr.hfr_source i (s) = OK u` >>
    rename1 `step_inst ks fr.hfr_target i' t0 = OK v` >>
    rename1 `stack_gas_variant fr.hfr_stack stk1` >>
    rename1 `active_inst fr.hfr_fn j (u with vs_inst_idx := SUC s.vs_inst_idx)` >>
    rename1 `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tn1 _ _ _` >>
    qabbrev_tac `G1 = DRESTRICT G (COMPL (set i.inst_outputs))` >>
    qabbrev_tac `a = s with vs_gas_readings := t.vs_gas_readings` >>
    `u.vs_current_bb = a.vs_current_bb` by
      (qpat_assum `step_inst ks _ _ _ = OK u`
         (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
           (SPEC_ALL step_preserves_control_flow))) >>
       simp[is_terminator_def, Abbr `a`, fmp_handoff_align_def]) >>
    `fmp_stretch_frame_inv fr.hfr_infos observed.cu_context fr.hfr_runner seed
      fr.hfr_source fr.hfr_fn fr.hfr_fn' (w2n fr.hfr_root.vs_initial_fmp)
      (w2n fr.hfr_raw_fmp) fr.hfr_eom sm1 fr.hfr_stack fl fr.hfr_entry_lo cut
      (u with vs_inst_idx := SUC s.vs_inst_idx)` by
      (`active_inst fr.hfr_fn i a` by simp[Abbr `a`] >>
       drule_all fmp_handoff_invoke_invariant >>
       simp[Abbr `a`]) >>
    `source_frame_sites (w2n fr.hfr_raw_fmp) fr.hfr_stack fr.hfr_params G fr.hfr_fn s` by
      metis_tac[source_frame_sites_stack_gas] >>
    `fmp_handoff_frame fr F D sm1 cut fl G1 tn1
      (u with <| vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := v.vs_gas_readings |>)
    (v with vs_inst_idx := SUC t0.vs_inst_idx)` by
      (simp[fmp_handoff_frame_def] >> qexists_tac `seed` >>
       `fmp_frame_base (w2n fr.hfr_raw_fmp) stk1 = fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack` by
         (irule fmp_stack_gas_variant_base >> simp[]) >>
       `!zs. u with <|vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := zs|> =
         (u with vs_inst_idx := SUC s.vs_inst_idx) with vs_gas_readings := zs` by
         simp[venom_state_component_equality] >>
       qpat_assum `!zs. u with <|vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := zs|> = _`
         (fn th => fs[Abbr `G1`] >> PURE_REWRITE_TAC [th,fmp_invoke_frame_inv_readings,source_frame_sites_readings]) >>
       simp[]) >>
    `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
      metis_tac[lookup_function_selected_name] >>
    `DRESTRICT sm1 {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
      fr.hfr_entry_sites` by metis_tac[] >>
    rename1 `v.vs_gas_readings = DROP nt0 _` >>
    qexistsl_tac [`pre`, `cut`, `j`, `tn1`] >>
    (qexistsl_tac [`ns`,`nt0`] ORELSE qexists_tac `nt0`) >>
    simp[] >>
    irule fmp_handoff_invoke_post >>
    goal_assum (drule_at Any) >>
    rpt (conj_tac >- first_assum ACCEPT_TAC) >>
    simp[APPEND_ASSOC, Abbr `a`] >>
    metis_tac[])
QED

Theorem fmp_handoff_invoke_sites_layout:
  fr.hfr_context = observed.cu_context /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_source.ctx_functions = SOME fr.hfr_fn /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fr.hfr_fn out /\
  out.fpo_function = fr.hfr_fn' /\
  fmp_lowering_view fr.hfr_target fr.hfr_fn observed /\
  fmp_stretch_callees fr.hfr_del fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom fr.hfr_fn ==>
    !p sm lo fl G tn i b b' s t.
       (?D. fmp_handoff_point fr D p sm lo fl G tn i b b' s t) /\ i.inst_opcode = INVOKE /\
       (fr.hfr_filling = p ++ s.vs_gas_readings \/
        s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
        EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
       (!fuel. gas_event_pad (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
                 (frame_events_rest fuel fr.hfr_source fr.hfr_fn s)
                 s.vs_gas_readings t.vs_gas_readings) ==>
       ?n t0 i' sm0 cut.
         fmp_handoff_prefix fr b' t n t0 0 /\ i'.inst_opcode = INVOKE /\
         (i'.inst_outputs = i.inst_outputs \/
          i'.inst_outputs = i.inst_outputs ++ [fr.hfr_runner]) /\
         get_instruction b' t0.vs_inst_idx = SOME i' /\
         t0.vs_current_bb = t.vs_current_bb /\ t0.vs_requests = t.vs_requests /\
         ((n = 0 /\ t0 = t) \/
          (n = 1 /\ ?id v. TAKE 1 (DROP t.vs_inst_idx b'.bb_instructions) =
             [mk_inst id ASSIGN [Var v] [fr.hfr_runner]])) /\
         (?D. sm0 SUBMAP sm /\ fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
           fmp_handoff_frame_pre fr T D p sm0 cut fl G tn i (fmp_handoff_align s t0) t0) /\
         !D. fmp_handoff_point fr D p sm lo fl G tn i b b' s t ==>
           runs_rel
             (\r r'. case (r,r') of
               (OK u,OK v) =>
                 ?pre sm1 lo1 j tn1 ns nt.
                   u.vs_gas_readings = DROP ns s.vs_gas_readings /\
                   v.vs_gas_readings = DROP nt t0.vs_gas_readings /\
                   (!fuel. gas_event_pad (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
                      (frame_events_rest fuel fr.hfr_source fr.hfr_fn (u with vs_inst_idx := SUC s.vs_inst_idx))
                      u.vs_gas_readings v.vs_gas_readings) /\
                   (u.vs_gas_readings <> [] ==>
                    !k w. step_inst k fr.hfr_source i s = OK w ==>
                      pre = gas_prefix
                        (gas_count_step k fr.hfr_source i s) s.vs_gas_readings) /\
                   (u.vs_gas_readings = [] ==>
                    ?m. pre = s.vs_gas_readings ++ REPLICATE m 0w) /\
                   sm1 = sm0 /\ fmp_handoff_point fr D (p ++ pre) sm1 lo1 fl
                     (DRESTRICT G (COMPL (set i.inst_outputs))) tn1 j b b'
                     (u with vs_inst_idx := SUC s.vs_inst_idx)
                     (v with vs_inst_idx := SUC t0.vs_inst_idx)
             | _ => fmp_handoff_stop_rel D r r')
             (\k. step_inst k fr.hfr_source i s)
             (\k. step_inst k fr.hfr_target i' t0)
Proof
  strip_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac fmp_handoff_invoke_sites_events >> impl_tac >- simp[] >>
  disch_then (qspecl_then [`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`n`,`t0`,`i'`,`sm0`,`cut`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`n`,`t0`,`i'`,`sm0`,`cut`] >> simp[] >>
  rpt strip_tac >> first_x_assum drule >> simp[]
QED

Theorem fmp_handoff_runs_rel_mono:
  runs_rel R f f' /\ (!r r'. R r r' ==> R2 r r') ==> runs_rel R2 f f'
Proof
  simp[runs_rel_def] >> metis_tac[]
QED

Theorem fmp_handoff_invoke_layout:
  fr.hfr_context = observed.cu_context /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_source.ctx_functions = SOME fr.hfr_fn /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fr.hfr_fn out /\
  out.fpo_function = fr.hfr_fn' /\
  fmp_lowering_view fr.hfr_target fr.hfr_fn observed /\
  fmp_stretch_callees fr.hfr_del fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom fr.hfr_fn ==>
    !p sm lo fl G tn i b b' s t.
       (?D. fmp_handoff_point fr D p sm lo fl G tn i b b' s t) /\ i.inst_opcode = INVOKE /\
       (fr.hfr_filling = p ++ s.vs_gas_readings \/
        s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
        EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
       (!fuel. gas_event_pad (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
                 (frame_events_rest fuel fr.hfr_source fr.hfr_fn s)
                 s.vs_gas_readings t.vs_gas_readings) ==>
       ?n t0 i'.
         fmp_handoff_prefix fr b' t n t0 0 /\ i'.inst_opcode = INVOKE /\
         get_instruction b' t0.vs_inst_idx = SOME i' /\
         t0.vs_current_bb = t.vs_current_bb /\ t0.vs_requests = t.vs_requests /\
         ((n = 0 /\ t0 = t) \/
          (n = 1 /\ ?id v. TAKE 1 (DROP t.vs_inst_idx b'.bb_instructions) =
             [mk_inst id ASSIGN [Var v] [fr.hfr_runner]])) /\
         (?D sm1 cut. fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
           fmp_handoff_frame_pre fr T D p sm1 cut fl G tn i (fmp_handoff_align s t0) t0) /\
         !D. fmp_handoff_point fr D p sm lo fl G tn i b b' s t ==>
           runs_rel
             (\r r'. case (r,r') of
               (OK u,OK v) =>
                 ?pre sm1 lo1 j tn1 ns nt.
                   u.vs_gas_readings = DROP ns s.vs_gas_readings /\
                   v.vs_gas_readings = DROP nt t0.vs_gas_readings /\
                   (!fuel. gas_event_pad (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
                      (frame_events_rest fuel fr.hfr_source fr.hfr_fn (u with vs_inst_idx := SUC s.vs_inst_idx))
                      u.vs_gas_readings v.vs_gas_readings) /\
                   (u.vs_gas_readings <> [] ==>
                    !k w. step_inst k fr.hfr_source i s = OK w ==>
                      pre = gas_prefix
                        (gas_count_step k fr.hfr_source i s) s.vs_gas_readings) /\
                   (u.vs_gas_readings = [] ==>
                    ?m. pre = s.vs_gas_readings ++ REPLICATE m 0w) /\
                   fmp_handoff_point fr D (p ++ pre) sm1 lo1 fl
                     (DRESTRICT G (COMPL (set i.inst_outputs))) tn1 j b b'
                     (u with vs_inst_idx := SUC s.vs_inst_idx)
                     (v with vs_inst_idx := SUC t0.vs_inst_idx)
             | _ => fmp_handoff_stop_rel D r r')
             (\k. step_inst k fr.hfr_source i s)
             (\k. step_inst k fr.hfr_target i' t0)
Proof
  strip_tac >> rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`fr` |-> `fr`, `observed` |-> `observed`,
    `sp` |-> `sp`, `out` |-> `out`, `rpolicy` |-> `rpolicy`] fmp_handoff_invoke_sites_layout) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`,
    `s`, `t`] mp_tac) >> impl_tac >- metis_tac[] >>
  disch_then (qx_choosel_then [`n`, `t0`, `i'`, `sm0`, `cut`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`n`, `t0`, `i'`] >> simp[] >>
  conj_tac >- metis_tac[] >>
  qx_gen_tac `D1` >> strip_tac >>
  qpat_x_assum `!D. _ ==> runs_rel _ _ _` (qspec_then `D1` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_tac >>
  irule fmp_handoff_runs_rel_mono >> goal_assum (drule_at Any) >>
  rpt gen_tac >> Cases_on `r` >> Cases_on `r'` >> simp[] >> metis_tac[]
QED

Theorem fmp_handoff_invoke_proved:
  fr.hfr_context = observed.cu_context /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_source.ctx_functions = SOME fr.hfr_fn /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fr.hfr_fn out /\
  out.fpo_function = fr.hfr_fn' /\
  fmp_lowering_view fr.hfr_target fr.hfr_fn observed /\
  fmp_stretch_callees fr.hfr_del fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom fr.hfr_fn ==>
  fmp_handoff_invoke fr
Proof
  strip_tac >> PURE_REWRITE_TAC [fmp_handoff_invoke_def] >> rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`fr` |-> `fr`] fmp_handoff_invoke_layout) >>
  impl_tac >- metis_tac[] >>
  disch_then (qspecl_then [`p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then (qx_choosel_then [`n`, `t0`, `i'`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`n`, `t0`, `i'`] >> asm_simp_tac bool_ss []
QED
