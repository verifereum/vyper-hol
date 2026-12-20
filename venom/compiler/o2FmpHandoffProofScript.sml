Theory o2FmpHandoffProof
Ancestors
  o2FrameRunner o2FrameRunnerStatement o2FmpHandoffFrame gasFocusFmpLocalEvents gasEvents o2RunStackEvents
  venomWfProps runInstsProps arithmetic fmpStageOpCode gasEventsFuel gasCount frameContinuationReplay gasOracleReplay stateEquiv
  o2FmpHandoffOrdinary o2FmpHandoffControl o2FmpHandoffInvoke o2FmpHandoffExit
  o2FmpLoweringHandoffDefs o2MiddleStretchDefs ptrSafeRun ptrDiscipline
  o2FmpFrameEntry o2FmpFrameInvariant o2FmpCallEntry o2FmpSourceSites
  o1PassLift o1PassContract o2PassContract decodeStopReach dftGasToListReplay
  contextActiveInstProps dftGasToListReachBoundary ctxLookupAgreeHelpers fmpWfDefs
  fmpStageFocus fmpStageReclaimSound fmpStageRunnerFacts fmpStageFmpStepsCallAbi fmpStageBlockSimCode
  fmpEntryRootPhase fmpAnalysisDefs fmpRestoreCheck venomExecProofs[qualified] venomWf
  venomPassSchedule venomCompilerTypes fmpLowerDefs irSupply rich_list words
  contextCodegenRel passSimulationDefs fmpStageRel o1LowerDloadShared venomExecSemantics venomInst venomState words finite_map list

Theorem fmp_handoff_root_readings[local]:
  (fmp_src_root v fmp gs with vs_gas_readings := rs) = fmp_src_root v fmp rs
Proof
  simp[fmp_src_root_def, venom_state_component_equality]
QED

Theorem fmp_handoff_run_observation[local]:
  (case (r,r') of
     (IntRet ir u, IntRet jr v) =>
       (?ri ss G1 tn1.
          ri.inst_opcode = RET /\ stack_gas_variant fr.hfr_stack ss /\
          active_inst fr.hfr_fn ri u /\
          frame_reachable vr fr.hfr_source ss fr.hfr_params G1 tn1 fr.hfr_fn ri u /\
          ld_memory_agree (fmp_ld_sites fr.hfr_entry_sites)
            (fmp_memory_ceiling fr.hfr_eom fr.hfr_entry_floor) tn1.t_mem u.vs_memory v.vs_memory /\
          ld_shared_agree D u.vs_call_ctx.cc_address tn1
            (u with vs_gas_readings := v.vs_gas_readings) v) /\
       ir.iret_values = jr.iret_values /\
       ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\
       u.vs_returndata = v.vs_returndata
   | _ => fmp_handoff_stop_rel D r r') /\
  (!ir u jr v. r = IntRet ir u /\ r' = IntRet jr v ==>
     u.vs_gas_readings = v.vs_gas_readings) ==>
  fmp_stretch_res D fr.hfr_source vr fr.hfr_eom fr.hfr_entry_sites
    fr.hfr_entry_floor fr.hfr_stack fr.hfr_fn r r'
Proof
  Cases_on `r` >> Cases_on `r'` >> simp[fmp_stretch_res_def, fmp_handoff_stop_rel_def] >>
  strip_tac >>
  `(v with vs_gas_readings := v'.vs_gas_readings) = v` by
    simp[venom_state_component_equality] >>
  gvs[] >> metis_tac[]
QED

Theorem fmp_handoff_frame_run[local]:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fmp_handoff_frame_transport fr /\ fmp_handoff_ordinary fr /\
  fmp_handoff_jump fr /\ fmp_handoff_stop fr /\ fmp_handoff_return fr /\
  fmp_handoff_backward fr /\ fmp_handoff_invoke fr ==>
  !p sm lo G tn i b b' s t.
    (fr.hfr_filling = p ++ s.vs_gas_readings \/
     s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
     EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
    (!fuel. gas_event_pad (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
              (frame_events_rest fuel fr.hfr_source fr.hfr_fn s)
              s.vs_gas_readings t.vs_gas_readings) ==>
      !D. fmp_handoff_point fr D p sm lo fr.hfr_entry_floor G tn i b b' s t ==>
        runs_rel
          (\r r'. (!ir u jr v. r = IntRet ir u /\ r' = IntRet jr v ==>
                     u.vs_gas_readings = v.vs_gas_readings) ==>
                  fmp_stretch_res D fr.hfr_source
                    (fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ s.vs_gas_readings))
                    fr.hfr_eom fr.hfr_entry_sites fr.hfr_entry_floor fr.hfr_stack fr.hfr_fn r r')
          (\k. block_run k fr.hfr_source fr.hfr_fn b s)
          (\k. block_run k fr.hfr_target fr.hfr_fn' b' t)
Proof
  assume_tac (BETA_RULE (Q.INST [
    `Stack` |-> `stack_gas_variant`,
    `Root` |-> `fmp_handoff_root fr`,
    `Reach` |-> `fmp_handoff_reach fr`,
    `Align` |-> `fmp_handoff_align`,
    `Frame` |-> `fmp_handoff_frame fr F`,
    `Point` |-> `fmp_handoff_point fr`,
    `Prefix` |-> `fmp_handoff_prefix fr`,
    `StopRel` |-> `fmp_handoff_stop_rel`,
    `RunFrom` |-> `fmp_handoff_run_from`,
    `root` |-> `fmp_src_root fr.hfr_root fr.hfr_raw_fmp []`,
    `stk` |-> `fr.hfr_stack`,
    `PG` |-> `fr.hfr_params`,
    `X` |-> `fr.hfr_source`,
    `X'` |-> `fr.hfr_target`,
    `fn` |-> `fr.hfr_fn`,
    `fn'` |-> `fr.hfr_fn'`,
    `eb` |-> `fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack`,
    `eom` |-> `fr.hfr_eom`,
    `sm0` |-> `fr.hfr_entry_sites`,
    `fl0` |-> `fr.hfr_entry_floor`,
    `Del` |-> `fr.hfr_del`,
    `gs` |-> `fr.hfr_filling`]
    (INST_TYPE [alpha |-> ``:num``] o2_frame_run))) >>
  strip_tac >>
  `fmp_handoff_run_from = (\C g b s k. block_run k C g b s)` by
    simp[FUN_EQ_THM, fmp_handoff_run_from_def] >>
  qpat_x_assum `_ ==> !p sm lo G tn i b b' s t. _` mp_tac >>
  impl_tac
  >- (PURE_REWRITE_TAC [frame_gas_link_def] >>
      PURE_REWRITE_TAC
        [GSYM fmp_handoff_frame_transport_def, GSYM fmp_handoff_ordinary_def,
         GSYM fmp_handoff_jump_def, GSYM fmp_handoff_stop_def,
         GSYM fmp_handoff_return_def, GSYM fmp_handoff_backward_def,
         GSYM fmp_handoff_invoke_def] >>
      simp[frame_gas_link_def, fmp_handoff_run_from_def, block_run_def, fmp_handoff_prefix_def,
           fmp_handoff_stop_rel_def, fmp_handoff_reach_def, stack_gas_variant_def,
           fmp_handoff_root_readings, fmp_handoff_point_def, fmp_handoff_frame_pre_def,
           fmp_handoff_align_def] >>
      rpt conj_tac >> rpt gen_tac >> EQ_TAC >> strip_tac >>
      fs[contextCodegenRelTheory.active_inst_def] >> metis_tac[]) >>
  disch_then (fn th => qpat_assum `fmp_handoff_run_from = _` (fn eq =>
    rpt gen_tac >>
    qspecl_then [`p`, `sm`, `lo`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`] mp_tac
      (SRULE [eq, fmp_handoff_root_readings] th))) >>
  disch_then assume_tac >> disch_then assume_tac >> qx_gen_tac `D` >> strip_tac >>
  qpat_x_assum `frame_gas_link _ _ _ _ _ _ _ ==> !D. _` mp_tac >>
  impl_tac >- fs[frame_gas_link_def] >>
  disch_then (qspec_then `D` mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >>
  qpat_x_assum `runs_rel _ _ _` (fn th =>
    qabbrev_tac `Obs = ^(hd (snd (strip_comb (concl th))))` >>
    qpat_assum `Abbrev (Obs = _)` (fn eq =>
      assume_tac (ONCE_REWRITE_RULE
        [SYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)] th))) >>
  `!r r'. Obs r r' ==>
     (!ir u jr v. r = IntRet ir u /\ r' = IntRet jr v ==>
        u.vs_gas_readings = v.vs_gas_readings) ==>
     fmp_stretch_res D fr.hfr_source
       (fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ s.vs_gas_readings))
       fr.hfr_eom fr.hfr_entry_sites fr.hfr_entry_floor fr.hfr_stack fr.hfr_fn r r'` by
    (rpt gen_tac >> strip_tac >> strip_tac >>
     irule fmp_handoff_run_observation >>
     Cases_on `r` >> Cases_on `r'` >> fs[Abbr `Obs`] >>
     qexistsl_tac [`ri`, `ss`, `G1`, `tn1`] >> gvs[]) >>
  qpat_x_assum `Abbrev (Obs = _)` kall_tac >>
  fs[runs_rel_def] >>
  rpt strip_tac >>
  qpat_x_assum `!k. terminates (block_run k fr.hfr_target _ _ _) ==> ?k'. _`
    (qspec_then `k` mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `k'` >> gvs[] >>
  metis_tac[]
QED

Theorem fmp_handoff_entry_block:
  fn_entry_state g s /\ first_block_no_phi g ==>
  ?b. lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
      eval_phis s b.bb_instructions = OK s /\ phi_prefix_length b.bb_instructions = 0
Proof
  simp[fn_entry_state_def, first_block_no_phi_def, fn_entry_label_def,
       entry_block_def] >> Cases_on `g.fn_blocks` >> simp[] >> strip_tac >>
  simp[lookup_block_def, FIND_thm] >>
  drule venomExecProofsTheory.eval_phis_no_phis >> disch_then (qspec_then `s` assume_tac) >>
  drule_all venomExecProofsTheory.eval_phis_no_prev >> simp[]
QED

Theorem fmp_handoff_entry_reach[local]:
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t ==>
  !zs. ?ss. stack_gas_variant stk ss /\
    frame_reachable (fmp_src_root vs' fmp (p ++ zs)) X ss PG G tn g ei
      (s with vs_gas_readings := zs)
Proof
  simp[fmp_stretch_entry_def, fmp_handoff_root_readings]
QED

Theorem fmp_handoff_entry_point:
  wf_function fr.hfr_fn /\
  lookup_block s.vs_current_bb fr.hfr_fn.fn_blocks = SOME b /\
  lookup_block t0.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  DRESTRICT fr.hfr_entry_sites {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
    fr.hfr_entry_sites /\
  (!x y. same_after_assigns (REVERSE (TAKE t0.vs_inst_idx b'.bb_instructions)) x y ==>
     eval_operand x t0 = eval_operand y t0) /\
  t0.vs_requests = t.vs_requests /\
  fmp_handoff_frame fr F D0 fr.hfr_entry_sites lo fr.hfr_entry_floor G tn
    (fmp_handoff_align s t0) t0 /\
  fmp_stretch_root D fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom fr.hfr_filling /\
  fmp_stretch_entry D fr.hfr_source (fmp_src_root fr.hfr_root fr.hfr_raw_fmp gs)
    fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom fr.hfr_entry_sites fr.hfr_entry_lo fr.hfr_stack
    fr.hfr_params G tn p fl fr.hfr_fn fr.hfr_fn' i s t ==>
  fmp_handoff_point fr D p fr.hfr_entry_sites lo fr.hfr_entry_floor G tn i b b' s t0
Proof
  strip_tac >>
  drule fmp_handoff_entry_reach >> strip_tac >>
  `active_inst fr.hfr_fn i s /\ fn_entry_state fr.hfr_fn s /\
   LIST_REL (request_agree_except D) s.vs_requests t.vs_requests` by
    fs[fmp_stretch_entry_def, ld_shared_agree_def] >>
  `get_instruction b s.vs_inst_idx = SOME i` by
    metis_tac[wf_function_def, active_inst_lookup_distinct, optionTheory.SOME_11] >>
  `fmp_handoff_frame fr F D fr.hfr_entry_sites lo fr.hfr_entry_floor G tn
     (fmp_handoff_align s t0) t0` by
    (drule fmp_handoff_frame_requests >> simp[fmp_handoff_align_def]) >>
  fs[fmp_handoff_point_def, fmp_handoff_frame_pre_def,
     fmp_handoff_align_def, fmp_handoff_reach_def, fmp_handoff_root_def, fn_entry_state_def] >>
  gen_tac >> qpat_assum `!zs. ?ss. stack_gas_variant _ _ /\ _`
    (qspec_then `zs` strip_assume_tac) >>
  qexists_tac `ss` >> simp[] >>
  irule frame_reachable_after_nonwindow_while_not_decode_stop >> simp[] >>
  metis_tac[]
QED

Theorem fmp_handoff_entry_runs[local]:
  fn_entry_state g s /\ fn_entry_state g' t /\
  lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
  lookup_block t.vs_current_bb g'.fn_blocks = SOME b' /\
  eval_phis (s with vs_gas_readings := rs) b.bb_instructions = OK (s with vs_gas_readings := rs) /\
  eval_phis t b'.bb_instructions = OK t /\
  phi_prefix_length b.bb_instructions = 0 /\ phi_prefix_length b'.bb_instructions = 0 /\
  (!k. exec_block k X' b' t = exec_block k X' b' t0) /\
  runs_rel R (\k. block_run k X g b (s with vs_gas_readings := rs))
             (\k. block_run k X' g' b' t0) ==>
  runs_rel R (\k. run_blocks k X g (s with vs_gas_readings := rs))
             (\k. run_blocks k X' g' t)
Proof
  strip_tac >>
  `!k. run_blocks (SUC k) X g (s with vs_gas_readings := rs) =
       block_run k X g b (s with vs_gas_readings := rs)` by
    (gen_tac >>
     qspecl_then [`k`, `X`, `g`, `s with vs_gas_readings := rs`, `b`,
       `s with vs_gas_readings := rs`] mp_tac run_blocks_block_run >>
     fs[fn_entry_state_def]) >>
  `!k. run_blocks (SUC k) X' g' t = block_run k X' g' b' t0` by
    (gen_tac >> qspecl_then [`k`, `X'`, `g'`, `t`, `b'`, `t`] mp_tac run_blocks_block_run >>
     fs[fn_entry_state_def, block_run_def]) >>
  qpat_x_assum `runs_rel R _ _` (mp_tac o REWRITE_RULE [runs_rel_def]) >>
  simp[runs_rel_def] >> strip_tac >> conj_tac >> gen_tac >> Cases_on `k`
  >- simp[Once run_blocks_def, terminates_def]
  >- (simp[] >> metis_tac[])
  >- simp[Once run_blocks_def, terminates_def] >>
  simp[] >> strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `SUC fuel` >> simp[]
QED

Theorem fmp_handoff_context_empty[local]:
  fmp_stretch_root D X X' vs' fmp eom gs /\ fn_is_context_entry X g /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t ==>
  stk = [] /\ fl = NONE /\ sm = FEMPTY /\ lo = w2n vs'.vs_initial_fmp
Proof
  strip_tac >>
  drule fmp_handoff_entry_reach >> disch_then (qspec_then `[]` strip_assume_tac) >>
  drule_all fmp_stretch_reachable_entry_stack >> disch_then assume_tac >>
  `ss = []` by metis_tac[] >>
  qpat_x_assum `ss = []` SUBST_ALL_TAC >>
  `stk = []` by fs[stack_gas_variant_def] >>
  fs[fmp_stretch_entry_def, fmp_stretch_floor_def] >> gvs[]
QED

Theorem fmp_handoff_initial_frame_layout:
  fmp_stretch_root D X X' vs' fmp eom gs /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t /\
  lookup_function g.fn_name X.ctx_functions = SOME g /\
  lookup_function g.fn_name X'.ctx_functions = SOME g' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp g out /\
  out.fpo_function = g' /\
  fmp_lowering_view X' g observed /\
  fmp_stretch_callees Del X X' vs' fmp eom g /\
  fmp_stage_lowered infos observed.cu_context (FST (fresh_ir_var sp)) g g' /\
  wf_function g' /\ first_block_no_phi g' ==>
  ?b' t0 lo0 fl0.
    lookup_block t.vs_current_bb g'.fn_blocks = SOME b' /\
    lookup_block t0.vs_current_bb g'.fn_blocks = SOME b' /\
    (!k. exec_block k X' b' t = exec_block k X' b' t0) /\
    t0.vs_requests = t.vs_requests /\ t0.vs_gas_readings = t.vs_gas_readings /\
    (!x y. same_after_assigns (REVERSE (TAKE t0.vs_inst_idx b'.bb_instructions)) x y ==>
       eval_operand x t0 = eval_operand y t0) /\
    (fn_is_context_entry X g \/ fl0 = fl) /\
    DRESTRICT sm {key | FST key < fmp_frame_base (w2n fmp) stk} = sm /\
    source_frame_sites (w2n fmp) stk PG G g (s with vs_gas_readings := t.vs_gas_readings) /\
    (t0 = t \/
     ?id bound. get_instruction b' t.vs_inst_idx =
       SOME (mk_inst id INITIAL_FMP [Lit bound] [FST (fresh_ir_var sp)]) /\
       !k. fmp_target_run k X' g'.fn_name t 1 t0) /\
    ?seed.
      (fn_is_context_entry X g ==> fl0 = NONE \/ fl0 = SOME seed) /\
      fmp_focus_rel_at infos observed.cu_context (FST (fresh_ir_var sp)) seed D sm
        (w2n vs'.vs_initial_fmp) (w2n fmp) eom (fmp_frame_base (w2n fmp) stk)
        lo lo0 F g g' PG G tn (s with vs_gas_readings := t.vs_gas_readings) t0 fl0 /\
      fmp_stretch_frame_inv infos observed.cu_context (FST (fresh_ir_var sp)) seed X g g'
        (w2n vs'.vs_initial_fmp) (w2n fmp) eom sm stk fl0 lo lo0
        (s with vs_gas_readings := t.vs_gas_readings)
Proof
  strip_tac >>
  `fn_entry_state g' t` by fs[fmp_stretch_entry_def] >>
  `t.vs_inst_idx = 0` by fs[fn_entry_state_def] >>
  Cases_on `fn_is_context_entry X g`
  >- (drule_all fmp_handoff_context_empty >> strip_tac >>
      qpat_x_assum `stk = []` SUBST_ALL_TAC >>
      qpat_x_assum `fl = NONE` SUBST_ALL_TAC >>
      qpat_x_assum `sm = FEMPTY` SUBST_ALL_TAC >>
      qpat_x_assum `lo = _` SUBST_ALL_TAC >>
      drule_all (SRULE [] (Q.INST [`fmp0` |-> `w2n vs'.vs_initial_fmp`,
        `raw0` |-> `w2n fmp`, `runner` |-> `FST (fresh_ir_var sp)`]
          fmp_stretch_context_entry_sites)) >>
      strip_tac >>
      drule_all (SRULE [] (Q.INST [`fmp0` |-> `w2n vs'.vs_initial_fmp`,
        `raw0` |-> `w2n fmp`, `runner` |-> `FST (fresh_ir_var sp)`]
          fmp_stretch_context_entry_inv)) >>
      disch_then (qx_choosel_then [`n`, `t0`, `lo0`, `fl0`, `lbl`, `b'`]
        (map_every assume_tac o CONJUNCTS)) >>
      `lbl = t.vs_current_bb` by fs[fn_entry_state_def] >>
      qpat_x_assum `lbl = t.vs_current_bb` SUBST_ALL_TAC >>
      `lookup_function g'.fn_name X'.ctx_functions = SOME g'` by
        metis_tac[lookup_function_selected_name] >>
      `!k. exec_block k X' b' t = exec_block k X' b' t0` by
        (gen_tac >> irule fmp_target_run_exec_block >>
         qexistsl_tac [`g'`, `n`, `g'.fn_name`] >> simp[] >>
         fs[wf_function_def, EVERY_MEM] >> gvs[]) >>
      Q.SUBGOAL_THEN `t0 = t \/
       ?id bound. get_instruction b' t.vs_inst_idx =
         SOME (mk_inst id INITIAL_FMP [Lit bound] [FST (fresh_ir_var sp)]) /\
         !k. fmp_target_run k X' g'.fn_name t 1 t0` assume_tac
      >- (qpat_x_assum `n = 0 /\ t0 = t \/ _` strip_assume_tac >>
          gvs[get_instruction_def] >> metis_tac[]) >>
      qexistsl_tac [`b'`, `t0`, `lo0`, `fl0`] >>
      simp[fmp_frame_base_def] >>
      `t0.vs_current_bb = t.vs_current_bb /\ t0.vs_requests = t.vs_requests /\
       t0.vs_gas_readings = t.vs_gas_readings /\
       (!x y. same_after_assigns (REVERSE (TAKE t0.vs_inst_idx b'.bb_instructions)) x y ==>
          eval_operand x t0 = eval_operand y t0)` by
        (qpat_x_assum `n = 0 /\ t0 = t \/ _` strip_assume_tac >>
         gvs[update_var_def, same_after_assigns_def, step_back_assign_def, mk_inst_def] >>
         rpt gen_tac >> Cases_on `x` >> Cases_on `y` >>
         simp[step_back_assign_def, mk_inst_def] >> BasicProvers.every_case_tac >> fs[]) >>
      simp[] >> qexists_tac `lo0` >> simp[] >>
      fs[fmp_stretch_frame_inv_def] >>
      Cases_on `fmp_stage_entry_phase infos observed.cu_context g s.vs_current_bb s.vs_inst_idx` >> gvs[] >> simp[fmp_sites_ok_def, FLOOKUP_EMPTY]) >>
  drule_all (SRULE [] (Q.INST [`fmp0` |-> `w2n vs'.vs_initial_fmp`,
    `raw0` |-> `w2n fmp`] fmp_stretch_internal_entry)) >>
  disch_then (qx_choose_then `infos1` strip_assume_tac) >>
  `infos1 = infos` by fs[fmp_stage_lowered_def] >>
  qpat_x_assum `infos1 = infos` SUBST_ALL_TAC >>
  drule_all fmp_stretch_internal_entry_sites >> strip_tac >>
  drule_all fmp_handoff_entry_block >> strip_tac >>
  qexistsl_tac [`b`, `t`, `lo`, `fl`] >>
  simp[same_after_assigns_def, source_frame_sites_readings] >>
  drule_all (SRULE [] (Q.INST [`fmp0` |-> `w2n vs'.vs_initial_fmp`,
    `raw0` |-> `w2n fmp`, `infos` |-> `infos`, `ctx` |-> `observed.cu_context`,
    `runner` |-> `FST (fresh_ir_var sp)`,
    `seed` |-> `case fl of NONE => w2n vs'.vs_initial_fmp | SOME n => n`]
      fmp_stretch_internal_entry_inv)) >>
  strip_tac >> simp[] >>
  qexists_tac `case fl of NONE => w2n vs'.vs_initial_fmp | SOME seed => seed` >>
  simp[]
QED

Theorem fmp_handoff_initial_frame[local]:
  fmp_stretch_root D X X' vs' fmp eom gs /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t /\
  lookup_function g.fn_name X.ctx_functions = SOME g /\
  lookup_function g.fn_name X'.ctx_functions = SOME g' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp g out /\
  out.fpo_function = g' /\
  fmp_lowering_view X' g observed /\
  fmp_stretch_callees Del X X' vs' fmp eom g /\
  fmp_stage_lowered infos observed.cu_context (FST (fresh_ir_var sp)) g g' /\
  wf_function g' /\ first_block_no_phi g' ==>
  ?b' t0 lo0 fl0.
    lookup_block t.vs_current_bb g'.fn_blocks = SOME b' /\
    lookup_block t0.vs_current_bb g'.fn_blocks = SOME b' /\
    (!k. exec_block k X' b' t = exec_block k X' b' t0) /\
    t0.vs_requests = t.vs_requests /\ t0.vs_gas_readings = t.vs_gas_readings /\
    (!x y. same_after_assigns (REVERSE (TAKE t0.vs_inst_idx b'.bb_instructions)) x y ==>
       eval_operand x t0 = eval_operand y t0) /\
    (fn_is_context_entry X g \/ fl0 = fl) /\
    DRESTRICT sm {key | FST key < fmp_frame_base (w2n fmp) stk} = sm /\
    source_frame_sites (w2n fmp) stk PG G g (s with vs_gas_readings := t.vs_gas_readings) /\
    ?seed.
      (fn_is_context_entry X g ==> fl0 = NONE \/ fl0 = SOME seed) /\
      fmp_focus_rel_at infos observed.cu_context (FST (fresh_ir_var sp)) seed D sm
        (w2n vs'.vs_initial_fmp) (w2n fmp) eom (fmp_frame_base (w2n fmp) stk)
        lo lo0 F g g' PG G tn (s with vs_gas_readings := t.vs_gas_readings) t0 fl0 /\
      fmp_stretch_frame_inv infos observed.cu_context (FST (fresh_ir_var sp)) seed X g g'
        (w2n vs'.vs_initial_fmp) (w2n fmp) eom sm stk fl0 lo lo0
        (s with vs_gas_readings := t.vs_gas_readings)
Proof
  strip_tac >> drule_all fmp_handoff_initial_frame_layout >> metis_tac[]
QED

Theorem fmp_handoff_prefix_exec:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  fmp_handoff_prefix fr b' t n v c ==>
  !k. exec_block k fr.hfr_target b' t = exec_block k fr.hfr_target b' v
Proof
  simp[fmp_handoff_prefix_def] >> strip_tac >> gen_tac >>
  qpat_x_assum `!k. fmp_target_run _ _ _ _ _ _` (qspec_then `k` mp_tac) >>
  simp[fmp_target_run_def] >> strip_tac >> gvs[] >>
  mp_tac (Q.SPECL [`TAKE n (DROP t.vs_inst_idx b'.bb_instructions)`,
    `k`,`fr.hfr_target`,`b'`,`t`,`t.vs_inst_idx`,`t1`]
    exec_block_skip_prefix_non_invoke) >>
  simp[LENGTH_TAKE,LENGTH_DROP,EL_TAKE,EL_DROP,venom_state_component_equality,ADD_COMM]
QED

Theorem fmp_handoff_prefix_silent_events:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  lookup_block v.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  fmp_handoff_prefix fr b' t n v 0 ==>
  !k. frame_events_rest k fr.hfr_target fr.hfr_fn' t =
      frame_events_rest k fr.hfr_target fr.hfr_fn' v
Proof
  strip_tac >> gen_tac >> simp[frame_events_rest_def] >>
  `exec_block k fr.hfr_target b' t = exec_block k fr.hfr_target b' v` by
     metis_tac[fmp_handoff_prefix_exec] >>
  simp[] >> irule fmp_target_run_gas_events >>
  qexistsl_tac [`fr.hfr_fn'`,`n`,`fr.hfr_fn'.fn_name`] >>
  fs[fmp_handoff_prefix_def,EVERY_MEM,FILTER_EQ_NIL]
QED

Theorem fmp_handoff_terminator_events:
  wf_function fr.hfr_fn /\ pre_fmp_opcode i.inst_opcode /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\ is_terminator i.inst_opcode ==>
  !k. gas_events_block k fr.hfr_target fr.hfr_fn'.fn_name b' t = []
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  drule_all fmp_handoff_restore_prefix >> strip_tac >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  `~MEM i.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM; GAS]` by
    (strip_tac >> gvs[is_terminator_def, MEM]) >>
  `get_instruction b' t1.vs_inst_idx = SOME i` by
    (qpat_x_assum `fmp_handoff_frame_pre fr T _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[fmp_handoff_frame_pre_def,fmp_handoff_frame_def,fmp_focus_rel_at_def] >>
     strip_tac >>
     mp_tac (Q.INST [`restored` |-> `T`,`fn` |-> `fr.hfr_fn`,`fn'` |-> `fr.hfr_fn'`,
       `inst` |-> `i`,`s` |-> `fmp_handoff_align s t`,`t` |-> `t1`,
       `infos` |-> `fr.hfr_infos`,`ctx` |-> `fr.hfr_context`,`runner` |-> `fr.hfr_runner`,
       `seed` |-> `seed`,`sm` |-> `sm1`,`fmp0` |-> `w2n fr.hfr_root.vs_initial_fmp`,
       `raw0` |-> `w2n fr.hfr_raw_fmp`,`eb` |-> `fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack`,
       `elo` |-> `fr.hfr_entry_lo`,`lo` |-> `cut`,`PG` |-> `fr.hfr_params`,`G` |-> `G`,
       `tv` |-> `tn.t_var`] fmp_frame_target_fetch_at) >>
     impl_tac >- fs[MEM] >>
     simp[] >> metis_tac[]) >>
  gen_tac >>
  `gas_events_block k fr.hfr_target fr.hfr_fn'.fn_name b' t =
    gas_events_block k fr.hfr_target fr.hfr_fn'.fn_name b' t1` by
    (irule fmp_target_run_gas_events >> qexistsl_tac [`fr.hfr_fn'`,`n`,`fr.hfr_fn'.fn_name`] >>
     fs[fmp_handoff_prefix_def,EVERY_MEM,FILTER_EQ_NIL]) >>
  fs[MEM] >> simp[Once gas_events_block_def,gas_events_step_def] >>
  Cases_on `step_inst k fr.hfr_target i t1` >> simp[]
QED

Theorem fmp_handoff_ordinary_events:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  ?n v sm1 lo1 j.
    fmp_handoff_prefix fr b' t n v (if i.inst_opcode = GAS then 1 else 0) /\
    fmp_handoff_point fr D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0)
                       t.vs_gas_readings)
      sm1 lo1 fl (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v /\
    !k. frame_events_rest k fr.hfr_target fr.hfr_fn' t =
        gas_events_step k fr.hfr_source fr.hfr_fn.fn_name i s ++
        frame_events_rest k fr.hfr_target fr.hfr_fn' v
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `fr.hfr_fn'.fn_name = fr.hfr_fn.fn_name` by metis_tac[lookup_function_selected_name] >>
  `lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b'` by fs[fmp_handoff_point_def] >>
  Cases_on `i.inst_opcode = GAS`
  >- (mp_tac fmp_handoff_kept_ordinary_layout >>
      simp[] >> strip_tac >>
      qexistsl_tac [`1`,`v`,`sm1`,`lo1`,`j`] >> simp[] >>
      `lookup_block v.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b'` by fs[fmp_handoff_point_def] >>
      gen_tac >> simp[frame_events_rest_def] >>
      `exec_block k fr.hfr_target b' t = exec_block k fr.hfr_target b' v` by
        metis_tac[fmp_handoff_prefix_exec] >>
      `?a. step_inst k fr.hfr_target i t = OK a /\
          v = a with vs_inst_idx := SUC t.vs_inst_idx` by
        (qpat_x_assum `fmp_handoff_prefix fr b' t 1 v 1`
           (mp_tac o REWRITE_RULE [fmp_handoff_prefix_def]) >>
         disch_then (qspec_then `k` mp_tac o CONJUNCT1) >>
         simp[fmp_target_run_def] >> strip_tac >> gvs[] >>
         `EL t.vs_inst_idx b'.bb_instructions = i` by
           (qpat_x_assum `get_instruction b' t.vs_inst_idx = SOME i` mp_tac >>
            simp[get_instruction_def]) >>
         gvs[run_insts_singleton,ADD1]) >>
      drule_all gas_events_block_nonterminator >>
      simp[gas_events_step_def]) >>
  mp_tac (Q.INST [`fr` |-> `fr`] fmp_handoff_ordinary_proved) >>
  impl_tac >- simp[] >> simp[fmp_handoff_ordinary_def] >>
  disch_then (qspecl_then [`D`,`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`,`u`] mp_tac) >>
  simp[] >> disch_then strip_assume_tac >>
  qexistsl_tac [`n`,`v`,`sm1`,`lo1`,`j`] >> simp[] >>
  `lookup_block v.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b'` by fs[fmp_handoff_point_def] >>
  simp[gas_events_step_def] >> metis_tac[fmp_handoff_prefix_silent_events]
QED

Theorem frame_events_rest_step:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\ ~is_terminator i.inst_opcode ==>
  frame_events_rest k C fn s = gas_events_step k C fn.fn_name i s ++
    (case step_inst k C i s of
       OK u => frame_events_rest k C fn (u with vs_inst_idx := SUC s.vs_inst_idx)
     | _ => [])
Proof
  strip_tac >> Cases_on `step_inst k C i s`
  >- (drule_all gas_events_current_nonterminator >> simp[GSYM frame_events_rest_def]) >>
  simp[frame_events_rest_def,Once gas_events_block_def,Once exec_block_def]
QED

Theorem frame_events_rest_normal_stable:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  terminates (block_run k C fn b s) /\ k <= m ==>
  frame_events_rest m C fn s = frame_events_rest k C fn s
Proof
  strip_tac >> `!err. exec_block k C b s <> Error err` by
    (rpt strip_tac >> fs[block_run_def,terminates_def]) >>
  mp_tac (Q.SPECL [`k`,`C`,`fn.fn_name`,`b`,`s`,`m`] (cj 2 gas_events_fuel_extension)) >>
  simp[] >> strip_tac >> simp[frame_events_rest_def] >>
  Cases_on `exec_block k C b s` >> fs[block_run_def,terminates_def] >>
  Cases_on `v.vs_halted` >> simp[] >>
  `!err. run_blocks k C fn v <> Error err` by (rpt strip_tac >> fs[]) >>
  metis_tac[cj 3 gas_events_fuel_extension]
QED

Theorem frame_events_rest_invoke_prefix:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\ i.inst_opcode = INVOKE /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME b' /\
  get_instruction b' t.vs_inst_idx = SOME i' /\ i'.inst_opcode = INVOKE /\
  (?kt extra. gas_events_step kt X' fn'.fn_name i' t =
     FILTER (\e. ~del e) (gas_events_step k X fn.fn_name i s) ++ extra) /\
  (!u. step_inst k X i s = OK u ==> ?v.
    step_inst k X' i' t = OK v /\
    gas_events_step k X' fn'.fn_name i' t =
      FILTER (\e. ~del e) (gas_events_step k X fn.fn_name i s) /\
    ?kt extra. frame_events_rest kt X' fn' (v with vs_inst_idx := SUC t.vs_inst_idx) =
      FILTER (\e. ~del e)
        (frame_events_rest k X fn (u with vs_inst_idx := SUC s.vs_inst_idx)) ++ extra) ==>
  ?kt extra. frame_events_rest kt X' fn' t =
    FILTER (\e. ~del e) (frame_events_rest k X fn s) ++ extra
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `~is_terminator i.inst_opcode /\ ~is_terminator i'.inst_opcode` by simp[is_terminator_def] >>
  `frame_events_rest k X fn s = gas_events_step k X fn.fn_name i s ++
    (case step_inst k X i s of
       OK u => frame_events_rest k X fn (u with vs_inst_idx := SUC s.vs_inst_idx)
     | _ => [])` by metis_tac[frame_events_rest_step] >>
  `!j. frame_events_rest j X' fn' t = gas_events_step j X' fn'.fn_name i' t ++
    (case step_inst j X' i' t of
        OK u => frame_events_rest j X' fn' (u with vs_inst_idx := SUC t.vs_inst_idx)
      | _ => [])` by metis_tac[frame_events_rest_step] >>
  Cases_on `step_inst k X i s`
  >- (rename1 `step_inst k X i s = OK u` >>
      qpat_x_assum `!w. OK u = OK w ==> _` (qspec_then `u` mp_tac) >>
      simp[] >> strip_tac >>
      qexists_tac `MAX k kt` >>
      mp_tac (Q.SPECL [`k`,`X'`,`fn'.fn_name`,`i'`,`t`,`MAX k kt`]
        (cj 1 gas_events_fuel_extension)) >> simp[] >> strip_tac >>
      mp_tac (Q.INST [`n` |-> `kt`,`m` |-> `MAX k kt`,
         `s` |-> `v with vs_inst_idx := SUC t.vs_inst_idx`,`func` |-> `fn'`,`ctx` |-> `X'`]
         gas_events_current_fuel_prefix) >>
      simp[GSYM frame_events_rest_def,FILTER_APPEND] >> metis_tac[APPEND_ASSOC]) >>
  qpat_x_assum `?kt extra. _` (qx_choosel_then [`kt`,`extra`] strip_assume_tac) >>
  fs[] >> qexists_tac `kt` >> simp[APPEND_ASSOC]
QED

Theorem fmp_handoff_invoke_event_step:
  fr.hfr_context = observed.cu_context /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_source.ctx_functions = SOME fr.hfr_fn /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fr.hfr_fn out /\
  out.fpo_function = fr.hfr_fn' /\ fmp_lowering_view fr.hfr_target fr.hfr_fn observed /\
  fmp_stretch_callees fr.hfr_del fr.hfr_source fr.hfr_target fr.hfr_root
    fr.hfr_raw_fmp fr.hfr_eom fr.hfr_fn /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\ i.inst_opcode = INVOKE /\
  del = (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e) /\
  frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling p s t /\
  (!pr sm1 lo1 G1 tn1 j w z.
    fmp_handoff_point fr D pr sm1 lo1 fl G1 tn1 j b b' w z /\
    w.vs_inst_idx = SUC s.vs_inst_idx /\
    frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling pr w z ==>
    (?kt extra. frame_events_rest kt fr.hfr_target fr.hfr_fn' z =
       FILTER (\e. ~del e) (frame_events_rest k fr.hfr_source fr.hfr_fn w) ++ extra) /\
    (!kt. ((?ir u. block_run k fr.hfr_source fr.hfr_fn b w = IntRet ir u) \/
           (?u. block_run k fr.hfr_source fr.hfr_fn b w = Halt u)) /\
          ((?ir v. block_run kt fr.hfr_target fr.hfr_fn' b' z = IntRet ir v) \/
           (?v. block_run kt fr.hfr_target fr.hfr_fn' b' z = Halt v)) ==>
          frame_events_rest kt fr.hfr_target fr.hfr_fn' z =
            FILTER (\e. ~del e) (frame_events_rest k fr.hfr_source fr.hfr_fn w))) ==>
  (?kt extra. frame_events_rest kt fr.hfr_target fr.hfr_fn' t =
     FILTER (\e. ~del e) (frame_events_rest k fr.hfr_source fr.hfr_fn s) ++ extra) /\
  (!kt. ((?ir u. block_run k fr.hfr_source fr.hfr_fn b s = IntRet ir u) \/
         (?u. block_run k fr.hfr_source fr.hfr_fn b s = Halt u)) /\
        ((?ir v. block_run kt fr.hfr_target fr.hfr_fn' b' t = IntRet ir v) \/
         (?v. block_run kt fr.hfr_target fr.hfr_fn' b' t = Halt v)) ==>
        frame_events_rest kt fr.hfr_target fr.hfr_fn' t =
          FILTER (\e. ~del e) (frame_events_rest k fr.hfr_source fr.hfr_fn s))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `del = _` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`fr` |-> `fr`,`observed` |-> `observed`,`sp` |-> `sp`,
      `rpolicy` |-> `rpolicy`,`out` |-> `out`] fmp_handoff_invoke_sites_events) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`] mp_tac) >>
  impl_tac >- (conj_tac >- metis_tac[] >> fs[frame_gas_link_def]) >>
  disch_then (qx_choosel_then [`n`,`t0`,`i'`,`sm0`,`cut`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!D. fmp_handoff_point _ D _ _ _ _ _ _ _ _ _ _ _ ==> _`
    (qspec_then `D` mp_tac) >> simp[] >> strip_tac >>
  `lookup_block s.vs_current_bb fr.hfr_fn.fn_blocks = SOME b /\
   get_instruction b s.vs_inst_idx = SOME i /\
   lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b'` by fs[fmp_handoff_point_def] >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
    lookup_block t0.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b'` by
      metis_tac[lookup_function_selected_name] >>
  `!kt. frame_events_rest kt fr.hfr_target fr.hfr_fn' t =
        frame_events_rest kt fr.hfr_target fr.hfr_fn' t0` by metis_tac[fmp_handoff_prefix_silent_events] >>
  `!kt. block_run kt fr.hfr_target fr.hfr_fn' b' t =
        block_run kt fr.hfr_target fr.hfr_fn' b' t0` by
    (gen_tac >> simp[block_run_def] >> metis_tac[fmp_handoff_prefix_exec]) >>
  `!j. block_run j fr.hfr_source fr.hfr_fn b s = (case step_inst j fr.hfr_source i s of
      OK u => block_run j fr.hfr_source fr.hfr_fn b (u with vs_inst_idx := SUC s.vs_inst_idx) | r => r)` by
    metis_tac[block_run_invoke] >>
  `!j. block_run j fr.hfr_target fr.hfr_fn' b' t0 = (case step_inst j fr.hfr_target i' t0 of
      OK v => block_run j fr.hfr_target fr.hfr_fn' b' (v with vs_inst_idx := SUC t0.vs_inst_idx) | r => r)` by
    metis_tac[block_run_invoke] >>
  qpat_x_assum `runs_rel _ _ _` (qspec_then `k` mp_tac o CONJUNCT1 o REWRITE_RULE [runs_rel_def]) >>
  simp[] >>
  Cases_on `step_inst k fr.hfr_source i s` >>
  simp[terminates_def] >-
  (Cases_on `step_inst k fr.hfr_target i' t0` >> simp[terminates_def,fmp_handoff_stop_rel_def] >>
   strip_tac >> rename1 `step_inst k fr.hfr_source i s = OK u` >>
   rename1 `step_inst k fr.hfr_target i' t0 = OK v` >>
   `frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
      fr.hfr_source fr.hfr_fn fr.hfr_filling (p ++ pre)
      (u with vs_inst_idx := SUC s.vs_inst_idx) (v with vs_inst_idx := SUC t0.vs_inst_idx)` by
    (qpat_assum `frame_gas_link _ _ _ _ _ _ _` (map_every assume_tac o CONJUNCTS o REWRITE_RULE [frame_gas_link_def]) >>
     simp_tac (srw_ss()) [frame_gas_link_def] >> conj_tac >-
     (irule frame_filling_extend >> qexists_tac `s.vs_gas_readings` >>
      conj_tac >- first_assum ACCEPT_TAC >>
      Cases_on `u.vs_gas_readings = []` >- metis_tac[] >>
      `pre = gas_prefix (gas_count_step k fr.hfr_source i s) s.vs_gas_readings` by metis_tac[] >>
      `u.vs_gas_readings = DROP (gas_count_step k fr.hfr_source i s) s.vs_gas_readings` by
        (mp_tac (Q.SPECL [`k`,`fr.hfr_source`,`i`,`s`] (cj 1 gas_count_suffix)) >> simp[gas_count_suffix_def]) >>
      `gas_count_step k fr.hfr_source i s < LENGTH s.vs_gas_readings` by
        (qpat_assum `u.vs_gas_readings = DROP (gas_count_step _ _ _ _) _` (fn th =>
          qpat_assum `u.vs_gas_readings <> []` (mp_tac o REWRITE_RULE [th,DROP_EQ_NIL])) >> decide_tac) >>
      qpat_assum `u.vs_gas_readings = DROP (gas_count_step _ _ _ _) _` (PURE_REWRITE_TAC o single) >>
      simp[gas_prefix_def,TAKE_APPEND1,TAKE_DROP]) >>
     first_assum ACCEPT_TAC) >>
   qpat_x_assum `!pr sm1 lo1 G1 tn1 j w z. _ ==> _`
     (qspecl_then [`p ++ pre`,`sm0`,`lo1`,`DRESTRICT G (COMPL (set i.inst_outputs))`,`tn1`,`j`,
       `u with vs_inst_idx := SUC s.vs_inst_idx`,`v with vs_inst_idx := SUC t0.vs_inst_idx`] mp_tac) >>
   simp[] >> disch_then (CONJUNCTS_THEN2 (qx_choosel_then [`kcont`,`extra`] assume_tac) assume_tac) >>
   conj_tac >- (mp_tac (Q.INST [`t` |-> `t0`,`s` |-> `s`,`del` |-> `\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e`,`k` |-> `k`,`b` |-> `b`,`b'` |-> `b'`,`i` |-> `i`,`i'` |-> `i'`,
       `X` |-> `fr.hfr_source`,`X'` |-> `fr.hfr_target`,`fn` |-> `fr.hfr_fn`,`fn'` |-> `fr.hfr_fn'`]
       frame_events_rest_invoke_prefix) >> simp[] >> metis_tac[]) >>
   rpt strip_tac >>
   `step_inst kt fr.hfr_target i' t0 = OK v` by
       (`!e. block_run kt fr.hfr_target fr.hfr_fn' b' t0 <> Error e` by metis_tac[exec_result_distinct] >>
        drule_all block_run_head >> strip_tac >>
        mp_tac (Q.INST [`n` |-> `k`,`m` |-> `kt`,`C` |-> `fr.hfr_target`,
          `i` |-> `i'`,`s` |-> `t0`] step_inst_terminates_unique) >>
        Cases_on `step_inst kt fr.hfr_target i' t0` >> fs[terminates_def]) >>
   `gas_events_step kt fr.hfr_target fr.hfr_fn'.fn_name i' t0 =
      FILTER (\e. ~(FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e))
         (gas_events_step k fr.hfr_source fr.hfr_fn.fn_name i s)` by
     (qpat_assum `!ks kt. _ ==> gas_events_step _ _ _ _ _ = _` (qspecl_then [`k`,`kt`] mp_tac) >> simp[]) >>
   mp_tac (Q.INST [`s` |-> `s`,`fn` |-> `fr.hfr_fn`,`C` |-> `fr.hfr_source`,`b` |-> `b`,`i` |-> `i`,`k` |-> `k`] frame_events_rest_step) >>
   mp_tac (Q.INST [`s` |-> `t0`,`fn` |-> `fr.hfr_fn'`,`C` |-> `fr.hfr_target`,`b` |-> `b'`,`i` |-> `i'`,`k` |-> `kt`] frame_events_rest_step) >>
   simp[is_terminator_def,FILTER_APPEND] >> rpt strip_tac >> simp[] >>
   fs[] >>
   qpat_assum `!kt. _ ==> frame_events_rest kt _ _ _ = _` (qspec_then `kt` mp_tac) >> simp[] >> metis_tac[])
  >- (Cases_on `step_inst k fr.hfr_target i' t0` >> simp[terminates_def,fmp_handoff_stop_rel_def] >>
      strip_tac >> rename1 `step_inst k fr.hfr_target i' t0 = Halt v0` >>
      conj_tac >- (mp_tac (Q.INST [`t` |-> `t0`,`s` |-> `s`,`del` |-> `\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e`,`k` |-> `k`,`b` |-> `b`,`b'` |-> `b'`,`i` |-> `i`,`i'` |-> `i'`,`X` |-> `fr.hfr_source`,
        `X'` |-> `fr.hfr_target`,`fn` |-> `fr.hfr_fn`,`fn'` |-> `fr.hfr_fn'`]
        frame_events_rest_invoke_prefix) >> simp[] >> metis_tac[]) >>
      rpt strip_tac >>
      `step_inst kt fr.hfr_target i' t0 = Halt v0` by
       (`!e. block_run kt fr.hfr_target fr.hfr_fn' b' t0 <> Error e` by metis_tac[exec_result_distinct] >>
        drule_all block_run_head >> strip_tac >>
        mp_tac (Q.INST [`n` |-> `k`,`m` |-> `kt`,`C` |-> `fr.hfr_target`,
          `i` |-> `i'`,`s` |-> `t0`] step_inst_terminates_unique) >>
        Cases_on `step_inst kt fr.hfr_target i' t0` >> fs[terminates_def]) >>
      mp_tac (Q.INST [`s` |-> `s`,`fn` |-> `fr.hfr_fn`,`C` |-> `fr.hfr_source`,`b` |-> `b`,`i` |-> `i`,`k` |-> `k`] frame_events_rest_step) >>
      mp_tac (Q.INST [`s` |-> `t0`,`fn` |-> `fr.hfr_fn'`,`C` |-> `fr.hfr_target`,`b` |-> `b'`,`i` |-> `i'`,`k` |-> `kt`] frame_events_rest_step) >>
      qpat_assum `!ks kt. _ ==> gas_events_step _ _ _ _ _ = _` (qspecl_then [`k`,`kt`] mp_tac) >>
      simp[is_terminator_def])
  >- (rpt strip_tac >>
      mp_tac (Q.INST [`t` |-> `t0`,`s` |-> `s`,`del` |-> `\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e`,`k` |-> `k`,`b` |-> `b`,`b'` |-> `b'`,`i` |-> `i`,`i'` |-> `i'`,`X` |-> `fr.hfr_source`,
    `X'` |-> `fr.hfr_target`,`fn` |-> `fr.hfr_fn`,`fn'` |-> `fr.hfr_fn'`]
    frame_events_rest_invoke_prefix) >> simp[] >> metis_tac[])
  >- (rpt strip_tac >> Cases_on `step_inst k fr.hfr_target i' t0` >> fs[fmp_handoff_stop_rel_def]) >>
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `t0`,`s` |-> `s`,`del` |-> `\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e`,`k` |-> `k`,`b` |-> `b`,`b'` |-> `b'`,`i` |-> `i`,`i'` |-> `i'`,`X` |-> `fr.hfr_source`,
    `X'` |-> `fr.hfr_target`,`fn` |-> `fr.hfr_fn`,`fn'` |-> `fr.hfr_fn'`]
    frame_events_rest_invoke_prefix) >> simp[] >> metis_tac[]

QED

Theorem fmp_handoff_point_readings:
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t ==>
  !zs. fmp_handoff_point fr D p sm lo fl G tn i b b'
     (s with vs_gas_readings := zs) t
Proof
  simp[fmp_handoff_point_def,fmp_handoff_align_def,venom_state_component_equality]
QED

Theorem gas_events_blocks_no_entry:
  ~( ?t. enters_block fn s t) ==> gas_events_blocks k C fn s = []
Proof
  Cases_on `k` >> simp[Once gas_events_blocks_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >>
  simp[enters_block_def] >> Cases_on `eval_phis s x.bb_instructions` >>
  simp[] >> metis_tac[]
QED

Theorem frame_handoff_jump_events:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  (!k. exec_block k C b s = OK u) /\ ~u.vs_halted /\
  (!k. gas_events_block k C fn.fn_name b s = []) /\
  enters_block fn u v ==>
  frame_events_rest 0 C fn s = [] /\
  (!k. frame_events_rest (SUC k) C fn s = frame_events_rest k C fn v)
Proof
  strip_tac >> conj_tac >- simp[frame_events_rest_def,Once gas_events_blocks_def] >>
  gen_tac >> CONV_TAC (LHS_CONV (REWR_CONV frame_events_rest_def)) >>
  simp[] >> metis_tac[cj 1 frame_entered_events_return]
QED

Theorem fmp_handoff_plain_event_step:
  lookup_function fr.hfr_fn.fn_name fr.hfr_source.ctx_functions = SOME fr.hfr_fn /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\ wf_function fr.hfr_fn' /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  fmp_handoff_jump fr /\ fmp_handoff_stop fr /\ fmp_handoff_return fr /\
  del = (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e) /\
  (!m bs bt w z. E m bs bt w z <=>
    (?kt extra. frame_events_rest kt fr.hfr_target fr.hfr_fn' z =
       FILTER (\e. ~del e) (frame_events_rest m fr.hfr_source fr.hfr_fn w) ++ extra) /\
    (!kt. ((?ir u. block_run m fr.hfr_source fr.hfr_fn bs w = IntRet ir u) \/
           (?u. block_run m fr.hfr_source fr.hfr_fn bs w = Halt u)) /\
          ((?ir v. block_run kt fr.hfr_target fr.hfr_fn' bt z = IntRet ir v) \/
           (?v. block_run kt fr.hfr_target fr.hfr_fn' bt z = Halt v)) ==>
          frame_events_rest kt fr.hfr_target fr.hfr_fn' z =
            FILTER (\e. ~del e) (frame_events_rest m fr.hfr_source fr.hfr_fn w))) /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling p s t /\ i.inst_opcode <> INVOKE /\
  (!m pr sm1 lo1 fl1 G1 tn1 j bs bt w z.
    (m < k \/ m = k /\ LENGTH bs.bb_instructions - w.vs_inst_idx <
                          LENGTH b.bb_instructions - s.vs_inst_idx) /\
    fmp_handoff_point fr D pr sm1 lo1 fl1 G1 tn1 j bs bt w z /\
    frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling pr w z ==>
    E m bs bt w z) ==>
  E k b b' s t
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!m bs bt w z. E m bs bt w z <=> _` (fn th => REWRITE_TAC [th]) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def,fmp_handoff_frame_pre_def]) >>
  `~s.vs_halted /\ active_inst fr.hfr_fn i s` by
    (qpat_assum `active_inst _ _ _` mp_tac >> fs[fmp_handoff_align_def,active_inst_def] >> metis_tac[]) >>
  `wf_function fr.hfr_fn /\ fn_inst_wf fr.hfr_fn /\ pre_fmp_syntax_ok fr.hfr_fn` by
    (qpat_assum `fmp_handoff_root fr D` (assume_tac o REWRITE_RULE [fmp_handoff_root_def]) >>
     `MEM fr.hfr_fn fr.hfr_source.ctx_functions` by metis_tac[lookup_function_MEM] >>
     metis_tac[fmp_stretch_source_sites_static]) >>
  `MEM i (fn_insts fr.hfr_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `inst_wf i` by (qpat_assum `fn_inst_wf _` (mp_tac o REWRITE_RULE [fmpStepStructuralTheory.fn_inst_wf_fn_insts,EVERY_MEM]) >> simp[]) >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  `i.inst_opcode = GAS ==> ?u. step_inst 0 fr.hfr_source i s = OK u` by
    (strip_tac >> `LENGTH i.inst_outputs = 1` by fs[inst_wf_def] >>
     Cases_on `i.inst_outputs` >> fs[] >> Cases_on `s.vs_gas_readings` >>
     simp[Once step_inst_def,step_inst_base_opcode_eqs,exec_gas_def]) >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
     (map_every assume_tac o CONJUNCTS o REWRITE_RULE [frame_gas_link_def]) >>
  Cases_on `decode_stop G tn fr.hfr_fn s \/ in_revert_forward fr.hfr_fn s`
  >- (`gas_events_block k fr.hfr_source fr.hfr_fn.fn_name b s = []` by
         (mp_tac (Q.INST [`C` |-> `fr.hfr_source`,`fn` |-> `fr.hfr_fn`] frame_corridor_read_free) >>
          impl_tac >- asm_rewrite_tac[] >> metis_tac[gas_events_length,LENGTH_NIL]) >>
      mp_tac (Q.INST [`C` |-> `fr.hfr_source`,`fn` |-> `fr.hfr_fn`] frame_abort_corridor) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (CONJUNCTS_THEN2 (K ALL_TAC) strip_assume_tac)
      >- (qpat_assum `!j. exec_block j fr.hfr_source b s = Abort _ _` (qspec_then `k` assume_tac) >>
          `frame_events_rest k fr.hfr_source fr.hfr_fn s = []` by simp[frame_events_rest_def] >>
          simp[block_run_def] >> qexists_tac `0` >> simp[]) >>
      qpat_assum `!j. ~terminates (exec_block j fr.hfr_source b s)` (qspec_then `k` mp_tac) >>
      Cases_on `exec_block k fr.hfr_source b s` >> simp[terminates_def] >>
      `frame_events_rest k fr.hfr_source fr.hfr_fn s = []` by simp[frame_events_rest_def] >>
      simp[block_run_def] >> qexists_tac `0` >> simp[]) >>
  qpat_assum `~(decode_stop G tn fr.hfr_fn s \/ in_revert_forward fr.hfr_fn s)`
    (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
  `lift_result
       (\u v. v = u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings)
       (\u v. v = u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings)
       (\u v. v = u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings)
       (step_inst 0 fr.hfr_source i (fmp_handoff_align s t)) (step_inst 0 fr.hfr_source i s)` by
    (simp[fmp_handoff_align_def] >> irule frame_local_replay >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`b`,`del`,`fr.hfr_fn`,`fr.hfr_filling`,`p`] >> simp[]) >>
  Cases_on `step_inst 0 fr.hfr_source i (fmp_handoff_align s t)` >>
  Cases_on `step_inst 0 fr.hfr_source i s` >>
  qpat_x_assum `lift_result _ _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [lift_result_def]) >>
  qpat_assum `i.inst_opcode <> INVOKE` (fn ni =>
    qpat_assum `step_inst 0 fr.hfr_source i s = _` (fn th =>
      let val res = rhs (concl th) val eq = MATCH_MP step_inst_non_invoke ni in
        sg `!fuel. step_inst fuel fr.hfr_source i s = ^res`
        >- (gen_tac >> PURE_REWRITE_TAC [eq] >> ACCEPT_TAC (REWRITE_RULE [eq] th))
      end))
  >- (rename1 `step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u` >>
      rename1 `step_inst 0 fr.hfr_source i s = OK ur` >>
      Cases_on `is_terminator i.inst_opcode`
      >- (`i.inst_opcode <> GAS /\ i.inst_opcode <> RET` by
            (conj_tac >- (qpat_assum `is_terminator i.inst_opcode` (strip_assume_tac o MATCH_MP terminator_opcode_cases) >> simp[]) >>
             strip_tac >> qpat_assum `step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u` mp_tac >>
             simp_tac (srw_ss()) [ASSUME ``i.inst_opcode = RET``,step_inst_non_invoke,step_inst_base_opcode_eqs,AllCaseEqs()] >>
             BasicProvers.EVERY_CASE_TAC >> simp[]) >>
          `~u.vs_halted /\ ~ur.vs_halted` by
            (qpat_assum `step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u` mp_tac >>
             qpat_assum `i.inst_opcode <> INVOKE`
               (fn th => PURE_REWRITE_TAC [MATCH_MP step_inst_non_invoke th]) >>
             disch_then (mp_tac o MATCH_MP venomExecProofsTheory.step_inst_base_OK_preserves_halted) >>
             simp[fmp_handoff_align_def]) >>
          `ur = u with vs_gas_readings := s.vs_gas_readings` by simp[] >>
          `!j. exec_block j fr.hfr_source b s = OK ur` by simp[Once exec_block_def] >>
          `!j. gas_events_block j fr.hfr_source fr.hfr_fn.fn_name b s = []` by
            simp[Once gas_events_block_def,gas_events_step_def] >>
          qpat_assum `fmp_handoff_jump fr` (qspecl_then [`D`,`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`,`u`] mp_tac o REWRITE_RULE [fmp_handoff_jump_def]) >>
          impl_tac >- simp[] >> strip_tac >>
          `pre_fmp_opcode i.inst_opcode` by
            (drule_all fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_opcode >>
             strip_tac >> fs[is_terminator_def]) >>
          `!j. gas_events_block j fr.hfr_target fr.hfr_fn'.fn_name b' t = []` by
            metis_tac[fmp_handoff_terminator_events] >>
          `!j. block_run j fr.hfr_source fr.hfr_fn b s = run_blocks j fr.hfr_source fr.hfr_fn ur /\
                block_run j fr.hfr_target fr.hfr_fn' b' t = run_blocks j fr.hfr_target fr.hfr_fn' v` by
            simp[block_run_def] >>
          Cases_on `?sr. enters_block fr.hfr_fn ur sr`
          >- (pop_assum strip_assume_tac >>
              qabbrev_tac `sa = sr with vs_gas_readings := u.vs_gas_readings` >>
              `enters_block fr.hfr_fn u sa` by
                (qpat_assum `enters_block fr.hfr_fn ur sr`
                   (mp_tac o MATCH_MP (Q.INST [`gs` |-> `u.vs_gas_readings`] dftGasFromListRestoreTheory.enters_block_restore)) >>
                 simp[Abbr `sa`,venom_state_component_equality]) >>
              qpat_x_assum `!s1. enters_block fr.hfr_fn u s1 ==> _` (qspec_then `sa` mp_tac) >>
              simp[] >> strip_tac >>
              `sr = sa with vs_gas_readings := s.vs_gas_readings` by
                (qpat_assum `enters_block fr.hfr_fn ur sr` (mp_tac o MATCH_MP frame_continuation_entry) >>
                 strip_tac >> simp[Abbr `sa`,venom_state_component_equality]) >>
              `fmp_handoff_point fr D p sm1 lo1 fl1 (entry_prov fr.hfr_fn u G)
                (entry_taint_vars fr.hfr_fn u tn) j b1 b1' sr t1` by
                metis_tac[fmp_handoff_point_readings] >>
              `lookup_block sr.vs_current_bb fr.hfr_fn.fn_blocks = SOME b1 /\
                lookup_block t1.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b1'` by fs[fmp_handoff_point_def] >>
              `t1.vs_gas_readings = t.vs_gas_readings` by
                (drule frame_continuation_entry >> strip_tac >>
                 qpat_assum `fmp_handoff_prefix _ _ _ _ _ 0` (strip_assume_tac o REWRITE_RULE [fmp_handoff_prefix_def]) >>
                 mp_tac (Q.INST [`k` |-> `0`,`C` |-> `fr.hfr_target`,`fn` |-> `fr.hfr_fn'`,
                   `b` |-> `b1'`,`s` |-> `tphi`,`t` |-> `t1`] frame_prefix_readings) >>
                 impl_tac >- fs[EVERY_MEM] >> simp[]) >>
              `frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling p sr t1` by
                (irule (cj 2 frame_gas_link_step) >> qexistsl_tac [`b`,`i`,`s`,`t`,`ur`] >> simp[]) >>
              `!m. block_run (SUC m) fr.hfr_source fr.hfr_fn b s = block_run m fr.hfr_source fr.hfr_fn b1 sr /\
                   block_run (SUC m) fr.hfr_target fr.hfr_fn' b' t = block_run m fr.hfr_target fr.hfr_fn' b1' t1` by
                (gen_tac >> simp[] >> conj_tac
                 >- metis_tac[frame_continuation_entry_at] >>
                 `run_blocks (SUC m) fr.hfr_target fr.hfr_fn' v = block_run m fr.hfr_target fr.hfr_fn' b1' tphi` by
                    metis_tac[frame_continuation_entry_at] >>
                 simp[block_run_def] >> metis_tac[fmp_handoff_prefix_exec]) >>
              `frame_events_rest 0 fr.hfr_source fr.hfr_fn s = [] /\
                 !m. frame_events_rest (SUC m) fr.hfr_source fr.hfr_fn s = frame_events_rest m fr.hfr_source fr.hfr_fn sr` by
                metis_tac[frame_handoff_jump_events] >>
              `!m. frame_events_rest (SUC m) fr.hfr_target fr.hfr_fn' t = frame_events_rest m fr.hfr_target fr.hfr_fn' t1` by
                (gen_tac >> `frame_events_rest (SUC m) fr.hfr_target fr.hfr_fn' t =
                    frame_events_rest m fr.hfr_target fr.hfr_fn' tphi` by metis_tac[frame_handoff_jump_events] >>
                 metis_tac[fmp_handoff_prefix_silent_events]) >>
              Cases_on `k` >- (simp[frameGasEventsTheory.run_blocks_zero_error] >> qexists_tac `0` >> simp[]) >>
              rename1 `SUC m` >>
              qpat_x_assum `!m pr sm1 lo1 fl1 G1 tn1 j bs bt w z. _ ==> _`
                (qspecl_then [`m`,`p`,`sm1`,`lo1`,`fl1`,`entry_prov fr.hfr_fn u G`,`entry_taint_vars fr.hfr_fn u tn`,
                 `j`,`b1`,`b1'`,`sr`,`t1`] mp_tac) >>
              impl_tac >- simp[] >>
              qpat_assum `!m bs bt w z. E m bs bt w z <=> _` (fn th => REWRITE_TAC [th]) >>
              disch_then (CONJUNCTS_THEN2 (qx_choosel_then [`mt`,`extra`] assume_tac) assume_tac) >>
              conj_tac >- (qexistsl_tac [`SUC mt`,`extra`] >> simp[]) >>
              `!m. run_blocks (SUC m) fr.hfr_source fr.hfr_fn ur = block_run m fr.hfr_source fr.hfr_fn b1 sr /\
                   run_blocks (SUC m) fr.hfr_target fr.hfr_fn' v = block_run m fr.hfr_target fr.hfr_fn' b1' t1` by
                (gen_tac >>
                 qpat_assum `!m. block_run (SUC m) fr.hfr_source fr.hfr_fn b s = _ /\ _` (qspec_then `m'` mp_tac) >>
                 qpat_assum `!j. block_run j fr.hfr_source fr.hfr_fn b s = _ /\ _` (qspec_then `SUC m'` mp_tac) >>
                 rpt (pop_assum kall_tac) >> metis_tac[]) >>
              qpat_x_assum `ur = u with vs_gas_readings := _` SUBST_ALL_TAC >>
              Cases >> simp[frameGasEventsTheory.run_blocks_zero_error] >>
              qpat_assum `!kt. _ ==> frame_events_rest kt fr.hfr_target fr.hfr_fn' t1 = _`
                (qspec_then `n'` mp_tac) >> simp[]) >>
          `frame_events_rest k fr.hfr_source fr.hfr_fn s = []` by
            (simp[frame_events_rest_def] >> metis_tac[gas_events_blocks_no_entry]) >>
          simp[] >>
          qpat_x_assum `ur = u with vs_gas_readings := _` SUBST_ALL_TAC >>
          rpt strip_tac >>
          qpat_assum `~(?sr. enters_block fr.hfr_fn _ sr)` mp_tac >>
          mp_tac (Q.INST [`k` |-> `k`,`C` |-> `fr.hfr_source`,`fn` |-> `fr.hfr_fn`,
                    `s` |-> `u with vs_gas_readings := s.vs_gas_readings`] frame_continuation_enters) >>
          qpat_assum `run_blocks k fr.hfr_source fr.hfr_fn _ = _` mp_tac >>
          rpt (pop_assum kall_tac) >> simp[terminates_def] >> metis_tac[]) >>
      mp_tac (Q.INST [`fr` |-> `fr`,`s` |-> `s`,`t` |-> `t`,`i` |-> `i`,
        `b` |-> `b`,`b'` |-> `b'`,`D` |-> `D`,`p` |-> `p`,`sm` |-> `sm`,`lo` |-> `lo`,
        `fl` |-> `fl`,`G` |-> `G`,`tn` |-> `tn`,`u` |-> `u`] fmp_handoff_ordinary_events) >>
      impl_tac >- simp[] >> strip_tac >>
      qabbrev_tac `c = if i.inst_opcode = GAS then 1 else 0` >>
      qabbrev_tac `w = ur with vs_inst_idx := SUC s.vs_inst_idx` >>
      `v.vs_gas_readings = DROP c t.vs_gas_readings` by
        (qpat_assum `fmp_handoff_prefix _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fmp_handoff_prefix_def]) >>
         mp_tac (Q.INST [`k` |-> `0`,`C` |-> `fr.hfr_target`,`fn` |-> `fr.hfr_fn'`,
            `b` |-> `b'`,`s` |-> `t`,`t` |-> `v`] frame_prefix_readings) >>
         impl_tac >- fs[EVERY_MEM] >> simp[Abbr `c`]) >>
      `frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling (p ++ gas_prefix c t.vs_gas_readings) w v` by
        (mp_tac (Q.SPECL [`del`,`fr.hfr_source`,`fr.hfr_fn`,`fr.hfr_filling`,`p`,`s`,`t`,`b`,`i`,`ur`,`v`]
          (cj 1 frame_gas_link_step)) >> simp[Abbr `w`,Abbr `c`]) >>
      `fmp_handoff_point fr D (p ++ gas_prefix c t.vs_gas_readings) sm1 lo1 fl
         (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn) j b b' w v` by
        (qpat_assum `fmp_handoff_point fr D (p ++ _) _ _ _ _ _ _ _ _ _ _`
          (mp_tac o MATCH_MP fmp_handoff_point_readings) >> simp[Abbr `w`,Abbr `c`]) >>
      `!m. block_run m fr.hfr_source fr.hfr_fn b s = block_run m fr.hfr_source fr.hfr_fn b w /\
            block_run m fr.hfr_target fr.hfr_fn' b' t = block_run m fr.hfr_target fr.hfr_fn' b' v` by
        (gen_tac >> conj_tac >- (simp[Abbr `w`] >> metis_tac[block_run_step]) >>
         simp[block_run_def] >> metis_tac[fmp_handoff_prefix_exec]) >>
      `frame_events_rest k fr.hfr_source fr.hfr_fn s =
        gas_events_step k fr.hfr_source fr.hfr_fn.fn_name i s ++ frame_events_rest k fr.hfr_source fr.hfr_fn w` by
        (mp_tac (Q.INST [`C` |-> `fr.hfr_source`,`fn` |-> `fr.hfr_fn`,
          `k` |-> `k`,`s` |-> `s`,`b` |-> `b`,`i` |-> `i`] frame_events_rest_step) >> simp[Abbr `w`]) >>
      `FILTER (\e. ~del e) (gas_events_step k fr.hfr_source fr.hfr_fn.fn_name i s) =
        gas_events_step k fr.hfr_source fr.hfr_fn.fn_name i s` by
        (simp[gas_events_step_def] >> Cases_on `i.inst_opcode = GAS` >> simp[]) >>
      `!m. gas_events_step m fr.hfr_source fr.hfr_fn.fn_name i s = gas_events_step k fr.hfr_source fr.hfr_fn.fn_name i s` by simp[gas_events_step_def] >>
      qpat_x_assum `!m pr sm1 lo1 fl1 G1 tn1 j bs bt w z. _ ==> _`
        (qspecl_then [`k`,`p ++ gas_prefix c t.vs_gas_readings`,`sm1`,`lo1`,`fl`,
           `step_prov fr.hfr_params G i u`,`step_taint i (fmp_handoff_align s t) u tn`,
           `j`,`b`,`b'`,`w`,`v`] mp_tac) >>
      impl_tac >- (qpat_assum `get_instruction b s.vs_inst_idx = SOME i` (mp_tac o MATCH_MP frame_index_step_decreases) >> simp[Abbr `w`]) >>
      qpat_assum `!m bs bt w z. E m bs bt w z <=> _` (fn th => REWRITE_TAC [th]) >>
      disch_then (CONJUNCTS_THEN2 (qx_choosel_then [`mt`,`extra`] assume_tac) assume_tac) >>
      Cases_on `i.inst_opcode = GAS` >>
      (conj_tac >- (qexistsl_tac [`mt`,`extra`] >> simp[FILTER_APPEND,APPEND_ASSOC,gas_events_step_def]) >>
       gen_tac >> qpat_assum `!kt. _ ==> frame_events_rest kt fr.hfr_target fr.hfr_fn' v = _`
         (qspec_then `kt` mp_tac) >> simp[FILTER_APPEND,gas_events_step_def]))
  >- (rename1 `step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = Halt u` >>
      `is_terminator i.inst_opcode` by (drule opcodeClassTheory.step_inst_halt_opcodes >> strip_tac >> simp[is_terminator_def]) >>
      `i.inst_opcode <> GAS` by (qpat_assum `i.inst_opcode = GAS ==> _` mp_tac >> rpt (pop_assum kall_tac) >> simp[]) >>
      `frame_events_rest k fr.hfr_source fr.hfr_fn s = []` by
        simp[frame_events_rest_def,Once exec_block_def,Once gas_events_block_def,gas_events_step_def,is_terminator_def] >>
      qpat_assum `fmp_handoff_stop fr` (qspecl_then [`D`,`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`,`Halt u`] mp_tac o REWRITE_RULE [fmp_handoff_stop_def]) >>
      impl_tac >- simp[] >> strip_tac >>
      Cases_on `r'` >> fs[fmp_handoff_stop_rel_def] >>
      `pre_fmp_opcode i.inst_opcode` by
         (drule_all fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_opcode >>
          strip_tac >> fs[is_terminator_def]) >>
      `!m. gas_events_block m fr.hfr_target fr.hfr_fn'.fn_name b' t = []` by metis_tac[fmp_handoff_terminator_events] >>
      `!m. frame_events_rest m fr.hfr_target fr.hfr_fn' t = []` by simp[frame_events_rest_def] >>
      simp[])
  >- (`i.inst_opcode <> GAS` by (qpat_assum `i.inst_opcode = GAS ==> _` mp_tac >> rpt (pop_assum kall_tac) >> simp[]) >>
      `frame_events_rest k fr.hfr_source fr.hfr_fn s = []` by simp[frame_events_rest_def,Once exec_block_def,Once gas_events_block_def,gas_events_step_def] >>
      `exec_block k fr.hfr_source b s = Abort a' v'` by simp[Once exec_block_def] >>
      simp[block_run_def])
  >- (rename1 `step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = IntRet ir u` >>
      qpat_assum `fmp_handoff_return fr` (qspecl_then [`D`,`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`,`ir`,`u`] mp_tac o REWRITE_RULE [fmp_handoff_return_def]) >>
      impl_tac >- simp[] >> strip_tac >>
      `frame_events_rest k fr.hfr_source fr.hfr_fn s = []` by simp[frame_events_rest_def,Once exec_block_def,Once gas_events_block_def,gas_events_step_def] >>
      `!m. gas_events_block m fr.hfr_target fr.hfr_fn'.fn_name b' t = []` by
        (mp_tac (Q.INST [`fr` |-> `fr`,`D` |-> `D`,`p` |-> `p`,`sm` |-> `sm`,`lo` |-> `lo`,
          `fl` |-> `fl`,`G` |-> `G`,`tn` |-> `tn`,`i` |-> `i`,`b` |-> `b`,`b'` |-> `b'`,`s` |-> `s`,`t` |-> `t`] fmp_handoff_terminator_events) >>
         simp[is_terminator_def,pre_fmp_opcode_def]) >>
      `!m. frame_events_rest m fr.hfr_target fr.hfr_fn' t = []` by simp[frame_events_rest_def] >>
      simp[]) >>
  `i.inst_opcode <> GAS` by (qpat_assum `i.inst_opcode = GAS ==> _` mp_tac >> rpt (pop_assum kall_tac) >> simp[]) >>
  `frame_events_rest k fr.hfr_source fr.hfr_fn s = []` by simp[frame_events_rest_def,Once exec_block_def,Once gas_events_block_def,gas_events_step_def] >>
  qpat_assum `step_inst 0 fr.hfr_source i s = Error _` (fn th =>
    let val r = rhs (concl th) in sg `exec_block k fr.hfr_source b s = ^r` >- simp[Once exec_block_def] end) >>
  simp[block_run_def]
QED

Theorem fmp_handoff_event_induction:
  (!k p sm lo fl G tn i b b' s t.
    fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
    frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling p s t /\
    i.inst_opcode <> INVOKE /\
    (!m pr sm1 lo1 fl1 G1 tn1 j bs bt w z.
       (m < k \/ m = k /\ LENGTH bs.bb_instructions - w.vs_inst_idx <
                             LENGTH b.bb_instructions - s.vs_inst_idx) /\
       fmp_handoff_point fr D pr sm1 lo1 fl1 G1 tn1 j bs bt w z /\
       frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling pr w z ==>
       E m bs bt w z) ==> E k b b' s t) /\
  (!k p sm lo fl G tn i b b' s t.
    fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
    frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling p s t /\
    i.inst_opcode = INVOKE /\
    (!m pr sm1 lo1 fl1 G1 tn1 j bs bt w z.
       (m < k \/ m = k /\ LENGTH bs.bb_instructions - w.vs_inst_idx <
                             LENGTH b.bb_instructions - s.vs_inst_idx) /\
       fmp_handoff_point fr D pr sm1 lo1 fl1 G1 tn1 j bs bt w z /\
       frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling pr w z ==>
       E m bs bt w z) ==> E k b b' s t) ==>
  !k p sm lo fl G tn i b b' s t.
    fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
    frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling p s t ==> E k b b' s t
Proof
  strip_tac >>
  `!k d p sm lo fl G tn i b b' s t.
     d = LENGTH b.bb_instructions - s.vs_inst_idx /\
     fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
     frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling p s t ==>
     E k b b' s t` suffices_by metis_tac[] >>
  completeInduct_on `k` >> completeInduct_on `d` >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
    `(!m pr sm1 lo1 fl1 G1 tn1 j bs bt w z.
       (m < k \/ m = k /\ LENGTH bs.bb_instructions - w.vs_inst_idx <
                             LENGTH b.bb_instructions - s.vs_inst_idx) /\
       fmp_handoff_point fr D pr sm1 lo1 fl1 G1 tn1 j bs bt w z /\
       frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling pr w z ==>
       E m bs bt w z)` by
    (rpt gen_tac >> strip_tac >> metis_tac[]) >>
  Cases_on `i.inst_opcode = INVOKE` >>
  metis_tac[]
QED

Theorem fmp_handoff_events:
  fr.hfr_context = observed.cu_context /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_source.ctx_functions = SOME fr.hfr_fn /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fr.hfr_fn out /\
  out.fpo_function = fr.hfr_fn' /\ fmp_lowering_view fr.hfr_target fr.hfr_fn observed /\
  fmp_stretch_callees fr.hfr_del fr.hfr_source fr.hfr_target fr.hfr_root
    fr.hfr_raw_fmp fr.hfr_eom fr.hfr_fn /\
  wf_function fr.hfr_fn' /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  fmp_handoff_jump fr /\ fmp_handoff_stop fr /\ fmp_handoff_return fr /\
  del = (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e) ==>
  !k p sm lo fl G tn i b b' s t.
    fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
    frame_gas_link del fr.hfr_source fr.hfr_fn fr.hfr_filling p s t ==>
    (?kt extra. frame_events_rest kt fr.hfr_target fr.hfr_fn' t =
       FILTER (\e. ~del e) (frame_events_rest k fr.hfr_source fr.hfr_fn s) ++ extra) /\
    (!kt. ((?ir u. block_run k fr.hfr_source fr.hfr_fn b s = IntRet ir u) \/
           (?u. block_run k fr.hfr_source fr.hfr_fn b s = Halt u)) /\
          ((?ir v. block_run kt fr.hfr_target fr.hfr_fn' b' t = IntRet ir v) \/
           (?v. block_run kt fr.hfr_target fr.hfr_fn' b' t = Halt v)) ==>
          frame_events_rest kt fr.hfr_target fr.hfr_fn' t =
            FILTER (\e. ~del e) (frame_events_rest k fr.hfr_source fr.hfr_fn s))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `E = \m bs bt w z.
    (?kt extra. frame_events_rest kt fr.hfr_target fr.hfr_fn' z =
       FILTER (\e. ~del e) (frame_events_rest m fr.hfr_source fr.hfr_fn w) ++ extra) /\
    (!kt. ((?ir u. block_run m fr.hfr_source fr.hfr_fn bs w = IntRet ir u) \/
           (?u. block_run m fr.hfr_source fr.hfr_fn bs w = Halt u)) /\
          ((?ir v. block_run kt fr.hfr_target fr.hfr_fn' bt z = IntRet ir v) \/
           (?v. block_run kt fr.hfr_target fr.hfr_fn' bt z = Halt v)) ==>
          frame_events_rest kt fr.hfr_target fr.hfr_fn' z =
            FILTER (\e. ~del e) (frame_events_rest m fr.hfr_source fr.hfr_fn w))` >>
  mp_tac (Q.INST [`fr` |-> `fr`,`D` |-> `D`,`del` |-> `del`,`E` |-> `E`] fmp_handoff_event_induction) >>
  impl_tac >- (conj_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS)
  >- (irule fmp_handoff_plain_event_step >>
      qexistsl_tac [`D`,`G`,`del`,`fl`,`fr`,`i`,`lo`,`p`,`sm`,`tn`] >>
      simp[Abbr `E`] >>
      qpat_assum `!m pr sm1 lo1 fl1 G1 tn1 j bs bt w z. _ ==> _` mp_tac >> simp[]) >>
  simp[Abbr `E`] >>
  mp_tac (Q.INST [`fr` |-> `fr`,`D` |-> `D`,`p` |-> `p`,`sm` |-> `sm`,
   `lo` |-> `lo`,`fl` |-> `fl`,`G` |-> `G`,`tn` |-> `tn`,`i` |-> `i`,
   `observed` |-> `observed`,`sp` |-> `sp`,`rpolicy` |-> `rpolicy`,`out` |-> `out`,
   `b` |-> `b`,`b'` |-> `b'`,`k` |-> `k`,`s` |-> `s`,`t` |-> `t`,`del` |-> `del`] fmp_handoff_invoke_event_step) >>
  impl_tac >- (simp[] >> rpt gen_tac >> strip_tac >>
    qpat_assum `!m pr sm1 lo1 fl1 G1 tn1 j bs bt w z. _ ==> _`
      (qspecl_then [`k`,`pr`,`sm1`,`lo1`,`fl`,`G1`,`tn1`,`j`,`b`,`b'`,`w`,`z`] mp_tac) >>
    `get_instruction b s.vs_inst_idx = SOME i` by fs[fmp_handoff_point_def] >>
    drule frame_index_step_decreases >> simp[] >> rpt (pop_assum kall_tac) >> metis_tac[]) >> simp[] >> rpt (pop_assum kall_tac) >> metis_tac[]) >> simp[Abbr `E`]
QED

Theorem fmp_handoff_entry_events:
  fn_entry_state g s /\ fn_entry_state g' t /\
  lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
  lookup_function g'.fn_name X'.ctx_functions = SOME g' /\
  lookup_block t.vs_current_bb g'.fn_blocks = SOME b' /\
  lookup_block t0.vs_current_bb g'.fn_blocks = SOME b' /\
  eval_phis s b.bb_instructions = OK s /\ eval_phis t b'.bb_instructions = OK t /\
  phi_prefix_length b.bb_instructions = 0 /\ phi_prefix_length b'.bb_instructions = 0 /\
  (!k. exec_block k X' b' t = exec_block k X' b' t0) /\
  (t0 = t \/ ?id bound runner. get_instruction b' t.vs_inst_idx =
       SOME (mk_inst id INITIAL_FMP [Lit bound] [runner]) /\
       !k. fmp_target_run k X' g'.fn_name t 1 t0) ==>
  !k. gas_events_blocks (SUC k) X g s = frame_events_rest k X g s /\
      gas_events_blocks (SUC k) X' g' t = frame_events_rest k X' g' t0
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >> gen_tac >>
  `s.vs_inst_idx = 0 /\ t.vs_inst_idx = 0` by fs[fn_entry_state_def] >>
  `gas_events_blocks (SUC k) X g s = frame_events_rest k X g s` by
    (CONV_TAC (LHS_CONV (REWR_CONV gas_events_blocks_def)) >> simp[frame_events_rest_def]) >> simp[] >>
  `gas_events_blocks (SUC k) X' g' t = frame_events_rest k X' g' t` by
    (CONV_TAC (LHS_CONV (REWR_CONV gas_events_blocks_def)) >> simp[frame_events_rest_def]) >>
  simp[frame_events_rest_def] >> Cases_on `t0 = t` >- simp[] >>
  qpat_x_assum `t0 = t \/ _` strip_assume_tac >> gvs[] >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> GAS /\
             i.inst_opcode <> INVOKE) (TAKE 1 (DROP t.vs_inst_idx b'.bb_instructions))` by
    (fs[get_instruction_def] >> Cases_on `b'.bb_instructions` >> gvs[] >>
     simp[mk_inst_def,is_terminator_def]) >>
  mp_tac (Q.INST [`fuel` |-> `k`, `name` |-> `g'.fn_name`, `n` |-> `1`,
    `C` |-> `X'`, `fn` |-> `g'`,`bb` |-> `b'`, `t1` |-> `t0`,
    `owner` |-> `g'.fn_name`] fmp_target_run_gas_events) >>
  impl_tac >- metis_tac[] >> simp[]
QED

Theorem fmp_handoff_entry_gas_link:
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t /\
  (!k. gas_events_blocks (SUC k) X g s = frame_events_rest k X g s) /\
  (!fuel. gas_event_pad del (gas_events_blocks fuel X g s)
     s.vs_gas_readings t.vs_gas_readings) /\ t0.vs_gas_readings = t.vs_gas_readings ==>
  frame_gas_link del X g gs p s t0
Proof
  simp[frame_gas_link_def,fmp_stretch_entry_def,fmp_src_root_def] >> metis_tac[]
QED

Theorem fmp_handoff_entry_floor_result[local]:
  fmp_stretch_root D X X' vs' fmp eom gr /\ MEM g X.ctx_functions /\
  (fn_is_context_entry X g \/ fl0 = fl) /\
  fmp_stretch_res D X vr eom sm fl0 stk g r r' ==>
  fmp_stretch_res D X vr eom sm fl stk g r r'
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  Cases_on `fl0 = fl` >> simp[] >>
  Cases_on `r` >> Cases_on `r'` >> fs[fmp_stretch_res_def] >>
  `MEM ri (fn_insts g)` by metis_tac[active_inst_mem_fn_insts] >>
  `o1_fn_shape_at ShapeO2 X g` by fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
  fs[o1_fn_shape_at_def, fn_is_context_entry_def, entry_fn_no_return_def, EVERY_MEM] >>
  metis_tac[MEM]
QED

Theorem fmp_handoff_fn_proved[local]:
  lookup_function g.fn_name X.ctx_functions = SOME g /\
  lookup_function g.fn_name X'.ctx_functions = SOME g' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp g out /\
  out.fpo_function = g' /\ fmp_lowering_view X' g observed /\
  fmp_stretch_callees Del X X' vs' fmp eom g ==>
  fmp_stretch_fn_rel (\e. FST e <> g.fn_name /\ Del e) X X' vs' fmp eom g g'
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  simp[fmp_stretch_fn_rel_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `del = \e. FST e <> g.fn_name /\ Del e` >>
  `MEM g X.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function g /\ first_block_no_phi g` by
    fs[fmp_stretch_root_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `observed.cu_context.ctx_entry = X.ctx_entry` by
    fs[fmp_lowering_view_def, fmp_stretch_root_def] >>
  `lookup_function g'.fn_name X'.ctx_functions = SOME g'` by
    metis_tac[lookup_function_selected_name] >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  drule_all fmp_observed_lowering_at >> disch_then (qx_choose_then `infos` strip_assume_tac) >>
  `fmp_stage_lowered infos observed.cu_context (FST (fresh_ir_var sp)) g g'` by gvs[] >>
  drule_all fmp_stage_lowered_wf >> strip_tac >>
  `first_block_no_phi g'` by metis_tac[fmp_stage_lowered_shape] >>
  `fn_entry_state g s /\ fn_entry_state g' t /\
   (fn_is_context_entry X g ==> lo = w2n vs'.vs_initial_fmp)` by fs[fmp_stretch_entry_def] >>
  drule_all fmp_handoff_entry_param_bound >> disch_then assume_tac >>
  drule_all fmp_handoff_initial_frame_layout >>
  disch_then (qx_choosel_then [`b'`, `t0`, `lo0`, `fl0`]
    (map_every assume_tac o CONJUNCTS)) >>
  mp_tac (Q.INST [`s` |-> `s`, `g` |-> `g`] fmp_handoff_entry_block) >>
  simp[] >> strip_tac >>
  `eval_phis t b'.bb_instructions = OK t /\ phi_prefix_length b'.bb_instructions = 0` by
    (mp_tac (Q.INST [`s` |-> `t`, `g` |-> `g'`] fmp_handoff_entry_block) >>
     simp[] >> metis_tac[optionTheory.SOME_11]) >>
  qabbrev_tac `fr = <| hfr_source := X; hfr_target := X'; hfr_fn := g; hfr_fn' := g';
    hfr_root := vs'; hfr_raw_fmp := fmp; hfr_eom := eom; hfr_stack := stk;
    hfr_params := PG; hfr_infos := infos; hfr_context := observed.cu_context;
    hfr_runner := FST (fresh_ir_var sp); hfr_entry_lo := lo;
    hfr_entry_sites := sm; hfr_entry_floor := fl0; hfr_del := Del; hfr_filling := gs |>` >>
  `fmp_handoff_frame fr F D sm lo0 fl0 G tn (fmp_handoff_align s t0) t0` by
    simp[Abbr `fr`, fmp_handoff_frame_def, fmp_handoff_align_def] >>
  `fmp_handoff_point fr D p sm lo0 fl0 G tn ei b b' s t0` by
    (mp_tac (Q.INST [`fr` |-> `fr`, `D0` |-> `D`, `D` |-> `D`,
         `p` |-> `p`, `lo` |-> `lo0`, `G` |-> `G`, `tn` |-> `tn`,
         `i` |-> `ei`, `b` |-> `b`, `b'` |-> `b'`, `s` |-> `s`, `t` |-> `t`,
         `t0` |-> `t0`, `gs` |-> `gs`, `fl` |-> `fl`] fmp_handoff_entry_point) >>
     qpat_assum `fmp_handoff_frame fr F D sm lo0 fl0 G tn _ t0`
       (assume_tac o SRULE [Abbr `fr`]) >> simp[Abbr `fr`]) >>
  `!k. gas_events_blocks (SUC k) X g s = frame_events_rest k X g s /\
       gas_events_blocks (SUC k) X' g' t = frame_events_rest k X' g' t0` by
    (irule fmp_handoff_entry_events >> simp[] >>
     simp[] >> metis_tac[]) >>
  `frame_gas_link del X g gs p s t0` by
    (irule fmp_handoff_entry_gas_link >> simp[Abbr `del`] >> metis_tac[]) >>
  `fmp_handoff_jump fr /\ fmp_handoff_stop fr /\ fmp_handoff_return fr /\
   fmp_handoff_ordinary fr /\ fmp_handoff_backward fr /\ fmp_handoff_invoke fr` by
    (rpt conj_tac
     >- (irule fmp_handoff_jump_proved >> simp[Abbr `fr`])
     >- (irule fmp_handoff_stop_proved >> simp[Abbr `fr`])
     >- (irule fmp_handoff_return_proved >> simp[Abbr `fr`])
     >- (irule fmp_handoff_ordinary_proved >> simp[Abbr `fr`])
     >- (irule fmp_handoff_backward_proved >> simp[Abbr `fr`]) >>
     mp_tac (Q.INST [`fr` |-> `fr`, `observed` |-> `observed`, `sp` |-> `sp`,
        `rpolicy` |-> `rpolicy`, `out` |-> `out`] fmp_handoff_invoke_proved) >>
     simp[Abbr `fr`]) >>
  `!k. run_blocks (SUC k) X g s = block_run k X g b s /\
       run_blocks (SUC k) X' g' t = block_run k X' g' b' t0` by
    (gen_tac >> qspecl_then [`k`,`X`,`g`,`s`,`b`,`s`] mp_tac run_blocks_block_run >>
     qspecl_then [`k`,`X'`,`g'`,`t`,`b'`,`t`] mp_tac run_blocks_block_run >>
     fs[fn_entry_state_def,block_run_def,venom_state_component_equality]) >>
  `!k. (?kt extra. frame_events_rest kt X' g' t0 =
         FILTER (\e. ~del e) (frame_events_rest k X g s) ++ extra) /\
       (!kt. ((?ir u. block_run k X g b s = IntRet ir u) \/ (?u. block_run k X g b s = Halt u)) /\
             ((?ir v. block_run kt X' g' b' t0 = IntRet ir v) \/ (?v. block_run kt X' g' b' t0 = Halt v)) ==>
             frame_events_rest kt X' g' t0 = FILTER (\e. ~del e) (frame_events_rest k X g s))` by
    (mp_tac (Q.INST [`fr` |-> `fr`,`del` |-> `del`,`D` |-> `D`,`observed` |-> `observed`,
       `sp` |-> `sp`,`rpolicy` |-> `rpolicy`,`out` |-> `out`] fmp_handoff_events) >>
     impl_tac >- simp[Abbr `fr`,Abbr `del`] >>
     disch_then (fn th => gen_tac >> qspecl_then [`k`,`p`,`sm`,`lo0`,`fl0`,`G`,`tn`,`ei`,`b`,`b'`,`s`,`t0`] mp_tac th) >>
     simp[] >> simp[Abbr `fr`] >> rpt (pop_assum kall_tac) >> metis_tac[]) >>
  `!fuel fuel'. ((?ir u. run_blocks fuel X g s = IntRet ir u) \/ (?u. run_blocks fuel X g s = Halt u)) /\
       ((?ir v. run_blocks fuel' X' g' t = IntRet ir v) \/ (?v. run_blocks fuel' X' g' t = Halt v)) ==>
       gas_events_blocks fuel' X' g' t = FILTER (\e. ~del e) (gas_events_blocks fuel X g s)` by
    (Cases >> Cases >> simp[frameGasEventsTheory.run_blocks_zero_error] >> metis_tac[]) >>
  `!fuel. ?fuel' extra. gas_events_blocks fuel' X' g' t =
       FILTER (\e. ~del e) (gas_events_blocks fuel X g s) ++ extra` by
    (Cases >- (simp[Once gas_events_blocks_def] >> qexists_tac `0` >> simp[Once gas_events_blocks_def]) >>
     qpat_assum `!k. (?kt extra. _ ) /\ _` (qspec_then `n` strip_assume_tac) >>
     qexistsl_tac [`SUC kt`,`extra`] >> simp[]) >>
  `!j k ir u jr v. run_blocks j X g s = IntRet ir u /\ run_blocks k X' g' t = IntRet jr v ==>
       u.vs_gas_readings = v.vs_gas_readings` by
    (rpt gen_tac >> strip_tac >>
     `gas_events_blocks k X' g' t = FILTER (\e. ~del e) (gas_events_blocks j X g s)` by metis_tac[] >>
     mp_tac (Q.SPECL [`j`,`X`,`g`,`s`] (cj 3 gas_count_suffix)) >>
     mp_tac (Q.SPECL [`k`,`X'`,`g'`,`t`] (cj 3 gas_count_suffix)) >>
     simp[gas_count_suffix_def,GSYM (cj 3 gas_events_length),Abbr `del`]) >>
  `!j k ir u jr v. block_run j X g b s = IntRet ir u /\ block_run k X' g' b' t0 = IntRet jr v ==>
       u.vs_gas_readings = v.vs_gas_readings` by
    (rpt gen_tac >>
     qpat_assum `!j k ir u jr v. run_blocks j X g s = _ /\ _ ==> _`
       (qspecl_then [`SUC j`,`SUC k`,`ir`,`u`,`jr`,`v`] mp_tac) >> simp[]) >>
  conj_tac >- (
    mp_tac (Q.INST [`fr` |-> `fr`] fmp_handoff_frame_run) >>
    impl_tac >- simp[fmp_handoff_frame_transport_proved,Abbr `fr`] >>
    disch_then (qspecl_then [`p`,`sm`,`lo0`,`G`,`tn`,`ei`,`b`,`b'`,`s`,`t0`] mp_tac) >>
    impl_tac >- (qpat_x_assum `frame_gas_link del X g gs p s t0` mp_tac >> simp[frame_gas_link_def,Abbr `fr`,Abbr `del`]) >>
    disch_then (qspec_then `D` mp_tac) >> simp[] >>
    simp[Abbr `fr`,runs_rel_def] >> strip_tac >>
    conj_tac
    >- (Cases >- simp[frameGasEventsTheory.run_blocks_zero_error,terminates_def] >>
        simp[] >> strip_tac >>
        qpat_x_assum `!k. terminates (block_run k X g b s) ==> _` (qspec_then `n` mp_tac) >>
        simp[] >> strip_tac >> irule fmp_handoff_entry_floor_result >>
        simp[] >> conj_tac >- (qexistsl_tac [`X'`,`fmp`,`gs`,`vs'`] >> simp[]) >>
        qexists_tac `fl0` >> simp[] >>
        qpat_x_assum `(!ir u jr v. _) ==> fmp_stretch_res _ _ _ _ _ _ _ _ _ _` mp_tac >>
        simp[] >> metis_tac[]) >>
    Cases >- simp[frameGasEventsTheory.run_blocks_zero_error,terminates_def] >>
    simp[] >> strip_tac >>
    qpat_x_assum `!k. terminates (block_run k X' g' b' t0) ==> _` (qspec_then `n` mp_tac) >>
    simp[] >> strip_tac >> qexists_tac `SUC k'` >>
    simp[] >> irule fmp_handoff_entry_floor_result >>
    simp[] >> conj_tac >- (qexistsl_tac [`X'`,`fmp`,`gs`,`vs'`] >> simp[]) >>
    qexists_tac `fl0` >> simp[] >>
    qpat_x_assum `(!ir u jr v. _) ==> fmp_stretch_res _ _ _ _ _ _ _ _ _ _` mp_tac >>
    simp[] >> metis_tac[]) >>
  qpat_x_assum `!fuel fuel'. _ ==> gas_events_blocks fuel' X' g' t = _` mp_tac >>
  qpat_x_assum `!fuel. ?fuel' extra. gas_events_blocks fuel' X' g' t = _` mp_tac >>
  simp[Abbr `del`,DE_MORGAN_THM]
QED

Theorem fmp_handoff:
  o2FmpLoweringHandoffDefs$fmp_handoff rpolicy C form Del fmp eom
Proof
  simp[o2FmpLoweringHandoffDefsTheory.fmp_handoff_def] >>
  metis_tac[fmp_handoff_fn_proved]
QED
