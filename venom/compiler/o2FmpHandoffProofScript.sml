Theory o2FmpHandoffProof
Ancestors
  o2FrameRunner o2FmpHandoffFrame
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
          frame_reachable F vr fr.hfr_source ss fr.hfr_params G1 tn1 fr.hfr_fn ri u /\
          ld_memory_agree (fmp_ld_sites fr.hfr_entry_sites)
            (fmp_memory_ceiling fr.hfr_eom fr.hfr_entry_floor) tn1.t_mem u.vs_memory v.vs_memory /\
          ld_shared_agree D u.vs_call_ctx.cc_address tn1 u v) /\
       ir.iret_values = jr.iret_values /\
       ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\
       u.vs_returndata = v.vs_returndata
   | _ => fmp_handoff_stop_rel D r r') ==>
  fmp_stretch_res D fr.hfr_source vr fr.hfr_eom fr.hfr_entry_sites
    fr.hfr_entry_floor fr.hfr_stack fr.hfr_fn r r'
Proof
  Cases_on `r` >> Cases_on `r'` >> simp[fmp_stretch_res_def, fmp_handoff_stop_rel_def] >>
  metis_tac[]
QED

Theorem fmp_handoff_frame_run[local]:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fmp_handoff_frame_transport fr /\ fmp_handoff_ordinary fr /\
  fmp_handoff_jump fr /\ fmp_handoff_stop fr /\ fmp_handoff_return fr /\
  fmp_handoff_backward fr /\ fmp_handoff_invoke fr ==>
  !p sm lo G tn i b b' s t.
    ?rs. (t.vs_gas_readings = [] ==> rs = []) /\
      !D. fmp_handoff_point fr D p sm lo fr.hfr_entry_floor G tn i b b' s t ==>
        runs_rel
          (fmp_stretch_res D fr.hfr_source (fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ rs))
            fr.hfr_eom fr.hfr_entry_sites fr.hfr_entry_floor fr.hfr_stack fr.hfr_fn)
          (\k. block_run k fr.hfr_source fr.hfr_fn b (s with vs_gas_readings := rs))
          (\k. block_run k fr.hfr_target fr.hfr_fn' b' t)
Proof
  strip_tac >>
  `fmp_handoff_run_from = (\C g b s k. block_run k C g b s)` by
    simp[FUN_EQ_THM, fmp_handoff_run_from_def] >>
  mp_tac (BETA_RULE (Q.INST [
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
    `fl0` |-> `fr.hfr_entry_floor`]
    (INST_TYPE [alpha |-> ``:num``] o2_frame_run))) >>
  impl_tac
  >- (PURE_REWRITE_TAC
        [GSYM fmp_handoff_frame_transport_def, GSYM fmp_handoff_ordinary_def,
         GSYM fmp_handoff_jump_def, GSYM fmp_handoff_stop_def,
         GSYM fmp_handoff_return_def, GSYM fmp_handoff_backward_def,
         GSYM fmp_handoff_invoke_def] >>
      simp[fmp_handoff_run_from_def, block_run_def, fmp_handoff_prefix_def,
           fmp_handoff_stop_rel_def, fmp_handoff_reach_def, stack_gas_variant_def,
           fmp_handoff_root_readings, fmp_handoff_point_def, fmp_handoff_frame_pre_def,
           fmp_handoff_align_def] >>
      rpt conj_tac >> rpt gen_tac >> EQ_TAC >> strip_tac >> simp[] >> metis_tac[]) >>
  disch_then (fn th => qpat_assum `fmp_handoff_run_from = _` (fn eq =>
    rpt gen_tac >>
    qspecl_then [`p`, `sm`, `lo`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`] mp_tac
      (SRULE [eq, fmp_handoff_root_readings] th))) >>
  disch_then (qx_choose_then `rs` strip_assume_tac) >>
  qexists_tac `rs` >> simp[] >>
  qx_gen_tac `D` >> disch_tac >>
  qpat_x_assum `!D. fmp_handoff_point _ D _ _ _ _ _ _ _ _ _ _ _ ==> _`
    (qspec_then `D` mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >>
  irule fmp_handoff_runs_rel_mono >>
  qpat_assum `runs_rel _ _ _` (EXISTS_TAC o rand o rator o rator o concl) >>
  simp[fmp_handoff_run_observation]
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
    frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X ss PG G tn g ei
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
  fmp_stretch_root D fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom /\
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
  qpat_assum `!zs. ?ss. stack_gas_variant _ _ /\ _`
    (qspec_then `t0.vs_gas_readings` strip_assume_tac) >>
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
  fmp_stretch_root D X X' vs' fmp eom /\ fn_is_context_entry X g /\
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
  fmp_stretch_root D X X' vs' fmp eom /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t /\
  lookup_function g.fn_name X.ctx_functions = SOME g /\
  lookup_function g.fn_name X'.ctx_functions = SOME g' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp g out /\
  out.fpo_function = g' /\
  fmp_lowering_view X' g observed /\
  fmp_stretch_callees X X' vs' fmp eom g /\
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
  fmp_stretch_root D X X' vs' fmp eom /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t /\
  lookup_function g.fn_name X.ctx_functions = SOME g /\
  lookup_function g.fn_name X'.ctx_functions = SOME g' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp g out /\
  out.fpo_function = g' /\
  fmp_lowering_view X' g observed /\
  fmp_stretch_callees X X' vs' fmp eom g /\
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

Theorem fmp_handoff_entry_floor_result[local]:
  fmp_stretch_root D X X' vs' fmp eom /\ MEM g X.ctx_functions /\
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
  fmp_stretch_callees X X' vs' fmp eom g ==>
  fmp_stretch_fn_rel X X' vs' fmp eom g g'
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  simp[fmp_stretch_fn_rel_def] >> rpt gen_tac >>
  Cases_on `?D. fmp_stretch_root D X X' vs' fmp eom /\
    fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
      sm lo stk PG G tn p fl g g' ei s t`
  >| [
    qpat_x_assum `?D. _` (qx_choose_then `D0` strip_assume_tac),
    qexists_tac `[]` >> simp[] >> metis_tac[]
  ] >>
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
  drule_all fmp_handoff_initial_frame >>
  disch_then (qx_choosel_then [`b'`, `t0`, `lo0`, `fl0`]
    (map_every assume_tac o CONJUNCTS)) >>
  `?b. lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
       phi_prefix_length b.bb_instructions = 0 /\
       !zs. eval_phis (s with vs_gas_readings := zs) b.bb_instructions =
            OK (s with vs_gas_readings := zs)` by
    (mp_tac (Q.INST [`s` |-> `s`, `g` |-> `g`] fmp_handoff_entry_block) >>
     simp[] >> strip_tac >> qexists_tac `b` >> simp[] >> gen_tac >>
     mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := zs`, `g` |-> `g`]
       fmp_handoff_entry_block) >>
     fs[fn_entry_state_def] >> metis_tac[optionTheory.SOME_11]) >>
  `eval_phis t b'.bb_instructions = OK t /\ phi_prefix_length b'.bb_instructions = 0` by
    (mp_tac (Q.INST [`s` |-> `t`, `g` |-> `g'`] fmp_handoff_entry_block) >>
     simp[] >> metis_tac[optionTheory.SOME_11]) >>
  qabbrev_tac `fr = <| hfr_source := X; hfr_target := X'; hfr_fn := g; hfr_fn' := g';
    hfr_root := vs'; hfr_raw_fmp := fmp; hfr_eom := eom; hfr_stack := stk;
    hfr_params := PG; hfr_infos := infos; hfr_context := observed.cu_context;
    hfr_runner := FST (fresh_ir_var sp); hfr_entry_lo := lo;
    hfr_entry_sites := sm; hfr_entry_floor := fl0 |>` >>
  `fmp_handoff_frame fr F D0 sm lo0 fl0 G tn (fmp_handoff_align s t0) t0` by
    simp[Abbr `fr`, fmp_handoff_frame_def, fmp_handoff_align_def] >>
  `!D. fmp_stretch_root D X X' vs' fmp eom /\
       fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
         sm lo stk PG G tn p fl g g' ei s t ==>
       fmp_handoff_point fr D p sm lo0 fl0 G tn ei b b' s t0` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`fr` |-> `fr`, `D0` |-> `D0`, `D` |-> `D`,
         `p` |-> `p`, `lo` |-> `lo0`, `G` |-> `G`, `tn` |-> `tn`,
         `i` |-> `ei`, `b` |-> `b`, `b'` |-> `b'`, `s` |-> `s`, `t` |-> `t`,
         `t0` |-> `t0`, `gs` |-> `gs`, `fl` |-> `fl`] fmp_handoff_entry_point) >>
     qpat_assum `fmp_handoff_frame fr F D0 sm lo0 fl0 G tn _ t0`
       (assume_tac o SRULE [Abbr `fr`]) >>
     simp[Abbr `fr`]) >>
  mp_tac (Q.INST [`fr` |-> `fr`] fmp_handoff_frame_run) >>
  impl_tac
  >- (simp[fmp_handoff_frame_transport_proved] >> rpt conj_tac
      >- simp[Abbr `fr`]
      >- (irule fmp_handoff_ordinary_proved >> simp[Abbr `fr`])
      >- (irule fmp_handoff_jump_proved >> simp[Abbr `fr`])
      >- (irule fmp_handoff_stop_proved >> simp[Abbr `fr`])
      >- (irule fmp_handoff_return_proved >> simp[Abbr `fr`])
      >- (irule fmp_handoff_backward_proved >> simp[Abbr `fr`]) >>
      mp_tac (Q.INST [`fr` |-> `fr`, `observed` |-> `observed`, `sp` |-> `sp`,
        `rpolicy` |-> `rpolicy`, `out` |-> `out`] fmp_handoff_invoke_proved) >>
      simp[Abbr `fr`]) >>
  disch_then (qspecl_then [`p`, `sm`, `lo0`, `G`, `tn`, `ei`, `b`, `b'`, `s`, `t0`] mp_tac) >>
  disch_then (qx_choose_then `rs` strip_assume_tac) >>
  qexists_tac `rs` >> simp[] >>
  qx_gen_tac `D` >> strip_tac >>
  `fmp_handoff_point fr D p sm lo0 fl0 G tn ei b b' s t0` by metis_tac[] >>
  qpat_x_assum `!D. fmp_handoff_point fr D _ _ _ _ _ _ _ _ _ _ _ ==> _`
    (qspec_then `D` mp_tac) >>
  impl_tac >- simp[Abbr `fr`] >>
  simp[Abbr `fr`] >> strip_tac >>
  irule (Q.INST [`b` |-> `b`, `b'` |-> `b'`, `t0` |-> `t0`] fmp_handoff_entry_runs) >>
  simp[] >>
  qexists_tac `t0` >> simp[] >>
  irule fmp_handoff_runs_rel_mono >>
  qpat_assum `runs_rel _ _ _` (EXISTS_TAC o rand o rator o rator o concl) >>
  simp[] >> metis_tac[fmp_handoff_entry_floor_result]
QED

Theorem fmp_handoff:
  o2FmpLoweringHandoffDefs$fmp_handoff rpolicy C form fmp eom
Proof
  simp[o2FmpLoweringHandoffDefsTheory.fmp_handoff_def] >>
  metis_tac[fmp_handoff_fn_proved]
QED
