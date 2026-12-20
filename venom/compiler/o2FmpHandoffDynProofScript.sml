Theory o2FmpHandoffDynProof
Ancestors
  o2FmpHandoffDynRun o2FmpHandoffDynWalkAlloc o2FmpHandoffDynEntry
  o2FmpHandoffDynTail o2FmpHandoffDynJump o2FmpHandoffDynCall
  o2FmpHandoffDynWalk o2FmpHandoffDynTransfer o2FmpHandoffDynRoots
  o2FmpHandoffDynBlock o2FmpHandoffDynTrace o2FmpHandoffDynSep o2FmpHandoffFrame
  o2FmpLoweringHandoffDefs o2FmpHandoffOrdinary o2FmpHandoffProof
  o2FmpHandoffExit o2FmpSourceSites o1PassLift o1PassContract o2PassContract venomPassDispatcher
  fmpStageReclaimSound fmpStageRel fmpStageRunnerFacts fmpStageFmpStepsCallAbi
  dftGasFromListTraceDefs contextCodegenRel ctxLookupAgreeHelpers ptrDiscipline
  venomExecSemantics venomWf venomState venomInst finite_map arithmetic list

Theorem fmp_dyn_block_map_ind[local]:
  wf_function fr.hfr_fn /\ wf_function fr.hfr_fn' /\
  fr.hfr_context = observed.cu_context /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_source.ctx_functions = SOME fr.hfr_fn /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fr.hfr_fn out /\
  out.fpo_function = fr.hfr_fn' /\
  fmp_lowering_view fr.hfr_target fr.hfr_fn observed /\
  fmp_stretch_callees fr.hfr_del fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom fr.hfr_fn /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn \/
   LENGTH (fn_user_param_insts fr.hfr_fn) <= LENGTH fr.hfr_params) ==>
  !bb d fuel vs rest k pt rmap.
    fmp_dyn_block_map_input fr D bb d fuel vs rest k pt rmap /\
    (!w. fmp_dyn_next_block fr bb fuel rest pt w ==>
      ?tphi ev i. enters_block fr.hfr_fn' w tphi /\ HD rest = (ev,fr.hfr_fn',i,tphi)) /\
    (!w tphi bb1 next j mapp.
      fmp_dyn_next_block fr bb fuel rest pt w /\
      fmp_dyn_entered_point fr D w tphi bb1 next /\ DROP j vs = rest /\
      fmp_dyn_generation_map fr next (o2DynRootsDefs$roots_at vs j) mapp /\
      FDOM mapp = FDOM (o2DynRootsDefs$roots_at vs j).re_sites ==>
      fmp_dyn_mapped_suffix fr D vs j next mapp) ==>
    fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  map_every qx_gen_tac [`bb`,`d`,`fuel`,`vs`,`rest`] >>
  `!n k pt rmap.
      n = LENGTH ((case lookup_block pt.fdp_source.vs_current_bb fr.hfr_fn.fn_blocks of
          NONE => [] | SOME b => b.bb_instructions)) - pt.fdp_source.vs_inst_idx /\
      fmp_dyn_block_map_input fr D bb d fuel vs rest k pt rmap /\
      (!w. fmp_dyn_next_block fr bb fuel rest pt w ==>
        ?tphi ev i. enters_block fr.hfr_fn' w tphi /\ HD rest = (ev,fr.hfr_fn',i,tphi)) /\
      (!w tphi bb1 next j mapp.
        fmp_dyn_next_block fr bb fuel rest pt w /\
        fmp_dyn_entered_point fr D w tphi bb1 next /\ DROP j vs = rest /\
        fmp_dyn_generation_map fr next (o2DynRootsDefs$roots_at vs j) mapp /\
        FDOM mapp = FDOM (o2DynRootsDefs$roots_at vs j).re_sites ==>
        fmp_dyn_mapped_suffix fr D vs j next mapp) ==>
      fmp_dyn_mapped_suffix fr D vs k pt rmap` suffices_by metis_tac[] >>
  completeInduct_on `n` >> rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_dyn_block_map_input _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_dyn_block_map_input_def]) >>
  qpat_assum `fmp_dyn_block_point _ _ _ _` (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def]) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  `!m next mapp.
    next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
    next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
    (!w. exec_block fuel fr.hfr_target bb pt.fdp_target = OK w /\ ~w.vs_halted ==>
      exec_block fuel fr.hfr_target bb next.fdp_target = OK w) /\
    fmp_dyn_block_map_input fr D bb d fuel vs rest m next mapp ==>
    fmp_dyn_mapped_suffix fr D vs m next mapp` by
    (rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
     qpat_x_assum `!m. m < n ==> _`
       (qspec_then `LENGTH b.bb_instructions - SUC pt.fdp_source.vs_inst_idx` mp_tac) >>
     impl_tac >- fs[get_instruction_def, AllCaseEqs()] >>
     disch_then (qspecl_then [`m`,`next`,`mapp`] mp_tac) >> simp[] >>
     strip_tac >> first_x_assum irule >>
     `!w. fmp_dyn_next_block fr bb fuel rest next w ==> fmp_dyn_next_block fr bb fuel rest pt w` by
       (simp[fmp_dyn_next_block_def] >> rpt strip_tac >> metis_tac[exec_result_11]) >>
     metis_tac[]) >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  Cases_on `decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn pt.fdp_source`
  >- (`rest = []` by metis_tac[fmp_dyn_block_decode_stop, exec_result_distinct] >>
      irule (Q.INST [`bt` |-> `bb`, `d` |-> `d`, `fuel` |-> `fuel`] fmp_dyn_mapped_suffix_decode_stop) >>
      metis_tac[APPEND_NIL]) >>
  Cases_on `in_revert_forward fr.hfr_fn pt.fdp_source`
  >- (`rest = []` by metis_tac[fmp_dyn_block_revert, exec_result_distinct] >>
      irule (Q.INST [`bt` |-> `bb`, `d` |-> `d`, `fuel` |-> `fuel`] fmp_dyn_mapped_suffix_revert) >>
      metis_tac[APPEND_NIL]) >>
  Cases_on `pt.fdp_inst.inst_opcode = SETFMP`
  >- (mp_tac (Q.INST [`rest` |-> `rest`] fmp_dyn_block_map_setfmp) >> metis_tac[]) >>
  Cases_on `pt.fdp_inst.inst_opcode = DALLOCA`
  >- (mp_tac (Q.INST [`rest` |-> `rest`] fmp_dyn_block_map_dalloca) >> metis_tac[]) >>
  Cases_on `pt.fdp_inst.inst_opcode = INVOKE`
  >- (mp_tac (Q.INST [`rest` |-> `rest`] fmp_dyn_block_map_invoke) >> metis_tac[]) >>
  Cases_on `pt.fdp_inst.inst_opcode = RETPC_PARAM`
  >- (mp_tac (Q.INST [`rest` |-> `rest`] fmp_dyn_block_map_retpc) >> metis_tac[]) >>
  Cases_on `is_terminator pt.fdp_inst.inst_opcode`
  >- (mp_tac (Q.INST [`rest` |-> `rest`] fmp_dyn_block_map_terminator) >>
      impl_tac >-
        (simp[GSYM fmp_dyn_next_block_def] >>
         map_every qx_gen_tac [`j`,`w`,`tphi`,`bb1`,`npt`,`mapp`] >>
         DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
         qpat_assum `!w tphi bb1 next j mapp. fmp_dyn_next_block _ _ _ _ _ _ /\ _ ==> _`
           (qspecl_then [`w`,`tphi`,`bb1`,`npt`,`j`,`mapp`] mp_tac) >>
         simp[fmp_dyn_entered_point_def, fmp_dyn_next_block_def] >>
         metis_tac[fmp_dyn_next_block_def]) >>
      simp[]) >>
  mp_tac (Q.INST [`rest` |-> `rest`] fmp_dyn_block_map_ordinary) >>
  simp[MEM] >> metis_tac[]
QED

Triviality fmp_dyn_visit_map_entry_floor[simp]:
  fmp_dyn_visit_map (fr with hfr_entry_floor := fl) pt vs k a rmap <=>
  fmp_dyn_visit_map fr pt vs k a rmap
Proof
  simp[fmp_dyn_visit_map_def, fmp_dyn_generation_map_def,
       fmp_dyn_live_generation_def, fmp_dyn_live_def]
QED

Theorem fmp_handoff_dyn_map:
  !rpolicy observed sp out fr D gs0 G tn p fl ei s t gs fuel vs.
    fmp_dyn_entry rpolicy observed sp out fr D gs0 G tn p fl ei s t /\
    (!fuel'. gas_event_pad (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
               (gas_events_blocks fuel' fr.hfr_source fr.hfr_fn s)
               s.vs_gas_readings gs) /\
    vs = o2DynRootsDefs$frame_visits [] (trace_function fuel fr.hfr_target
      fr.hfr_fn' (t with vs_gas_readings := gs)) ==>
    ?rmap. !k. k < LENGTH vs ==> ?pt a.
      fmp_dyn_visit fr D pt (EL k vs) /\ fmp_dyn_visit_map fr pt vs k a rmap /\
      (pt.fdp_target = SND (SND (SND (EL k vs))) ==> a = k) /\
      !event i t' c z.
        EL k vs = (event,fr.hfr_fn',i,t') /\ i.inst_opcode = BUMP /\
        o2DynRootsDefs$dyn_alloc_site i t' = SOME (c,z) ==>
        pt.fdp_inst.inst_opcode = DALLOCA /\
        FLOOKUP rmap
          (i.inst_id, SUC (option_CASE
             (FLOOKUP (o2DynRootsDefs$roots_at vs k).re_counts i.inst_id) 0 I)) =
          SOME (w2n pt.fdp_source.vs_fmp,z)
Proof
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule fmp_dyn_entry_gas >> disch_then (qspec_then `gs` assume_tac) >>
  qabbrev_tac `w = t with vs_gas_readings := gs` >>
  qpat_assum `fmp_dyn_entry rpolicy observed sp out fr D gs0 G tn p fl ei s w`
    (qx_choosel_then [`b`,`bb`,`t0`,`lo0`,`fl0`]
      (map_every assume_tac o CONJUNCTS) o MATCH_MP fmp_dyn_entry_point) >>
  qabbrev_tac `fr0 = fr with hfr_entry_floor := fl0` >>
  qpat_assum `fmp_dyn_entry rpolicy observed sp out fr D gs0 G tn p fl ei s w`
    (map_every assume_tac o CONJUNCTS o SRULE
      [fmp_dyn_entry_def]) >>
  `wf_function fr.hfr_fn /\ first_block_no_phi fr.hfr_fn` by
    (`MEM fr.hfr_fn fr.hfr_source.ctx_functions` by metis_tac[lookup_function_MEM] >>
     fs[fmp_stretch_root_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM]) >>
  `wf_function fr.hfr_fn'` by metis_tac[fmp_stage_lowered_wf] >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  `observed.cu_context.ctx_entry = fr.hfr_source.ctx_entry` by
    fs[fmp_stretch_root_def, fmp_lowering_view_def] >>
  `fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp` by fs[fmp_stretch_entry_def] >>
  Q.SUBGOAL_THEN `fn_is_context_entry fr.hfr_source fr.hfr_fn \/
    LENGTH (fn_user_param_insts fr.hfr_fn) <= LENGTH fr.hfr_params` assume_tac
  >- (drule_all fmp_handoff_entry_param_bound >> simp[]) >>
  `trace_function fuel fr.hfr_target fr.hfr_fn' w =
    trace_blocks [] 0 fuel fr.hfr_target fr.hfr_fn' w` by
    (`fn_entry_state fr.hfr_fn' w` by fs[fmp_stretch_entry_def] >>
     gvs[fn_entry_state_def, trace_function_def] >>
     AP_TERM_TAC >> simp[venom_state_component_equality]) >>
  `fn_entry_state fr.hfr_fn s` by fs[fmp_stretch_entry_def] >>
  `eval_phis s b.bb_instructions = OK s /\ phi_prefix_length b.bb_instructions = 0 /\
    lookup_block s.vs_current_bb fr.hfr_fn.fn_blocks = SOME b` by
    (qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_handoff_point_def]) >>
     fs[Abbr `fr0`] >> drule_all fmp_handoff_entry_block >> metis_tac[optionTheory.SOME_11]) >>
  `!k. gas_events_blocks (SUC k) fr.hfr_source fr.hfr_fn s =
       frame_events_rest k fr.hfr_source fr.hfr_fn s` by
    (gen_tac >> `s.vs_inst_idx = 0` by fs[fn_entry_state_def] >>
     CONV_TAC (LHS_CONV (REWR_CONV gasEventsTheory.gas_events_blocks_def)) >>
     simp[o2RunStackEventsTheory.frame_events_rest_def]) >>
  `t0.vs_gas_readings = w.vs_gas_readings` by
    (Cases_on `t0 = w` >- simp[] >>
     qpat_x_assum `t0 = w \/ _` strip_assume_tac >>
     qpat_x_assum `!k. fmp_target_run k _ _ _ _ _`
       (qspec_then `0` (strip_assume_tac o SRULE [fmp_target_run_def])) >>
     gvs[] >> fs[get_instruction_def] >> Cases_on `bb.bb_instructions` >>
     gvs[analysisSimDefsTheory.run_insts_def, AllCaseEqs()] >>
     mp_tac (Q.INST [`inst` |-> `mk_inst id INITIAL_FMP [Lit bound] [FST (fresh_ir_var sp)]`,
       `fuel` |-> `0`, `ctx` |-> `fr.hfr_target`, `s` |-> `w`, `s'` |-> `t1`]
       oracleExecPropsTheory.step_inst_noninvoke_gas_readings) >> simp[mk_inst_def]) >>
  `frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
      fr.hfr_source fr.hfr_fn gs0 p s t0` by
    (irule fmp_handoff_entry_gas_link >> simp[Abbr `w`] >>
     qexistsl_tac [`D`,`G`,`fr.hfr_params`,`ei`,`fr.hfr_eom`,`fl`,`fr.hfr_raw_fmp`,
       `fr.hfr_fn'`,`fr.hfr_entry_lo`,`fr.hfr_entry_sites`,`fr.hfr_stack`,`t with vs_gas_readings := gs`,`tn`,`fr.hfr_root`] >>
     fs[]) >>
  qabbrev_tac `pt = <| fdp_prefix := p; fdp_sites := fr.hfr_entry_sites;
    fdp_lo := lo0; fdp_floor := fl0; fdp_prov := G; fdp_taint := tn;
    fdp_inst := ei; fdp_source := s; fdp_target := t0; fdp_restored := F |>` >>
  `fmp_dyn_entered_point fr0 D w w bb pt` by
    (simp[fmp_dyn_entered_point_def, fmp_dyn_block_point_def, Abbr `fr0`, Abbr `pt`] >>
     `enters_block fr.hfr_fn' w w` by
       (simp[enters_block_def] >> qexistsl_tac [`bb`,`w`] >>
        simp[] >> simp[venom_state_component_equality]) >>
     metis_tac[]) >>
  `fmp_dyn_mapped_suffix fr0 D vs 0 pt FEMPTY` by
    (mp_tac (Q.INST [`fr` |-> `fr0`, `D` |-> `D`] fmp_dyn_mapped_blocks_ind) >>
     impl_tac >-
       (simp[Abbr `fr0`] >>
        mp_tac (Q.INST [`fr` |-> `fr with hfr_entry_floor := fl0`,
          `rpolicy` |-> `rpolicy`, `observed` |-> `observed`, `sp` |-> `sp`, `out` |-> `out`]
          fmp_dyn_block_map_ind) >>
        simp[]) >>
     disch_then (qspecl_then [`fuel`,`0`,`w`,`w`,`bb`,`pt`,`vs`,`0`,`FEMPTY`] mp_tac) >>
     simp[Abbr `fr0`, fmp_dyn_generation_map_def, o2DynRootsDefsTheory.empty_roots_def]) >>
  qpat_x_assum `fmp_dyn_mapped_suffix fr0 D vs 0 pt FEMPTY`
    (qx_choose_then `rmap` (map_every assume_tac o CONJUNCTS) o
     SRULE [fmp_dyn_mapped_suffix_def]) >>
  qexists_tac `rmap` >> rpt strip_tac >>
  PURE_REWRITE_TAC [GSYM fmp_dyn_certified_visit_def] >>
  qunabbrev_tac `fr0` >>
  qpat_assum `!m. m < LENGTH vs ==> fmp_dyn_certified_visit _ D vs m rmap`
    (qspec_then `k` (fn cert =>
      qpat_assum `k < LENGTH vs` (mp_tac o MATCH_MP cert))) >>
  PURE_REWRITE_TAC [fmp_dyn_certified_visit_def, fmp_dyn_visit_entry_floor,
    fmp_dyn_visit_map_entry_floor] >>
  simp[]
QED

Theorem fmp_handoff_dyn_sep:
  !rpolicy C form Del fmp eom.
    o2FmpLoweringHandoffDefs$fmp_handoff_dyn_sep rpolicy C form Del fmp eom
Proof
  simp[o2FmpLoweringHandoffDefsTheory.fmp_handoff_dyn_sep_def, LET_THM,
       o2FmpLoweringHandoffDefsTheory.dyn_sep_guard_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_dyn_entry_intro >> disch_then (qx_choose_then `fr` strip_assume_tac) >>
  gen_tac >>
  qabbrev_tac `vs = o2DynRootsDefs$frame_visits []
    (trace_function fuel fr.hfr_target fr.hfr_fn' (t))` >>
  mp_tac (Q.SPECL [`rpolicy`,`observed`,`sp`,`out`,`fr`,`D`,`gs0`,`G`,`tn`,
    `p`,`fl`,`ei`,`s`,`t`,`t.vs_gas_readings`,`fuel`,`vs`] fmp_handoff_dyn_map) >>
  impl_tac >- simp[Abbr `vs`] >>
  disch_then (qx_choose_then `rmap` assume_tac) >>
  `o2FmpLoweringHandoffDefs$dyn_sep vs` by
    (mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `rmap` |-> `rmap`]
       fmp_dyn_certified_trace_separates) >>
     simp[fmp_dyn_certified_visit_def]) >>
  qunabbrev_tac `vs` >>
  qpat_assum `fr.hfr_fn' = form 38 g` (fn fn_eq =>
    qpat_assum `fr.hfr_target = stretch_ctx C form 38 g` (fn ctx_eq =>
      qpat_assum `o2FmpLoweringHandoffDefs$dyn_sep _` (ACCEPT_TAC o SUBS [fn_eq, ctx_eq])))
QED

val _ =
  if List.all (null o free_vars o concl)
      [fmp_handoff_dyn_entry_readings, fmp_handoff_dyn_map,
       o2FmpHandoffDynBoundsTheory.fmp_handoff_dyn_bounds,
       o2FmpHandoffDynMapTheory.fmp_handoff_dyn_disjoint]
  then ()
  else raise Fail "Free variables in the FmpLowering proof statements"
