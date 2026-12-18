Theory o2FmpHandoffDynEntry
Ancestors
  o2FmpHandoffProof o2FmpFrameEntry o2FmpHandoffDynBlock o2FmpHandoffDynSep o2FmpHandoffDynTrace
  o2FmpHandoffFrame o2FmpLoweringHandoffDefs
  fmpStageReclaimSound fmpStageBlockSimCode fmpStageFocus fmpStageRel
  o2FmpSourceSites o2FmpHandoffExit dftGasFromListTraceDefs ctxLookupAgreeHelpers o1PassContract ptrDiscipline frameContinuationReplay
  contextCodegenRel o1LowerDloadShared venomWf venomExecSemantics venomState venomInst
  o2PassContract o1PassLift fmpStageRunnerFacts fmpStageFmpStepsCallAbi
  finite_map words list

Theorem fmp_dyn_entry_gas:
  fmp_dyn_entry rpolicy observed sp out fr D gs0 G tn p fl ei s t ==>
  fmp_dyn_entry rpolicy observed sp out fr D gs0 G tn p fl ei s
    (t with vs_gas_readings := gs)
Proof
  simp[fmp_dyn_entry_def] >> metis_tac[fmp_handoff_dyn_entry_readings]
QED

Theorem fmp_dyn_visit_entry_floor[simp]:
  fmp_dyn_visit (fr with hfr_entry_floor := fl) D pt v <=> fmp_dyn_visit fr D pt v
Proof
  PairCases_on `v` >>
  simp[fmp_dyn_visit_def, fmp_dyn_expansion_def, fmp_handoff_frame_pre_def,
       fmp_handoff_frame_def, fmp_handoff_reach_def, fmp_handoff_root_def]
QED

Theorem fmp_dyn_entry_point:
  fmp_dyn_entry rpolicy observed sp out fr D gs0 G tn p fl ei s t ==>
  ?b b' t0 lo0 fl0.
    lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
    eval_phis t b'.bb_instructions = OK t /\ phi_prefix_length b'.bb_instructions = 0 /\
    t.vs_inst_idx = 0 /\
    fmp_handoff_point (fr with hfr_entry_floor := fl0) D p fr.hfr_entry_sites lo0 fl0
      G tn ei b b' s t0 /\
    (t0 = t \/
     ?id bound. get_instruction b' t.vs_inst_idx =
       SOME (mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]) /\
       !k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name t 1 t0)
Proof
  simp[fmp_dyn_entry_def] >>
  strip_tac >>
  `wf_function fr.hfr_fn /\ first_block_no_phi fr.hfr_fn` by
    (`MEM fr.hfr_fn fr.hfr_source.ctx_functions` by metis_tac[lookup_function_MEM] >>
     fs[fmp_stretch_root_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM]) >>
  `wf_function fr.hfr_fn' /\ first_block_no_phi fr.hfr_fn'` by
    metis_tac[fmp_stage_lowered_wf, fmp_stage_lowered_shape] >>
  `fn_entry_state fr.hfr_fn s /\ fn_entry_state fr.hfr_fn' t /\ t.vs_inst_idx = 0` by
    fs[fmp_stretch_entry_def, fn_entry_state_def] >>
  `fmp_stage_lowered fr.hfr_infos observed.cu_context (FST (fresh_ir_var sp))
    fr.hfr_fn fr.hfr_fn'` by metis_tac[] >>
  drule_all fmp_handoff_initial_frame_layout >>
  disch_then (qx_choosel_then [`b'`, `t0`, `lo0`, `fl0`]
    (map_every assume_tac o CONJUNCTS)) >>
  `eval_phis t b'.bb_instructions = OK t /\ phi_prefix_length b'.bb_instructions = 0` by
    (mp_tac (Q.INST [`s` |-> `t`, `g` |-> `fr.hfr_fn'`] fmp_handoff_entry_block) >>
     simp[] >> metis_tac[optionTheory.SOME_11]) >>
  `?b. lookup_block s.vs_current_bb fr.hfr_fn.fn_blocks = SOME b` by
    metis_tac[fmp_handoff_entry_block] >>
  `fmp_handoff_frame (fr with hfr_entry_floor := fl0) F D fr.hfr_entry_sites lo0 fl0
      G tn (fmp_handoff_align s t0) t0` by
    (simp[fmp_handoff_frame_def, fmp_handoff_align_def] >> metis_tac[]) >>
  qexistsl_tac [`b`, `b'`, `t0`, `lo0`, `fl0`] >> simp[] >>
  mp_tac (Q.INST [`fr` |-> `fr with hfr_entry_floor := fl0`, `D0` |-> `D`,
    `gs` |-> `gs0`, `lo` |-> `lo0`, `i` |-> `ei`] fmp_handoff_entry_point) >>
  simp[]
QED

Theorem fmp_dyn_initial_block_entry[local]:
  fmp_dyn_entry rpolicy observed sp out fr D gs0 G tn p fl ei s t ==>
  ?fl0. fmp_dyn_block_entry (fr with hfr_entry_floor := fl0) D t
Proof
  disch_tac >> drule fmp_dyn_entry_point >>
  disch_then (qx_choosel_then [`b`, `b'`, `t0`, `lo0`, `fl0`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `fl0` >> simp[fmp_dyn_block_entry_def] >>
  qx_gen_tac `tphi` >> disch_tac >>
  `tphi = t` by
    (qpat_x_assum `enters_block _ _ _` mp_tac >>
     simp[enters_block_def] >> strip_tac >> gvs[venom_state_component_equality]) >>
  simp[] >>
  qexists_tac `<| fdp_prefix := p; fdp_sites := fr.hfr_entry_sites;
    fdp_lo := lo0; fdp_floor := fl0; fdp_prov := G; fdp_taint := tn;
    fdp_inst := ei; fdp_source := s; fdp_target := t0; fdp_restored := F |>` >>
  simp[fmp_dyn_block_point_def] >> fs[] >> metis_tac[]
QED

Theorem fmp_handoff_dyn_trace:
  !rpolicy observed sp out fr D gs0 G tn p fl ei s t gs fuel vs.
    fmp_dyn_entry rpolicy observed sp out fr D gs0 G tn p fl ei s t /\
    vs = o2FmpLoweringHandoffDefs$frame_visits [] (trace_function fuel fr.hfr_target
      fr.hfr_fn' (t with vs_gas_readings := gs)) ==>
    !k. k < LENGTH vs ==> ?pt. fmp_dyn_visit fr D pt (EL k vs)
Proof
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule fmp_dyn_entry_gas >> disch_then (qspec_then `gs` assume_tac) >>
  qabbrev_tac `w = t with vs_gas_readings := gs` >>
  qpat_assum `fmp_dyn_entry rpolicy observed sp out fr D gs0 G tn p fl ei s w`
    (qx_choose_then `fl0` assume_tac o MATCH_MP fmp_dyn_initial_block_entry) >>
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
  `fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry` by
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
  `!n d x bb u.
     fmp_dyn_block_entry fr0 D x /\
     lookup_block x.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
     eval_phis x bb.bb_instructions = OK u ==>
     fmp_dyn_block_covered fr0 D bb d n (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
     mp_tac (Q.INST [`fr` |-> `fr0`, `D` |-> `D`, `s` |-> `x`, `bb` |-> `bb`,
       `u` |-> `u`, `d` |-> `d`, `fuel` |-> `n`] fmp_dyn_block_entered_covered) >>
     fs[Abbr `fr0`] >> disch_then irule >>
     rpt strip_tac >>
     mp_tac (Q.INST [`fr` |-> `fr with hfr_entry_floor := fl0`, `D` |-> `D`,
       `rpolicy` |-> `rpolicy`, `observed` |-> `observed`, `sp` |-> `sp`, `out` |-> `out`,
       `pt` |-> `pt`, `b'` |-> `bb`, `d` |-> `d`, `fuel` |-> `n`]
       fmp_dyn_block_point_covered) >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`p` |-> `[]`, `ctx` |-> `fr.hfr_target`, `fn` |-> `fr.hfr_fn'`,
    `P` |-> `fmp_dyn_block_entry fr0 D`, `Q` |-> `\visit. ?pt. fmp_dyn_visit fr0 D pt visit`]
    fmp_dyn_trace_blocks_ind) >>
  BETA_TAC >> impl_tac
  >- (conj_tac >> rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
      first_x_assum drule_all >> simp[fmp_dyn_block_covered_def, Abbr `fr0`] >> metis_tac[]) >>
  disch_then (qspecl_then [`fuel`, `0`, `w`] mp_tac) >>
  simp[Abbr `fr0`, EVERY_EL]
QED

Theorem fmp_dyn_entry_intro:
  lookup_function g.fn_name X.ctx_functions = SOME g /\
  lookup_function g.fn_name X'.ctx_functions = SOME g' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp g out /\
  out.fpo_function = g' /\
  fmp_lowering_view X' g observed /\
  fmp_stretch_callees X X' vs' fmp eom g /\
  fmp_stretch_root D X X' vs' fmp eom /\
  fmp_stretch_entry D X
    (fmp_src_root vs' fmp gs0) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t ==>
  ?fr. fmp_dyn_entry rpolicy observed sp out fr D gs0 G tn p fl ei s t /\
       fr.hfr_fn' = g' /\ fr.hfr_target = X'
Proof
  simp[] >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `MEM g X.ctx_functions` by metis_tac[lookup_function_MEM] >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  drule_all fmp_observed_lowering_at >> disch_then (qx_choose_then `infos` strip_assume_tac) >>
  qexists_tac `<| hfr_source := X; hfr_target := X'; hfr_fn := g; hfr_fn' := g';
    hfr_root := vs'; hfr_raw_fmp := fmp; hfr_eom := eom; hfr_stack := stk;
    hfr_params := PG; hfr_infos := infos; hfr_context := observed.cu_context;
    hfr_runner := FST (fresh_ir_var sp); hfr_entry_lo := lo; hfr_entry_sites := sm;
    hfr_entry_floor := fl |>` >>
  gvs[fmp_dyn_entry_def]
QED
