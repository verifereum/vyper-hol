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

Theorem fmp_dyn_entry_intro:
  lookup_function g.fn_name X.ctx_functions = SOME g /\
  lookup_function g.fn_name X'.ctx_functions = SOME g' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp g out /\
  out.fpo_function = g' /\
  fmp_lowering_view X' g observed /\
  fmp_stretch_callees Del X X' vs' fmp eom g /\
  fmp_stretch_root D X X' vs' fmp eom gs0 /\
  fmp_stretch_entry D X
    (fmp_src_root vs' fmp gs0) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t ==>
  ?fr. fmp_dyn_entry rpolicy observed sp out fr D gs0 G tn p fl ei s t /\
       fr.hfr_fn' = g' /\ fr.hfr_target = X' /\
       fr.hfr_source = X /\ fr.hfr_fn = g /\ fr.hfr_del = Del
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
    hfr_entry_floor := fl; hfr_filling := gs0; hfr_del := Del |>` >>
  gvs[fmp_dyn_entry_def]
QED
