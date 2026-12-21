Theory o2FmpHandoffDynCall
Ancestors
  o2FmpHandoffDynWalk o2FmpHandoffDynTransfer o2FmpHandoffDynMap
  o2FmpHandoffProof o2FrameRunner frameContinuationReplay
  o2FmpHandoffDynBlock o2FmpHandoffDynRoots o2FmpHandoffDynSep
  o2FmpHandoffDynTrace o2FmpHandoffFrame o2FmpHandoffOrdinary
  o2FmpBackward o2FmpHandoffInvoke o2FmpHandoffControl
  o2FmpLoweringHandoffDefs
  fmpStageFmpStepsLive fmpStageRel fmpStageFocus fmpLowerDefs
  dftGasFromListTraceDefs memLocDefs ptrDiscipline venomInstProps
  venomPassSchedule venomPassDispatcher passSimulationDefs irSupply ctxLookupAgreeHelpers
  venomInst venomState venomWf venomExecSemantics venomExecProps
  finite_map pred_set arithmetic rich_list list

Triviality fmp_dyn_call_access_free:
  MEM inst.inst_opcode [ASSIGN; INVOKE; RETPC_PARAM; FMP_PARAM] ==>
  inst.inst_opcode <> BUMP /\
  o2DynRootsDefs$dyn_alloc_site inst s = NONE /\
  ~o2FmpLoweringHandoffDefs$gen_access R (ev,fn,inst,s) g r
Proof
  Cases_on `r` >> simp[MEM] >>
  strip_tac >> simp[o2DynRootsDefsTheory.dyn_alloc_site_def,
    o2FmpLoweringHandoffDefsTheory.gen_access_def, mem_read_ops_def, mem_write_ops_def]
QED

Triviality fmp_dyn_call_restrict:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  fmp_handoff_frame_pre fr next.fdp_restored D next.fdp_prefix next.fdp_sites
    next.fdp_lo next.fdp_floor next.fdp_prov next.fdp_taint next.fdp_inst
    (fmp_handoff_align next.fdp_source next.fdp_target) next.fdp_target /\
  next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
  next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
  pt.fdp_inst.inst_opcode <> SETFMP /\
  next.fdp_sites SUBMAP pt.fdp_sites /\
  next.fdp_prov = DRESTRICT pt.fdp_prov (COMPL (set pt.fdp_inst.inst_outputs)) /\
  R'.re_sites = R.re_sites /\
  R'.re_vars = DRESTRICT R.re_vars (COMPL (set pt.fdp_inst.inst_outputs UNION more)) /\
  fmp_dyn_generation_map fr pt R rmap ==>
  fmp_dyn_generation_map fr next R' rmap /\
  !g. fmp_dyn_live_generation fr next R' g ==> fmp_dyn_live_generation fr pt R g
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `pt` |-> `pt`] fmp_dyn_point_active) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  `!v g. MEM v (fmp_dyn_live fr next) /\ FLOOKUP R'.re_vars v = SOME g ==>
    MEM v (fmp_dyn_live fr pt) /\ FLOOKUP R.re_vars v = SOME g /\
    FLOOKUP next.fdp_prov v = FLOOKUP pt.fdp_prov v` by
    (simp[FLOOKUP_DRESTRICT, AllCaseEqs()] >>
     rpt strip_tac >>
     mp_tac (Q.INST [`fr` |-> `fr`, `pt` |-> `pt`, `next` |-> `next`, `v` |-> `v`]
       fmp_dyn_live_back) >> simp[]) >>
  conj_tac
  >- (mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `pt` |-> `pt`, `next` |-> `next`,
        `R` |-> `R`, `R'` |-> `R'`, `rmap` |-> `rmap`] fmp_dyn_generation_map_restrict) >>
      impl_tac >- (simp[] >>
      qpat_assum `fmp_dyn_generation_map _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [fmp_dyn_generation_map_def]) >>
      simp[fmp_dyn_live_generation_def] >> metis_tac[]) >> simp[]) >>
  fs[fmp_dyn_live_generation_def] >> metis_tac[]
QED

Triviality fmp_dyn_call_certify_prefix:
  k <= j /\ rmap SUBMAP rmap1 /\
  fmp_dyn_mapped_suffix fr D vs j next rmap1 /\
  fmp_dyn_generation_map fr pt (o2DynRootsDefs$roots_at vs k) rmap /\
  k < LENGTH vs /\ SND (SND (SND (EL k vs))) = pt.fdp_target /\
  (!m. k <= m /\ m < j /\ m < LENGTH vs ==>
    fmp_dyn_visit fr D pt (EL m vs) /\
    (SND (SND (SND (EL m vs))) = pt.fdp_target ==> m = k) /\
    (o2DynRootsDefs$roots_at vs m).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites /\
    !ev fn inst s. EL m vs = (ev,fn,inst,s) ==>
      MEM inst.inst_opcode [ASSIGN; INVOKE; RETPC_PARAM; FMP_PARAM]) /\
  (!gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs j gen /\
    FLOOKUP (o2DynRootsDefs$roots_at vs j).re_sites gen = SOME (c,z) ==>
    fmp_dyn_live_generation fr next (o2DynRootsDefs$roots_at vs j) gen) /\
  (j < LENGTH vs ==>
    (o2DynRootsDefs$roots_at vs j).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites /\
    !g. fmp_dyn_live_generation fr next (o2DynRootsDefs$roots_at vs j) g ==>
      fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) g) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `!m g r. k <= m /\ m < j /\ m < LENGTH vs ==>
      ~o2FmpLoweringHandoffDefs$gen_access (o2DynRootsDefs$roots_at vs m) (EL m vs) g r` by
    (rpt strip_tac >> qpat_assum `!m. _ ==> fmp_dyn_visit _ _ _ _ /\ _`
       (qspec_then `m` mp_tac) >> simp[] >>
     qabbrev_tac `visit = EL m vs` >> PairCases_on `visit` >>
     metis_tac[fmp_dyn_call_access_free]) >>
  `!gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs k gen /\
     FLOOKUP (o2DynRootsDefs$roots_at vs k).re_sites gen = SOME (c,z) ==>
     fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) gen` by
    (rpt strip_tac >> drule (Q.INST [`j` |-> `j`] fmp_dyn_demanded_split) >>
     strip_tac >> metis_tac[o2FmpLoweringHandoffDefsTheory.gen_demanded_def, LESS_EQ_LESS_TRANS]) >>
  mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `vs` |-> `vs`, `pt` |-> `pt`,
    `k` |-> `k`, `j` |-> `j`, `rmap` |-> `rmap`, `rmap1` |-> `rmap1`, `next` |-> `next`]
    fmp_dyn_mapped_suffix_prepend) >>
  impl_tac >- (simp[] >> rpt gen_tac >> strip_tac >> rpt strip_tac >>
  qpat_assum `!m. _ ==> fmp_dyn_visit _ _ _ _ /\ _` (qspec_then `m` mp_tac) >>
  simp[] >> strip_tac >> simp[fmp_dyn_certified_visit_def] >>
  qexistsl_tac [`pt`, `k`] >> simp[] >>
  conj_tac
  >- (irule fmp_dyn_visit_map_submap >>
      qexists_tac `rmap` >>
      simp[fmp_dyn_visit_map_def] >> conj_tac
      >- (irule SUBMAP_TRANS >> qexists_tac `rmap1` >> simp[]) >>
      rpt strip_tac >>
      qpat_assum `!gen c z. gen_demanded vs k gen /\ _ ==> _` irule >>
      simp[] >> fs[o2FmpLoweringHandoffDefsTheory.gen_demanded_def] >>
      metis_tac[LESS_EQ_TRANS]) >>
  metis_tac[fmp_dyn_call_access_free]) >> simp[]
QED

Triviality fmp_dyn_call_visit_position:
  fmp_dyn_visit fr D pt (ev,fr.hfr_fn',i,s) ==>
  lookup_block s.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb ==>
  get_instruction bb s.vs_inst_idx = SOME i
Proof
  PairCases_on `ev` >> simp[fmp_dyn_visit_def] >> metis_tac[optionTheory.SOME_11]
QED

Triviality fmp_dyn_param_roots:
  SUC k < LENGTH vs /\
  EL k vs = (ev,fn,i,s) /\ EL (SUC k) vs = (ev',fn,i',t) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx < t.vs_inst_idx /\
  MEM i.inst_opcode [INVOKE; RETPC_PARAM; FMP_PARAM] ==>
  (o2DynRootsDefs$roots_at vs (SUC k)).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites /\
  (o2DynRootsDefs$roots_at vs (SUC k)).re_vars =
    DRESTRICT (o2DynRootsDefs$roots_at vs k).re_vars (COMPL (set i.inst_outputs))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `i.inst_opcode <> PHI` by fs[MEM] >>
  drule_all fmp_dyn_roots_at_in_block >> strip_tac >>
  Cases_on `i.inst_outputs` >> fs[MEM, o2DynRootsDefsTheory.gen_step_def, o2DynRootsDefsTheory.gen_derived_root_def,
     o2DynRootsDefsTheory.dyn_alloc_site_def, set_prov_def]
QED

Triviality fmp_dyn_retpc_roots:
  DROP k vs = pre ++ ((ev',fr.hfr_fn',i',v)::tail) /\ k <= LENGTH vs /\
  pt.fdp_inst.inst_opcode = RETPC_PARAM /\
  EVERY (fmp_dyn_visit fr D pt) pre /\
  lookup_block pt.fdp_target.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  v.vs_current_bb = pt.fdp_target.vs_current_bb /\
  v.vs_inst_idx = pt.fdp_target.vs_inst_idx + LENGTH pre /\
  (pre = [(([],d,pt.fdp_inst.inst_id),fr.hfr_fn',pt.fdp_inst,pt.fdp_target)] \/
   ?id m s1. pre = [(([],d,id),fr.hfr_fn',
      mk_inst id FMP_PARAM [Lit (n2w m)] [fr.hfr_runner],pt.fdp_target);
      (([],d,pt.fdp_inst.inst_id),fr.hfr_fn',set_param_index (SUC m) pt.fdp_inst,s1)] /\
    s1.vs_current_bb = pt.fdp_target.vs_current_bb /\ s1.vs_inst_idx = SUC pt.fdp_target.vs_inst_idx) ==>
  k + LENGTH pre < LENGTH vs /\
  (!m. k <= m /\ m < k + LENGTH pre ==>
     (o2DynRootsDefs$roots_at vs m).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites) /\
  (o2DynRootsDefs$roots_at vs (k + LENGTH pre)).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites /\
  ?more. (o2DynRootsDefs$roots_at vs (k + LENGTH pre)).re_vars =
    DRESTRICT (o2DynRootsDefs$roots_at vs k).re_vars
      (COMPL (set pt.fdp_inst.inst_outputs UNION more))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_dyn_trace_prefix_indices >> strip_tac >>
  `k + LENGTH pre < LENGTH vs /\
    EL (k + LENGTH pre) vs = (ev',fr.hfr_fn',i',v)` by
    (qpat_assum `DROP (k + LENGTH pre) vs = _`
       (mp_tac o MATCH_MP fmp_dyn_drop_cons) >> simp[]) >>
  qpat_assum `!j. j < LENGTH pre ==> _`
    (fn th => map_every assume_tac [Q.SPEC `0` th, Q.SPEC `1` th]) >>
  qpat_x_assum `pre = [_] \/ _` strip_assume_tac >> gvs[]
  >- (`get_instruction bb pt.fdp_target.vs_inst_idx = SOME pt.fdp_inst` by
        metis_tac[fmp_dyn_call_visit_position] >>
      `SUC k = k+1 /\ pt.fdp_target.vs_inst_idx < v.vs_inst_idx` by decide_tac >>
      mp_tac (Q.INST [`i` |-> `pt.fdp_inst`, `k` |-> `k`, `s` |-> `pt.fdp_target`,
        `t` |-> `v`, `bb` |-> `bb`, `vs` |-> `vs`, `fn` |-> `fr.hfr_fn'`,
        `ev` |-> `([],d,pt.fdp_inst.inst_id)`, `ev'` |-> `ev'`, `i'` |-> `i'`]
        fmp_dyn_param_roots) >> simp[] >> strip_tac >> simp[] >>
      conj_tac >- (rpt strip_tac >> `m = k` by decide_tac >> simp[]) >>
      qexists_tac `{} : string set` >> simp[]) >>
  qabbrev_tac `fmp = mk_inst id FMP_PARAM [Lit (n2w m)] [fr.hfr_runner]` >>
  qabbrev_tac `ret = set_param_index (SUC m) pt.fdp_inst` >>
  `get_instruction bb pt.fdp_target.vs_inst_idx = SOME fmp /\
   get_instruction bb s1.vs_inst_idx = SOME ret` by
    metis_tac[fmp_dyn_call_visit_position] >>
  `SUC k = k+1 /\ SUC (k+1) = k+2 /\
   pt.fdp_target.vs_inst_idx < s1.vs_inst_idx /\ s1.vs_inst_idx < v.vs_inst_idx` by
    decide_tac >>
  mp_tac (Q.INST [`i` |-> `fmp`, `k` |-> `k`, `s` |-> `pt.fdp_target`,
    `t` |-> `s1`, `bb` |-> `bb`, `vs` |-> `vs`, `fn` |-> `fr.hfr_fn'`,
    `ev` |-> `([],d,id)`, `ev'` |-> `([],d,pt.fdp_inst.inst_id)`, `i'` |-> `ret`]
    fmp_dyn_param_roots) >> simp[Abbr `fmp`, mk_inst_def] >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `ret`, `k` |-> `k+1`, `s` |-> `s1`, `t` |-> `v`,
    `bb` |-> `bb`, `vs` |-> `vs`, `fn` |-> `fr.hfr_fn'`,
    `ev` |-> `([],d,pt.fdp_inst.inst_id)`, `ev'` |-> `ev'`, `i'` |-> `i'`]
    fmp_dyn_param_roots) >> simp[Abbr `ret`, set_param_index_def] >> strip_tac >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> `m' = k \/ m' = k+1` by decide_tac >> fs[]) >>
  qexists_tac `{fr.hfr_runner}` >>
  simp[DRESTRICT_DRESTRICT, GSYM COMPL_UNION, UNION_COMM]
QED

Theorem fmp_dyn_block_map_retpc:
  wf_function fr.hfr_fn /\ wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_dyn_block_map_input fr D bb d fuel vs rest k pt rmap /\
  ~decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn pt.fdp_source /\
  ~in_revert_forward fr.hfr_fn pt.fdp_source /\
  pt.fdp_inst.inst_opcode = RETPC_PARAM /\
  (!m next mapp.
    next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
    next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
    (!w. exec_block fuel fr.hfr_target bb pt.fdp_target = OK w /\ ~w.vs_halted ==>
      exec_block fuel fr.hfr_target bb next.fdp_target = OK w) /\
    fmp_dyn_block_map_input fr D bb d fuel vs rest m next mapp ==>
    fmp_dyn_mapped_suffix fr D vs m next mapp) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_dyn_block_map_input _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_map_input_def]) >>
  qpat_assum `fmp_dyn_block_point _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def]) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  `MEM pt.fdp_inst.inst_opcode [DALLOCA; RETPC_PARAM; SETFMP]` by simp[] >>
  `terminates (step_inst 0 fr.hfr_source pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target))` by
    (drule_all fmp_dyn_fmp_op_source_ok >> strip_tac >> simp[terminates_def]) >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  drule_all fmp_dyn_block_retpc_layout >>
  disch_then (qspecl_then [`fuel`, `d`]
    (qx_choosel_then [`pre`, `v`, `u`, `i1`, `n`] (map_every assume_tac o CONJUNCTS))) >>
  `pt = <| fdp_prefix := pt.fdp_prefix; fdp_sites := pt.fdp_sites; fdp_lo := pt.fdp_lo;
      fdp_floor := pt.fdp_floor; fdp_prov := pt.fdp_prov; fdp_taint := pt.fdp_taint;
      fdp_inst := pt.fdp_inst; fdp_source := pt.fdp_source; fdp_target := pt.fdp_target;
      fdp_restored := F |>` by simp[fmp_dyn_point_component_equality] >>
  `EVERY (fmp_dyn_visit fr D pt) pre` by metis_tac[] >>
  qpat_x_assum `pt = <| fdp_prefix := _; fdp_sites := _; fdp_lo := _; fdp_floor := _;
    fdp_prov := _; fdp_taint := _; fdp_inst := _; fdp_source := _; fdp_target := _; fdp_restored := F |>`
    (K ALL_TAC) >>
  `step_prov fr.hfr_params pt.fdp_prov pt.fdp_inst u =
    DRESTRICT pt.fdp_prov (COMPL (set pt.fdp_inst.inst_outputs))` by
    (Cases_on `pt.fdp_inst.inst_outputs` >> simp[step_prov_def, out_prov_def, set_prov_def]) >>
  pop_assum (fn th =>
    qpat_x_assum `fmp_handoff_point fr D _ _ _ _ (step_prov _ _ _ _) _ i1 _ _ _ v`
      (assume_tac o REWRITE_RULE [th])) >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  `step_inst 0 fr.hfr_source pt.fdp_inst pt.fdp_source =
      OK (u with vs_gas_readings := pt.fdp_source.vs_gas_readings)` by
    (mp_tac (Q.INST [`del` |-> `\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e`,
       `C` |-> `fr.hfr_source`, `fn` |-> `fr.hfr_fn`, `gs` |-> `fr.hfr_filling`,
       `p` |-> `pt.fdp_prefix`, `s` |-> `pt.fdp_source`, `t` |-> `pt.fdp_target`,
       `b` |-> `b`, `i` |-> `pt.fdp_inst`] frame_local_replay) >>
     simp[GSYM fmp_handoff_align_def] >>
     Cases_on `step_inst 0 fr.hfr_source pt.fdp_inst pt.fdp_source` >>
     fs[stateEquivTheory.lift_result_def,fmp_handoff_align_def]) >>
  `v.vs_gas_readings = pt.fdp_target.vs_gas_readings` by
    (qpat_assum `fmp_handoff_prefix _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_handoff_prefix_def]) >>
     mp_tac (Q.INST [`k` |-> `0`, `C` |-> `fr.hfr_target`, `fn` |-> `fr.hfr_fn'`,
       `b` |-> `bb`, `s` |-> `pt.fdp_target`, `t` |-> `v`] frame_prefix_readings) >>
     impl_tac >- fs[EVERY_MEM] >> simp[]) >>
  `frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
      fr.hfr_source fr.hfr_fn fr.hfr_filling pt.fdp_prefix
      (u with <|vs_inst_idx := SUC pt.fdp_source.vs_inst_idx;
                vs_gas_readings := pt.fdp_source.vs_gas_readings|>) v` by
    (mp_tac (Q.SPECL [`\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e`,
       `fr.hfr_source`, `fr.hfr_fn`, `fr.hfr_filling`, `pt.fdp_prefix`,
       `pt.fdp_source`, `pt.fdp_target`, `b`, `pt.fdp_inst`,
       `u with vs_gas_readings := pt.fdp_source.vs_gas_readings`, `v`]
       (cj 1 frame_gas_link_step)) >> simp[is_terminator_def]) >>
  qabbrev_tac `next = pt with <|
    fdp_source := u with <|vs_inst_idx := SUC pt.fdp_source.vs_inst_idx;
      vs_gas_readings := pt.fdp_source.vs_gas_readings|>;
    fdp_target := v; fdp_inst := i1;
    fdp_taint := step_taint pt.fdp_inst (fmp_handoff_align pt.fdp_source pt.fdp_target) u pt.fdp_taint;
    fdp_prov := DRESTRICT pt.fdp_prov (COMPL (set pt.fdp_inst.inst_outputs)) |>` >>
  `fmp_dyn_block_point fr D bb next` by
    (simp[fmp_dyn_block_point_def, Abbr `next`] >> qexists_tac `b` >>
     qpat_assum `fmp_handoff_point fr D _ _ _ _ _ _ i1 b bb _ v`
       (mp_tac o MATCH_MP fmp_handoff_point_readings) >> simp[]) >>
  `~is_terminator pt.fdp_inst.inst_opcode` by simp[is_terminator_def] >>
  `next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
    next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx` by
    (drule_all step_preserves_control_flow >> simp[Abbr `next`, fmp_handoff_align_def]) >>
  `n <> 0` by (qpat_assum `pre = [_] \/ _` strip_assume_tac >> fs[]) >>
  drule_all fmp_dyn_exec_prefix_next >>
  disch_then (qspec_then `fuel` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  `v.vs_current_bb = pt.fdp_target.vs_current_bb` by
    (qpat_assum `fmp_handoff_point fr D _ _ _ _ _ _ i1 _ _ _ v`
       (assume_tac o CONJUNCT1 o MATCH_MP fmp_handoff_frame_sync o CONJUNCT1 o CONJUNCT2 o
         REWRITE_RULE [fmp_handoff_frame_pre_def] o CONJUNCT1 o REWRITE_RULE [fmp_handoff_point_def]) >>
     qpat_assum `fmp_handoff_frame_pre fr F D _ _ _ _ _ _ pt.fdp_inst _ _`
       (assume_tac o CONJUNCT1 o MATCH_MP fmp_handoff_frame_sync o CONJUNCT1 o CONJUNCT2 o
         REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
     fs[fmp_handoff_align_def, Abbr `next`]) >>
  `?j tail. o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb v) =
       (([],d,j.inst_id),fr.hfr_fn',j,v)::tail` by
    (`?i. get_instruction bb v.vs_inst_idx = SOME i` by fs[] >>
     qpat_assum `get_instruction bb v.vs_inst_idx = SOME _`
       (assume_tac o Q.INST [`p` |-> `[]`, `fuel` |-> `fuel`, `fn` |-> `fr.hfr_fn'`,
         `d` |-> `d`, `ctx` |-> `fr.hfr_target`] o MATCH_MP fmp_dyn_trace_block) >>
     metis_tac[]) >>
  `DROP k vs = pre ++ (([],d,j.inst_id),fr.hfr_fn',j,v)::(tail ++ rest)` by simp[] >>
  mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `bb` |-> `bb`, `vs` |-> `vs`,
     `pt` |-> `pt`, `k` |-> `k`, `pre` |-> `pre`, `v` |-> `v`, `i'` |-> `j`,
     `d` |-> `d`, `ev'` |-> `([],d,j.inst_id)`, `tail` |-> `tail ++ rest`]
     fmp_dyn_retpc_roots) >>
  impl_tac >- (simp[] >> decide_tac) >> simp[] >> strip_tac >>
  `fmp_dyn_generation_map fr next (o2DynRootsDefs$roots_at vs (k + n)) rmap /\
    !g. fmp_dyn_live_generation fr next (o2DynRootsDefs$roots_at vs (k + n)) g ==>
      fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) g` by
    (qpat_assum `fmp_dyn_block_point fr D bb next`
       (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def]) >>
     qpat_assum `fmp_handoff_point fr D _ _ _ _ _ _ _ _ _ next.fdp_source next.fdp_target`
       (assume_tac o CONJUNCT1 o REWRITE_RULE [fmp_handoff_point_def]) >>
     `~next.fdp_restored` by simp[Abbr `next`] >>
     mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `pt` |-> `pt`, `next` |-> `next`,
       `R` |-> `o2DynRootsDefs$roots_at vs k`, `R'` |-> `o2DynRootsDefs$roots_at vs (k+n)`,
       `rmap` |-> `rmap`, `more` |-> `more`] fmp_dyn_call_restrict) >>
     impl_tac >- (simp[] >> simp[Abbr `next`]) >> simp[]) >>
  `fmp_dyn_block_map_input fr D bb d fuel vs rest (k+n) next rmap` by
    (drule_all fmp_dyn_trace_prefix_indices >>
     simp[fmp_dyn_block_map_input_def, Abbr `next`] >> metis_tac[]) >>
  qpat_x_assum `!m next mapp. _` (qspecl_then [`k+n`, `next`, `rmap`] mp_tac) >>
  impl_tac >- simp[Abbr `next`] >> strip_tac >>
  qpat_assum `fmp_dyn_mapped_suffix fr D vs (k+n) next rmap`
    (strip_assume_tac o REWRITE_RULE [fmp_dyn_mapped_suffix_def]) >>
  `!a. a < LENGTH pre ==> k+a < LENGTH vs /\ EL (k+a) vs = EL a pre` by
    (drule_all fmp_dyn_trace_prefix_indices >> simp[]) >>
  `0 < LENGTH pre` by decide_tac >>
  `k < LENGTH vs /\ EL k vs = EL 0 pre` by
    (qpat_x_assum `!a. a < LENGTH pre ==> _` (qspec_then `0` mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `vs` |-> `vs`, `pt` |-> `pt`,
    `k` |-> `k`, `j` |-> `k+n`, `rmap` |-> `rmap`, `rmap1` |-> `rmap`, `next` |-> `next`]
    fmp_dyn_call_certify_prefix) >>
  impl_tac >- (simp[] >> conj_tac
    >- (qpat_assum `pre = [_] \/ _` strip_assume_tac >> gvs[]) >>
    rpt gen_tac >> strip_tac >>
    `m = k \/ m = k+1` by
      (qpat_assum `pre = [_] \/ _` strip_assume_tac >> fs[] >> decide_tac) >>
    qpat_assum `!a. a < LENGTH pre ==> _` (qspec_then `1` assume_tac) >>
    qpat_assum `pre = [_] \/ _` strip_assume_tac >>
    fs[mk_inst_def, set_param_index_def, ADD1] >> gvs[] >> strip_tac >> gvs[] >> decide_tac) >> simp[]
QED

Triviality fmp_dyn_single_call_prefix:
  k < LENGTH vs /\ EL k vs = (ev,fr.hfr_fn',i,pt.fdp_target) /\
  MEM i.inst_opcode [ASSIGN; INVOKE; RETPC_PARAM; FMP_PARAM] /\
  fmp_dyn_visit fr D pt (EL k vs) /\
  fmp_dyn_generation_map fr pt (o2DynRootsDefs$roots_at vs k) rmap /\
  fmp_dyn_mapped_suffix fr D vs (SUC k) next rmap /\
  (SUC k < LENGTH vs ==>
    (o2DynRootsDefs$roots_at vs (SUC k)).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites /\
    !g. fmp_dyn_live_generation fr next (o2DynRootsDefs$roots_at vs (SUC k)) g ==>
      fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) g) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_dyn_mapped_suffix _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_dyn_mapped_suffix_def]) >>
  mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `vs` |-> `vs`, `pt` |-> `pt`,
    `k` |-> `k`, `j` |-> `SUC k`, `rmap` |-> `rmap`, `rmap1` |-> `rmap`, `next` |-> `next`]
    fmp_dyn_call_certify_prefix) >>
  impl_tac >- (simp[] >> rpt gen_tac >> strip_tac >> `m = k` by decide_tac >> gvs[]) >> simp[]
QED

Triviality fmp_dyn_invoke_continue:
  wf_function fr.hfr_fn' /\
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  (fr.hfr_filling = pt.fdp_prefix ++ pt.fdp_source.vs_gas_readings \/
   pt.fdp_source.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling pt.fdp_prefix /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) pt.fdp_prefix)) /\
  pt.fdp_inst.inst_opcode = INVOKE /\ i'.inst_opcode = INVOKE /\
  lookup_block pt.fdp_target.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  get_instruction bb pt.fdp_target.vs_inst_idx = SOME i' /\
  (i'.inst_outputs = pt.fdp_inst.inst_outputs \/
   i'.inst_outputs = pt.fdp_inst.inst_outputs ++ [fr.hfr_runner]) /\
  k <= LENGTH vs /\
  fmp_dyn_generation_map fr pt (o2DynRootsDefs$roots_at vs k) rmap /\
  FDOM rmap = FDOM (o2DynRootsDefs$roots_at vs k).re_sites /\
  ((DROP k vs = [(([],d,i'.inst_id),fr.hfr_fn',i',pt.fdp_target)]) \/
   ?next.
     DROP k vs = (([],d,i'.inst_id),fr.hfr_fn',i',pt.fdp_target) ::
       (o2DynRootsDefs$frame_visits []
         (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb next.fdp_target) ++ rest) /\
     (rest <> [] ==> ?w. exec_block fuel fr.hfr_target bb next.fdp_target = OK w /\ ~w.vs_halted) /\
     exec_block fuel fr.hfr_target bb pt.fdp_target = exec_block fuel fr.hfr_target bb next.fdp_target /\
     fmp_dyn_block_point fr D bb next /\
     next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
     next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
     next.fdp_target.vs_current_bb = pt.fdp_target.vs_current_bb /\
     next.fdp_target.vs_inst_idx = SUC pt.fdp_target.vs_inst_idx /\
     next.fdp_sites SUBMAP pt.fdp_sites /\
     next.fdp_prov = DRESTRICT pt.fdp_prov (COMPL (set pt.fdp_inst.inst_outputs))) /\
  (!m next mapp.
    next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
    next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
    (!w. exec_block fuel fr.hfr_target bb pt.fdp_target = OK w /\ ~w.vs_halted ==>
      exec_block fuel fr.hfr_target bb next.fdp_target = OK w) /\
    fmp_dyn_block_map_input fr D bb d fuel vs rest m next mapp ==>
    fmp_dyn_mapped_suffix fr D vs m next mapp) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `fmp_dyn_visit fr D pt (([] : (num # num) list,d,i'.inst_id),fr.hfr_fn',i',pt.fdp_target)` by
    simp[fmp_dyn_visit_def] >>
  qpat_x_assum `DROP k vs = [_] \/ _` strip_assume_tac
  >- (`LENGTH vs = SUC k /\ EL k vs = (([],d,i'.inst_id),fr.hfr_fn',i',pt.fdp_target)` by
        (drule fmp_dyn_drop_cons >> strip_tac >> simp[] >>
         qpat_assum `DROP k vs = [_]` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[] >> decide_tac) >>
      mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `vs` |-> `vs`, `k` |-> `k`,
        `pt` |-> `pt`, `next` |-> `pt`, `i` |-> `i'`, `ev` |-> `([],d,i'.inst_id)`,
        `rmap` |-> `rmap`] fmp_dyn_single_call_prefix) >>
      impl_tac >- gvs[fmp_dyn_mapped_suffix_end] >> simp[]) >>
  mp_tac (Q.INST [`s` |-> `pt.fdp_target`, `i` |-> `i'`, `fn` |-> `fr.hfr_fn'`,
    `t` |-> `next.fdp_target`, `ctx` |-> `fr.hfr_target`, `bb` |-> `bb`,
    `fuel` |-> `fuel`, `d` |-> `d`] fmp_dyn_kept_next_visit) >>
  simp[is_terminator_def] >>
  disch_then (qx_choosel_then [`i1`, `tail`] assume_tac) >>
  drule fmp_dyn_drop_cons >> strip_tac >>
  `DROP (SUC k) vs = (([],d,i1.inst_id),fr.hfr_fn',i1,next.fdp_target)::(tail ++ rest)` by simp[] >>
  `SUC k < LENGTH vs /\ EL (SUC k) vs = (([],d,i1.inst_id),fr.hfr_fn',i1,next.fdp_target)` by
    (qpat_assum `DROP (SUC k) vs = _` (mp_tac o MATCH_MP fmp_dyn_drop_cons) >> simp[]) >>
  mp_tac (Q.INST [`i` |-> `i'`, `k` |-> `k`, `s` |-> `pt.fdp_target`, `t` |-> `next.fdp_target`,
    `bb` |-> `bb`, `vs` |-> `vs`, `fn` |-> `fr.hfr_fn'`,
    `ev` |-> `([],d,i'.inst_id)`, `ev'` |-> `([],d,i1.inst_id)`, `i'` |-> `i1`]
    fmp_dyn_param_roots) >> simp[] >> strip_tac >>
  `?more. (o2DynRootsDefs$roots_at vs (SUC k)).re_vars =
     DRESTRICT (o2DynRootsDefs$roots_at vs k).re_vars
       (COMPL (set pt.fdp_inst.inst_outputs UNION more))` by
    (qpat_x_assum `i'.inst_outputs = _ \/ _` strip_assume_tac
     >- (qexists_tac `{} : string set` >> fs[]) >>
     qexists_tac `{fr.hfr_runner}` >> fs[]) >>
  `fmp_dyn_generation_map fr next (o2DynRootsDefs$roots_at vs (SUC k)) rmap /\
    !g. fmp_dyn_live_generation fr next (o2DynRootsDefs$roots_at vs (SUC k)) g ==>
      fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) g` by
    (qpat_assum `fmp_dyn_block_point fr D bb next`
       (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def, fmp_handoff_point_def]) >>
     qpat_assum `next.fdp_prov = _` (fn th =>
       qpat_assum `fmp_handoff_frame_pre fr F D _ _ _ _ next.fdp_prov _ _ _ _`
         (assume_tac o REWRITE_RULE [th])) >>
     mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `pt` |-> `pt`, `next` |-> `next`,
       `R` |-> `o2DynRootsDefs$roots_at vs k`, `R'` |-> `o2DynRootsDefs$roots_at vs (SUC k)`,
       `rmap` |-> `rmap`, `more` |-> `more`] fmp_dyn_call_restrict) >>
     impl_tac >- simp[] >> simp[]) >>
  `fmp_dyn_block_map_input fr D bb d fuel vs rest (SUC k) next rmap` by
    simp[fmp_dyn_block_map_input_def] >>
  qpat_x_assum `!m next mapp. _` (qspecl_then [`SUC k`, `next`, `rmap`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `vs` |-> `vs`, `k` |-> `k`,
    `pt` |-> `pt`, `next` |-> `next`, `i` |-> `i'`, `ev` |-> `([],d,i'.inst_id)`,
    `rmap` |-> `rmap`] fmp_dyn_single_call_prefix) >>
  impl_tac >- gvs[] >> simp[]
QED

Triviality fmp_dyn_call_restore_roots:
  SUC k < LENGTH vs /\
  EL k vs = (ev,fn,mk_inst id ASSIGN [Var r] [runner],s) /\
  EL (SUC k) vs = (ev',fn,i',t) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id ASSIGN [Var r] [runner]) /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx < t.vs_inst_idx ==>
  (o2DynRootsDefs$roots_at vs (SUC k)).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites /\
  !v. v <> runner ==>
    FLOOKUP (o2DynRootsDefs$roots_at vs (SUC k)).re_vars v =
    FLOOKUP (o2DynRootsDefs$roots_at vs k).re_vars v
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `(mk_inst id ASSIGN [Var r] [runner]).inst_opcode <> PHI` by simp[mk_inst_def] >>
  drule_all fmp_dyn_roots_at_in_block >> strip_tac >>
  simp[o2DynRootsDefsTheory.gen_step_def, o2DynRootsDefsTheory.dyn_alloc_site_def,
       o2DynRootsDefsTheory.gen_derived_root_def, mk_inst_def, set_prov_def] >>
  Cases_on `o2DynRootsDefs$op_root (o2DynRootsDefs$roots_at vs k).re_vars (Var r)` >>
  simp[FLOOKUP_DRESTRICT, FLOOKUP_UPDATE]
QED

Theorem fmp_dyn_block_map_invoke:
  wf_function fr.hfr_fn' /\
  fr.hfr_context = observed.cu_context /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_source.ctx_functions = SOME fr.hfr_fn /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fr.hfr_fn out /\
  out.fpo_function = fr.hfr_fn' /\
  o2FmpLoweringHandoffDefs$fmp_lowering_view fr.hfr_target fr.hfr_fn observed /\
  o2FmpLoweringHandoffDefs$fmp_stretch_callees fr.hfr_del fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom fr.hfr_fn /\
  fmp_dyn_block_map_input fr D bb d fuel vs rest k pt rmap /\
  pt.fdp_inst.inst_opcode = INVOKE /\
  (!m next mapp.
    next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
    next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
    (!w. exec_block fuel fr.hfr_target bb pt.fdp_target = OK w /\ ~w.vs_halted ==>
      exec_block fuel fr.hfr_target bb next.fdp_target = OK w) /\
    fmp_dyn_block_map_input fr D bb d fuel vs rest m next mapp ==>
    fmp_dyn_mapped_suffix fr D vs m next mapp) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_dyn_block_map_input _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_map_input_def]) >>
  qpat_assum `fmp_dyn_block_point _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def]) >>
  drule_all fmp_dyn_block_invoke_layout >>
  disch_then (qspecl_then [`fuel`, `d`]
    (qx_choosel_then [`restores`, `tb`, `i'`, `sm0`, `cut`] (map_every assume_tac o CONJUNCTS))) >>
  `pt = <| fdp_prefix := pt.fdp_prefix; fdp_sites := pt.fdp_sites; fdp_lo := pt.fdp_lo;
      fdp_floor := pt.fdp_floor; fdp_prov := pt.fdp_prov; fdp_taint := pt.fdp_taint;
      fdp_inst := pt.fdp_inst; fdp_source := pt.fdp_source; fdp_target := pt.fdp_target;
      fdp_restored := F |>` by simp[fmp_dyn_point_component_equality] >>
  `EVERY (fmp_dyn_visit fr D pt) restores` by metis_tac[] >>
  qpat_x_assum `pt = <| fdp_prefix := _; fdp_sites := _; fdp_lo := _; fdp_floor := _;
    fdp_prov := _; fdp_taint := _; fdp_inst := _; fdp_source := _; fdp_target := _; fdp_restored := F |>`
    (K ALL_TAC) >>
  qabbrev_tac `call = pt with <| fdp_sites := sm0; fdp_lo := cut; fdp_target := tb;
    fdp_restored := T |>` >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  `lookup_block tb.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb` by
    metis_tac[] >>
  drule_all fmp_dyn_exec_prefix_next >> disch_then (qspec_then `fuel` strip_assume_tac) >>
  qabbrev_tac `j = k + LENGTH restores` >>
  `?suffix. DROP k vs = restores ++ suffix` by
    (qpat_assum `(_ /\ (!w. exec_block _ _ _ _ <> OK w)) \/ _` strip_assume_tac
     >- (qexists_tac `(([],d,i'.inst_id),fr.hfr_fn',i',tb)::rest` >> simp[APPEND_ASSOC]) >>
     qexists_tac `(([],d,i'.inst_id),fr.hfr_fn',i',tb)::
       (o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb v) ++ rest)` >>
     simp[APPEND_ASSOC]) >>
  drule_all fmp_dyn_trace_prefix_indices >> strip_tac >>
  `((DROP j vs = [(([],d,i'.inst_id),fr.hfr_fn',i',tb)] /\ rest = []) \/
   ?next. DROP j vs = (([],d,i'.inst_id),fr.hfr_fn',i',tb) ::
       (o2DynRootsDefs$frame_visits []
         (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb next.fdp_target) ++ rest) /\
     (rest <> [] ==> ?w. exec_block fuel fr.hfr_target bb next.fdp_target = OK w /\ ~w.vs_halted) /\
     exec_block fuel fr.hfr_target bb tb = exec_block fuel fr.hfr_target bb next.fdp_target /\
     fmp_dyn_block_point fr D bb next /\
     next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
     next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
     next.fdp_target.vs_current_bb = tb.vs_current_bb /\
     next.fdp_target.vs_inst_idx = SUC tb.vs_inst_idx /\
     next.fdp_sites = sm0 /\
     next.fdp_prov = DRESTRICT pt.fdp_prov (COMPL (set pt.fdp_inst.inst_outputs))) = T` by
    (REWRITE_TAC [EQ_CLAUSES] >>
     qpat_x_assum `(_ /\ (!w. exec_block _ _ _ _ <> OK w)) \/ _` strip_assume_tac
     >- (disj1_tac >> `rest = []` by metis_tac[] >>
         `suffix = [(([],d,i'.inst_id),fr.hfr_fn',i',tb)]` by fs[] >>
         fs[Abbr `j`]) >>
     disj2_tac >>
     rename1 `fmp_handoff_point fr D pr sm1 lo1 _ _ tn1 inst b bb _ v` >>
     qexists_tac `pt with <| fdp_prefix := pr; fdp_sites := sm1; fdp_lo := lo1;
       fdp_prov := DRESTRICT pt.fdp_prov (COMPL (set pt.fdp_inst.inst_outputs));
       fdp_taint := tn1; fdp_inst := inst; fdp_source := u with vs_inst_idx := SUC pt.fdp_source.vs_inst_idx;
       fdp_target := v |>` >>
     `suffix = (([],d,i'.inst_id),fr.hfr_fn',i',tb) ::
       (o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb v) ++ rest)` by
       fs[APPEND_ASSOC] >>
     simp[Abbr `j`, fmp_dyn_block_point_def] >> metis_tac[]) >>
  qpat_x_assum `(_ \/ _) = T` (assume_tac o EQT_ELIM) >>
  `j < LENGTH vs /\ EL j vs = (([],d,i'.inst_id),fr.hfr_fn',i',tb)` by
    (qpat_assum `(DROP j vs = [_] /\ _) \/ _` strip_assume_tac >>
     qpat_assum `DROP j vs = _` (mp_tac o MATCH_MP fmp_dyn_drop_cons) >> simp[]) >>
  `fmp_dyn_live fr call = fmp_dyn_live fr pt` by simp[fmp_dyn_live_def, Abbr `call`] >>
  `(o2DynRootsDefs$roots_at vs j).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites /\
    !v. MEM v (fmp_dyn_live fr call) ==>
        MEM v (fmp_dyn_live fr pt) /\
        FLOOKUP (o2DynRootsDefs$roots_at vs j).re_vars v =
        FLOOKUP (o2DynRootsDefs$roots_at vs k).re_vars v` by
    (qpat_x_assum `restores = [] /\ _ \/ _` strip_assume_tac >- simp[Abbr `j`] >>
     `EL k vs = (([],d,id),fr.hfr_fn',mk_inst id ASSIGN [Var v] [fr.hfr_runner],pt.fdp_target)` by
       (qpat_x_assum `!a. a < LENGTH restores ==> _` (qspec_then `0` mp_tac) >> simp[]) >>
     `j = SUC k` by simp[Abbr `j`, ADD1] >>
     `pt.fdp_target.vs_inst_idx < tb.vs_inst_idx` by fs[] >>
     `~MEM fr.hfr_runner (fn_ir_vars fr.hfr_fn)` by
       (qpat_assum `fmp_handoff_frame_pre fr F D _ _ _ _ _ _ _ _ _`
          (mp_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
        simp[fmp_handoff_frame_def, LET_THM, fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
        metis_tac[fmp_stage_runner_fresh]) >>
     `get_instruction bb pt.fdp_target.vs_inst_idx = SOME (mk_inst id ASSIGN [Var v] [fr.hfr_runner])` by
       (fs[] >> metis_tac[fmp_dyn_call_visit_position]) >>
     mp_tac (Q.INST [`vs` |-> `vs`, `k` |-> `k`, `fn` |-> `fr.hfr_fn'`, `bb` |-> `bb`,
       `ev` |-> `([],d,id)`, `ev'` |-> `([],d,i'.inst_id)`, `i'` |-> `i'`,
       `id` |-> `id`, `r` |-> `v`, `runner` |-> `fr.hfr_runner`,
       `s` |-> `pt.fdp_target`, `t` |-> `tb`] fmp_dyn_call_restore_roots) >>
     impl_tac >- fs[] >> strip_tac >> fs[] >> metis_tac[fmp_dyn_live_ir_vars]) >>
  `fmp_dyn_generation_map fr call (o2DynRootsDefs$roots_at vs j) rmap /\
    !g. fmp_dyn_live_generation fr call (o2DynRootsDefs$roots_at vs j) g ==>
      fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) g` by
    (mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `pt` |-> `pt`, `next` |-> `call`,
       `R` |-> `o2DynRootsDefs$roots_at vs k`, `R'` |-> `o2DynRootsDefs$roots_at vs j`,
       `rmap` |-> `rmap`] fmp_dyn_same_provenance_restrict) >>
     impl_tac >- simp[Abbr `call`] >> simp[]) >>
  qpat_x_assum `tb.vs_inst_idx = _` (K ALL_TAC) >>
  `j <= LENGTH vs` by decide_tac >>
  qpat_assum `frame_gas_link _ _ _ _ _ pt.fdp_source pt.fdp_target`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  `fmp_dyn_mapped_suffix fr D vs j call rmap` by
    (mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `pt` |-> `call`, `k` |-> `j`,
       `vs` |-> `vs`, `i'` |-> `i'`, `bb` |-> `bb`, `rest` |-> `rest`, `d` |-> `d`,
       `fuel` |-> `fuel`, `rmap` |-> `rmap`] fmp_dyn_invoke_continue) >>
     impl_tac >- (simp[Abbr `call`] >>
       qpat_assum `(DROP j vs = [_] /\ _) \/ _` strip_assume_tac >> simp[] >>
       disj2_tac >> qexists_tac `next` >> simp[]) >> simp[]) >>
  qpat_x_assum `restores = [] /\ _ \/ _` strip_assume_tac
  >- (qpat_x_assum `fmp_dyn_mapped_suffix fr D vs j call rmap` mp_tac >>
      fs[Abbr `j`, fmp_dyn_mapped_suffix_def, fmp_dyn_live_generation_def]) >>
  `EL k vs = (([],d,id),fr.hfr_fn',mk_inst id ASSIGN [Var v] [fr.hfr_runner],pt.fdp_target)` by
    (qpat_x_assum `!a. a < LENGTH restores ==> _` (qspec_then `0` mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`fr` |-> `fr`, `D` |-> `D`, `vs` |-> `vs`, `k` |-> `k`,
    `pt` |-> `pt`, `next` |-> `call`, `i` |-> `mk_inst id ASSIGN [Var v] [fr.hfr_runner]`,
    `ev` |-> `([],d,id)`, `rmap` |-> `rmap`] fmp_dyn_single_call_prefix) >>
  impl_tac >- (gvs[Abbr `j`, ADD1, mk_inst_def] >> decide_tac) >> simp[]
QED
