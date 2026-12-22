Theory o2FmpHandoffDynWalkAlloc
Ancestors
  o2FmpHandoffDynWalk o2FmpHandoffProof o2FrameRunner frameContinuationReplay
  o2FmpHandoffDynBlock o2FmpHandoffDynTransfer o2FmpHandoffDynRoots
  o2FmpHandoffDynTrace o2FmpHandoffDynMap o2FmpHandoffDynSep
  o2FmpHandoffFrame o2FmpHandoffOrdinary o2FmpSourceSites
  o2FmpLoweringHandoffDefs fmpRestoreCheck
  dftGasFromListTraceDefs contextActiveInstProps contextCodegenRel
  fmpStageFmpStepsLive fmpStageDallocaLiveCover fmpStageFocus fmpStageRel o2FmpHandoffDynAlloc
  venomInst venomState venomWf venomExecSemantics venomExecProps
  analysisSimDefs runInstsProps venomInstProps memLocDefs ptrDiscipline finite_map arithmetic rich_list list

Triviality visit_fetch:
  fmp_dyn_visit fr D pt visit ==>
  FST (SND visit) = fr.hfr_fn' /\
  (SND (SND (SND visit))).vs_current_bb = pt.fdp_target.vs_current_bb /\
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites pt.fdp_lo pt.fdp_floor
    pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  ?bb. lookup_block (SND (SND (SND visit))).vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
    get_instruction bb (SND (SND (SND visit))).vs_inst_idx = SOME (FST (SND (SND visit)))
Proof
  PairCases_on `visit` >> simp[fmp_dyn_visit_def] >> metis_tac[]
QED

Triviality pre_block_label:
  fmp_handoff_frame_pre fr restored D p sm lo fl G tn i (fmp_handoff_align s t) t ==>
  s.vs_current_bb = t.vs_current_bb
Proof
  simp[fmp_handoff_frame_pre_def, fmp_handoff_frame_def, fmp_focus_rel_at_def,
    fmp_frame_rel_at_def, fmp_handoff_align_def] >> metis_tac[]
QED

Theorem fmp_dyn_block_map_dalloca:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_dyn_block_map_input fr D bb d fuel vs rest k pt rmap /\
  ~decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn pt.fdp_source /\
  ~in_revert_forward fr.hfr_fn pt.fdp_source /\ pt.fdp_inst.inst_opcode = DALLOCA /\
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
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_dyn_block_map_input_def]) >>
  qpat_assum `fmp_dyn_block_point _ _ _ _` (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def]) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  `MEM pt.fdp_inst.inst_opcode [DALLOCA; RETPC_PARAM; SETFMP]` by simp[] >>
  drule_all fmp_dyn_fmp_op_source_ok >> disch_then (qx_choose_then `u` assume_tac) >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  drule_all fmp_dyn_block_dalloca_visits >>
  disch_then (qspecl_then [`fuel`,`d`]
    (qx_choosel_then [`pre`,`v`,`sm1`,`lo1`,`i1`,`n`] (map_every assume_tac o CONJUNCTS))) >>
  qpat_x_assum `?rs ex cpt c z ai ni mi bi sz plus31 mask aligned out. _`
    (qx_choosel_then [`rs`,`ex`,`cpt`,`c`,`z`,`ai`,`ni`,`mi`,`bi`,`size_op`,
      `plus31`,`mask`,`aligned`,`out`] (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `vtrace = o2DynRootsDefs$frame_visits []
    (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb v)` >>
  qabbrev_tac `a = k + LENGTH rs` >>
  `DROP k vs = rs ++ (ex ++ (vtrace ++ rest))` by
    (qpat_assum `DROP k vs = _ ++ rest` (SUBST1_TAC) >>
     qpat_assum `o2DynRootsDefs$frame_visits [] _ = pre ++ vtrace` SUBST1_TAC >>
     qpat_assum `pre = rs ++ ex` SUBST1_TAC >>
     PURE_REWRITE_TAC [GSYM APPEND_ASSOC] >> REFL_TAC) >>
  drule_all fmp_dyn_trace_prefix_indices >>
  strip_tac >>
  `a <= LENGTH vs /\ DROP a vs = ex ++ (vtrace ++ rest)` by simp[Abbr `a`] >>
  qpat_assum `a <= LENGTH vs` (fn bound =>
    qpat_assum `DROP a vs = _`
      (mp_tac o MATCH_MP fmp_dyn_trace_prefix_indices o CONJ bound)) >>
  simp[] >> strip_tac >>
  `!j. j < 4 ==> fmp_dyn_visit fr D cpt (EL (a + j) vs) /\
    (SND (SND (SND (EL (a + j) vs)))).vs_inst_idx = cpt.fdp_target.vs_inst_idx + j` by
    (rpt strip_tac >> simp[] >> metis_tac[EVERY_EL]) >>
  `!j. j < 4 ==> FST (SND (SND (EL (a + j) vs))) =
     EL j [mk_inst ai ADD [size_op; Lit 31w] [plus31];
           mk_inst ni NOT [Lit 31w] [mask];
           mk_inst mi AND [Var plus31; Var mask] [aligned];
           mk_inst bi BUMP [Var fr.hfr_runner; Var aligned] [out; fr.hfr_runner]]` by
    (rpt strip_tac >>
     qpat_assum `MAP (FST o SND o SND) ex = _` (mp_tac o Q.AP_TERM `EL j`) >>
     simp[EL_MAP]) >>
  `!j. j < 3 ==> ?dst.
    MEM (FST (SND (SND (EL (a + j) vs)))).inst_opcode [ADD;NOT;AND] /\
    (FST (SND (SND (EL (a + j) vs)))).inst_outputs = [dst] /\
    ~MEM dst (fn_ir_vars fr.hfr_fn)` by
    (rpt strip_tac >> `j = 0 \/ j = 1 \/ j = 2` by decide_tac >>
     fs[mk_inst_def]) >>
  `SND (SND (SND (EL a vs))) = cpt.fdp_target /\ FST (SND (EL a vs)) = fr.hfr_fn'` by
    (conj_tac
     >- (qpat_assum `!j. j < 4 ==> _ /\ EL (a + j) vs = EL j ex`
           (qspec_then `0` (SUBST1_TAC o PURE_REWRITE_RULE [ADD_CLAUSES] o CONJUNCT2 o
             C MATCH_MP (DECIDE ``0 < 4:num``))) >>
         qpat_assum `SND (SND (SND (EL 0 ex))) = cpt.fdp_target` ACCEPT_TAC) >>
     qpat_assum `!j. j < 4 ==> fmp_dyn_visit _ _ _ _ /\ _`
       (qspec_then `0` (mp_tac o CONJUNCT1 o C MATCH_MP (DECIDE ``0 < 4:num``))) >>
     PURE_REWRITE_TAC [ADD_CLAUSES] >> metis_tac[visit_fetch]) >>
  qabbrev_tac `bump = mk_inst bi BUMP [Var fr.hfr_runner; Var aligned] [out;fr.hfr_runner]` >>
  qabbrev_tac `t3 = SND (SND (SND (EL (a + 3) vs)))` >>
  `FST (SND (SND (EL (a + 3) vs))) = bump /\ fmp_dyn_visit fr D cpt (EL (a + 3) vs) /\
    t3.vs_inst_idx = cpt.fdp_target.vs_inst_idx + 3` by simp[Abbr `bump`, Abbr `t3`] >>
  `lookup_block t3.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
    get_instruction bb t3.vs_inst_idx = SOME bump /\
    t3.vs_current_bb = cpt.fdp_target.vs_current_bb /\
    fmp_handoff_frame_pre fr cpt.fdp_restored D cpt.fdp_prefix cpt.fdp_sites cpt.fdp_lo cpt.fdp_floor
      cpt.fdp_prov cpt.fdp_taint cpt.fdp_inst
      (fmp_handoff_align cpt.fdp_source cpt.fdp_target) cpt.fdp_target` by
    (qpat_assum `fmp_dyn_visit fr D cpt (EL (a + 3) vs)`
       (strip_assume_tac o MATCH_MP visit_fetch) >>
     `cpt.fdp_target.vs_current_bb = pt.fdp_target.vs_current_bb` by
       metis_tac[pre_block_label] >>
     `bb' = bb` by metis_tac[optionTheory.SOME_11] >>
     qpat_assum `Abbrev (t3 = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `bb' = bb` (SUBST1_TAC o SYM) >>
     qpat_assum `FST (SND (SND (EL (a + 3) vs))) = bump` (SUBST1_TAC o SYM) >>
     metis_tac[]) >>
  `v.vs_inst_idx = SUC t3.vs_inst_idx` by fs[ADD1] >>
  `o2DynRootsDefs$dyn_alloc_site bump t3 = SOME (c,z)` by
    (qpat_assum `!j. j < 4 ==> _ /\ EL (a + j) vs = EL j ex`
       (qspec_then `3` (assume_tac o CONJUNCT2 o C MATCH_MP (DECIDE ``3 < 4:num``))) >>
     qpat_assum `FST (SND (SND (EL (a + 3) vs))) = bump` (SUBST1_TAC o SYM) >>
     qpat_assum `Abbrev (t3 = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `EL (a + 3) vs = EL 3 ex` SUBST1_TAC >>
     qpat_assum `o2DynRootsDefs$dyn_alloc_site _ _ = SOME (c,z)` ACCEPT_TAC) >>
  `bump.inst_opcode = BUMP /\ bump.inst_outputs = [out;fr.hfr_runner]` by
    simp[Abbr `bump`, mk_inst_def] >>
  mp_tac (Q.INST [`t` |-> `v`, `ctx` |-> `fr.hfr_target`, `fn` |-> `fr.hfr_fn'`,
    `s` |-> `t3`, `i` |-> `bump`] fmp_dyn_kept_next_visit) >>
  simp[is_terminator_def] >>
  disch_then (qx_choosel_then [`i'`,`tail`] assume_tac) >>
  `a + 4 < LENGTH vs /\ EL (a + 4) vs = (([],d,i'.inst_id),fr.hfr_fn',i',v)` by
    (`DROP (a + 4) vs = (([],d,i'.inst_id),fr.hfr_fn',i',v) :: (tail ++ rest)` by simp[Abbr `vtrace`] >>
     drule fmp_dyn_drop_cons >> simp[]) >>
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
  qabbrev_tac `next = pt with <|fdp_sites := sm1; fdp_lo := lo1; fdp_inst := i1;
    fdp_source := u with <|vs_inst_idx := SUC pt.fdp_source.vs_inst_idx;
      vs_gas_readings := pt.fdp_source.vs_gas_readings|>; fdp_target := v;
    fdp_prov := step_prov fr.hfr_params pt.fdp_prov pt.fdp_inst u;
    fdp_taint := step_taint pt.fdp_inst (fmp_handoff_align pt.fdp_source pt.fdp_target) u pt.fdp_taint|>` >>
  `fmp_dyn_block_point fr D bb next` by
    (simp[fmp_dyn_block_point_def, Abbr `next`] >>
     qpat_assum `fmp_handoff_point fr D _ sm1 lo1 _ _ _ i1 b bb _ v`
       (mp_tac o MATCH_MP fmp_handoff_point_readings) >>
     simp[] >> metis_tac[]) >>
  `next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
    next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
    next.fdp_target.vs_current_bb = cpt.fdp_target.vs_current_bb` by
    (qpat_assum `fmp_dyn_block_point fr D bb next`
      (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def]) >>
     fs[fmp_handoff_point_def, Abbr `next`] >>
     metis_tac[step_preserves_control_flow, fmp_handoff_align_def, lookup_block_label]) >>
  `next.fdp_prov = cpt.fdp_prov |+ (out,(w2n cpt.fdp_source.vs_fmp,z))` by
    (simp[Abbr `next`] >>
     mp_tac (Q.INST [`s` |-> `fmp_handoff_align pt.fdp_source pt.fdp_target`,
       `inst` |-> `pt.fdp_inst`, `s1` |-> `u`, `k` |-> `0`, `C` |-> `fr.hfr_source`,
       `PG` |-> `fr.hfr_params`, `G` |-> `pt.fdp_prov`] fmp_dalloca_step_prov_eq) >>
     impl_tac >- simp[fmp_handoff_align_def] >>
     simp[fmp_handoff_align_def]) >>
  `!mapp. fmp_dyn_generation_map fr next (o2DynRootsDefs$roots_at vs (a + 4)) mapp /\
    FDOM mapp = FDOM (o2DynRootsDefs$roots_at vs (a + 4)).re_sites ==>
    fmp_dyn_mapped_suffix fr D vs (a + 4) next mapp` by
    (rpt strip_tac >>
     qpat_assum `!m next mapp. _` (qspecl_then [`a + 4`,`next`,`mapp`] mp_tac) >>
     impl_tac >-
       (simp[] >> simp[fmp_dyn_block_map_input_def] >>
        `next.fdp_target = v` by simp[Abbr `next`] >>
        `exec_block fuel fr.hfr_target bb pt.fdp_target = exec_block fuel fr.hfr_target bb v` by
          metis_tac[fmp_dyn_exec_prefix] >>
        simp[Abbr `vtrace`] >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
     disch_then ACCEPT_TAC) >>
  Q.SUBGOAL_THEN `a = k \/
    a = SUC k /\ (?d id v. EL k vs = (([],d,id),fr.hfr_fn',
      mk_inst id ASSIGN [Var v] [fr.hfr_runner],pt.fdp_target)) /\
    fmp_dyn_visit fr D pt (EL k vs) /\
    cpt.fdp_target.vs_current_bb = pt.fdp_target.vs_current_bb /\
    pt.fdp_target.vs_inst_idx < cpt.fdp_target.vs_inst_idx /\
    ~MEM fr.hfr_runner (fn_ir_vars fr.hfr_fn)` assume_tac
  >- (qpat_x_assum `rs = [] \/ _` (DISJ_CASES_THEN2 assume_tac
       (qx_choosel_then [`rid`,`saved`] assume_tac))
     >- simp[Abbr `a`] >>
     `EL k vs = (([],d,rid),fr.hfr_fn',mk_inst rid ASSIGN [Var saved] [fr.hfr_runner],pt.fdp_target)` by
       (qpat_assum `rs = [_]` (fn eq =>
          qpat_assum `!j. j < LENGTH rs ==> _`
            (qspec_then `0` (ACCEPT_TAC o CONJUNCT2 o SIMP_RULE (srw_ss()) [eq])))) >>
     `MEM (EL k vs) pre` by simp[MEM_APPEND] >>
     `?p1. fmp_dyn_visit fr D p1 (EL k vs)` by
       (qpat_assum `EVERY _ pre` (qspec_then `EL k vs` mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
        impl_tac >- (qpat_assum `MEM (EL k vs) pre` ACCEPT_TAC) >>
        disch_then ACCEPT_TAC) >>
     `get_instruction bb pt.fdp_target.vs_inst_idx = SOME (mk_inst rid ASSIGN [Var saved] [fr.hfr_runner])` by
       (qpat_x_assum `fmp_dyn_visit fr D p1 (EL k vs)` (mp_tac o MATCH_MP visit_fetch) >>
        simp[] >> metis_tac[optionTheory.SOME_11]) >>
     `fmp_dyn_visit fr D pt (EL k vs)` by
       (simp[fmp_dyn_visit_def] >>
        disj2_tac >> disj1_tac >>
        qexists_tac `[mk_inst rid ASSIGN [Var saved] [fr.hfr_runner]]` >>
        simp[fmp_dyn_expansion_def] >>
        `pt.fdp_target.vs_inst_idx < LENGTH bb.bb_instructions /\
          EL pt.fdp_target.vs_inst_idx bb.bb_instructions =
            mk_inst rid ASSIGN [Var saved] [fr.hfr_runner]` by
          qpat_assum `get_instruction bb pt.fdp_target.vs_inst_idx = SOME _`
            (ACCEPT_TAC o SIMP_RULE (srw_ss()) [get_instruction_def, AllCaseEqs()]) >>
        simp[TAKE1_DROP, fmp_target_run_def, run_insts_def, venom_state_component_equality] >>
        conj_tac >- (qexistsl_tac [`rid`,`saved`] >> simp[]) >>
        qexists_tac `pt.fdp_target` >> simp[]) >>
     `cpt.fdp_target.vs_current_bb = pt.fdp_target.vs_current_bb` by
       metis_tac[pre_block_label] >>
     `~MEM fr.hfr_runner (fn_ir_vars fr.hfr_fn)` by
       (qpat_assum `EVERY _ [plus31;mask;aligned;fr.hfr_runner]`
         (ACCEPT_TAC o el 4 o CONJUNCTS o SIMP_RULE (srw_ss()) [])) >>
     simp[Abbr `a`, ADD1, mk_inst_def]) >>
  `a < LENGTH vs` by decide_tac >>
  `!R. R = o2DynRootsDefs$roots_at vs a /\
    R.re_sites = (o2DynRootsDefs$roots_at vs k).re_sites /\
    fmp_dyn_generation_map fr cpt R rmap ==>
    fmp_dyn_mapped_suffix fr D vs a cpt rmap` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`pt` |-> `cpt`, `next` |-> `next`,
       `bump` |-> `bump`, `out` |-> `out`, `c` |-> `c`,
       `t` |-> `t3`, `z` |-> `z`] fmp_dyn_mapped_suffix_dalloca_expansion) >>
     impl_tac >- (simp[Abbr `bump`, Abbr `t3`, Abbr `next`, mk_inst_def] >> metis_tac[]) >>
     disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`a` |-> `a`, `cut` |-> `cpt`] fmp_dyn_mapped_suffix_restore) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED
