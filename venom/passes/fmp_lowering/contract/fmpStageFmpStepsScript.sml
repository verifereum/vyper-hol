(*
 * FmpLowering's stage simulation, the FMP-specific steps: a point's
 * reclaim restore, DALLOCA's 4-instruction expansion, RETPC_PARAM with the
 * root, the context entry's frame, and INVOKE's call and return.  Each
 * keeps fmpStageRel's joint relation, with the site map sm and the runner
 * lo moved as the step frees or makes sites.
 *
 * TOP-LEVEL:
 *   fmp_stage_restore        - the restores at a source point (F -> T)
 *   fmp_stage_dalloca_step   - DALLOCA against its expansion
 *   fmp_stage_retpc_step     - RETPC_PARAM, with the root before it
 *   fmp_stage_entry          - the context entry's first related point
 *   fmp_stage_invoke_call    - INVOKE, into the callee's first point
 *   fmp_stage_invoke_return  - RET, back to the caller past its INVOKE
 *)
Theory fmpStageFmpSteps
Ancestors
  fmpStageOpBase fmpStageControl fmpStageReclaimSound fmpStageRel
  fmpStageCallArity fmpStageRetStep fmpStageRetpcMarks
  fmpStageFmpStepsRetpcControl fmpStageFmpStepsRetpcFrame
  fmpStageFmpStepsRetpcPreservation fmpLowerDefs unitShapeDefs
  fmpStageFmpStepsCallMatch fmpStageFmpStepsCallAssemble
  fmpStageDallocaMarks
  fmpStageFmpStepsDallocaSaved fmpStageFmpStepsDallocaShared fmpStageFmpStepsDallocaFloor
  fmpStepAnalysis fmpStepStack fmpStepSupply
  fmpStageFmpStepsRestoreControl fmpStageFmpStepsRestoreCut
  fmpStageFmpStepsRestoreIdle fmpStageFmpStepsRestoreFrame
  fmpStageFmpStepsLedgerSaved fmpRestoreProps
  fmpStageFmpStepsRestoreBounds fmpStageFmpStepsRestorePosition
  fmpStageFmpStepsEntryLayout fmpStageFmpStepsEntryInitialization fmpStageFmpStepsEntryMarks
  fmpStageFmpStepsRetCaller fmpStageFmpStepsRetExec
  fmpStageFmpStepsLedgerRestrict fmpStageFmpStepsRetSource
  fmpStageFmpStepsLive fmpStageOpFrame fmpStageFmpStepsRetpcErasedLive
  fmpStageFmpStepsInvokePosition
  venomInstProofs1
  ptrStaticDiscipline o1PassContract o1ComposeSupport
  venomPassDispatcher venomPassSchedule venomLayout
  fmpStageFmpStepsCallAbi fmpStepRestrictions
  ptrDiscipline venomExecSemantics venomState venomInst finite_map words
  list rich_list fmpStageFmpStepsLedgerPartition ptrDisciplineCallCtx

Theorem fmp_restore_env_update_dead[local]:
  fmp_env_rel sm fn live G tv s t /\ ~MEM runner live ==>
  fmp_env_rel sm fn live G tv s
    ((update_var runner value t) with vs_inst_idx := idx)
Proof
  rw[fmp_env_rel_def, update_var_def] >>
  Cases_on `v = runner` >- (gvs[] >> qexists `value` >> simp[FLOOKUP_UPDATE]) >>
  first_x_assum drule >> strip_tac >> qexists `y` >> simp[FLOOKUP_UPDATE]
QED

Theorem fmp_stage_restore:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts ==>
  ?n t1 lo'.
    (!k. fmp_target_run k C' fn.fn_name t n t1) /\ lo' <= lo /\
    n <= 1 /\
    (n = 1 ==>
     ?fn' bb'. lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
       lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
       (EL t.vs_inst_idx bb'.bb_instructions).inst_opcode = ASSIGN) /\
    fmp_stage_rel D C'
      (DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo'})
      fmp0 raw0 eom T stk PG G tn fn s lo' t1 ts
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    gvs[o1_fn_shape_def, venomWfTheory.wf_function_def,
        venomInstTheory.fn_labels_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        inst = EL s.vs_inst_idx bb.bb_instructions` by
    (gvs[contextCodegenRelTheory.active_inst_def] >>
     metis_tac[venomExecPropsTheory.MEM_lookup_block]) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    mp_tac >> simp[fmp_frame_rel_def] >> strip_tac >>
  Cases_on `(s.vs_current_bb,s.vs_inst_idx) IN
    FDOM (fmp_stage_plan infos ctx fn)`
  >- suspend "planned" >>
  suspend "idle"
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Resume fmp_stage_restore[planned]:
  drule_all fmp_restore_planned_position >> strip_tac >>
  gvs[] >>
  `~(t.vs_current_bb = rl /\ s.vs_inst_idx < rp)` by metis_tac[] >>
  gvs[] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = t.vs_current_bb` by
    (fs[lookup_block_def] >>
     drule venomInstTheory.FIND_MEM >> drule venomInstTheory.FIND_P >> simp[]) >>
  `?target. FLOOKUP (fmp_stage_plan infos ctx fn)
    (bb.bb_label,s.vs_inst_idx) = SOME target` by
    gvs[FLOOKUP_DEF] >>
  `df_at NONE states bb.bb_label s.vs_inst_idx = SOME st` by metis_tac[] >>
  drule_all fmp_restore_planned_target >> strip_tac >>
  Cases_on `fmp_pop_at infos fn (liveness_analyze fn) env
    (bb.bb_label,s.vs_inst_idx) (EL s.vs_inst_idx bb.bb_instructions) st` >>
  fs[] >> drule_all fmp_restore_partition >> simp[] >> strip_tac >>
  qabbrev_tac `ps = TAKE (LENGTH q) regions` >>
  qabbrev_tac `ks = DROP (LENGTH q) regions` >>
  `regions = ps ++ ks` by simp[Abbr `ps`, Abbr `ks`] >>
  `ps <> []` by (strip_tac >> gvs[]) >>
  gvs[] >> drule fmp_stage_cut_bounds >>
  disch_then (qspec_then `fmp_frame_lo (w2n vs'.vs_initial_fmp) ts` mp_tac) >>
  simp[] >> strip_tac >>
  `lookup_var (LAST ps).fr_mark t = SOME (n2w (LAST ps).fr_lo)` by
    (drule fmpLedgerPropsTheory.fmp_ledger_mark >>
     disch_then (qspec_then `LAST ps` mp_tac) >> simp[LAST_MEM]) >>
  suspend "execute"
QED
*)
Resume fmp_stage_restore[planned]:
  drule_all fmp_restore_planned_position >> strip_tac >>
  drule_all fmp_restore_planned_needs >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  `?target. FLOOKUP (fmp_stage_plan infos ctx fn)
       (bb.bb_label,s.vs_inst_idx) = SOME target` by gvs[FLOOKUP_DEF] >>
  `!rl' rp'. fmp_stage_root infos ctx fn = SOME (rl',rp') /\
      bb.bb_label = rl' ==> rp' <= s.vs_inst_idx` by (rpt strip_tac >> gvs[] >> decide_tac) >>
  `IS_SOME (fmp_stage_root infos ctx fn)` by simp[] >>
  `fn_is_context_entry ctx fn ==>
     ?labels. fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
              labels <> []` by
    (strip_tac >> drule_all fmp_stage_entry_roots_defined >> strip_tac >>
     qexists_tac `roots` >> simp[] >>
     drule fmpEntryRootPhaseTheory.fmp_entry_roots_nonempty >> simp[]) >>
  `fmp_stage_roots infos ctx fn <> []` by
    (Cases_on `fn_is_context_entry ctx fn` >> gvs[fmp_stage_roots_def]) >>
  qpat_x_assum `case fmp_stage_roots _ _ _ of [] => _ | _ => _` mp_tac >>
  Cases_on `fmp_stage_roots infos ctx fn` >- fs[] >> simp[] >> strip_tac >>
  qabbrev_tac `erased = strip_dalloca_restores fn` >>
  qabbrev_tac `eidx = fmp_erased_index bb.bb_instructions s.vs_inst_idx` >>
  qabbrev_tac `live = liveness_analyze erased` >>
  qabbrev_tac `point = (bb.bb_label,eidx)` >>
  `df_at NONE states bb.bb_label eidx = SOME st` by fs[] >>
  `fmp_pop_target (FST (fmp_pop_at infos erased live env point
    (EL s.vs_inst_idx bb.bb_instructions) st)) = SOME target` by
    (mp_tac (Q.INST [`infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`,
       `fn` |-> `fn`, `fn'` |-> `fn'`, `bb` |-> `bb`, `env` |-> `env`,
       `states` |-> `states`, `st` |-> `st`, `target` |-> `target`,
       `k` |-> `s.vs_inst_idx`] fmp_restore_planned_target) >>
     fs[Abbr `point`, Abbr `live`, Abbr `erased`, Abbr `eidx`]) >>
  qabbrev_tac `pop = fmp_pop_at infos erased live env point
        (EL s.vs_inst_idx bb.bb_instructions) st` >>
  PairCases_on `pop` >>
  `~fmp_stage_before_root infos ctx fn t.vs_current_bb s.vs_inst_idx` by
    (strip_tac >>
     `st.frs_stack = []` by fs[] >>
     qpat_x_assum `Abbrev ((pop0,pop1) = _)` mp_tac >>
     simp[markerTheory.Abbrev_def, fmpReclaimDefsTheory.fmp_pop_at_def,
          fmpReclaimDefsTheory.fmp_pop_prefix_def] >>
     rw[] >> gvs[fmpReclaimDefsTheory.fmp_pop_target_def]) >>
  qpat_x_assum `if fmp_stage_before_root _ _ _ _ _ then _ else _` mp_tac >>
  simp[] >> strip_tac >>
  qpat_x_assum `Abbrev ((pop0,pop1) = _)`
    (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  fs[] >> drule_all fmp_restore_partition >> simp[] >> strip_tac >>
  qabbrev_tac `ps = TAKE (LENGTH pop0) regions` >>
  qabbrev_tac `ks = DROP (LENGTH pop0) regions` >>
  `regions = ps ++ ks` by simp[Abbr `ps`, Abbr `ks`] >>
  `ps <> []` by (strip_tac >> gvs[]) >>
  qabbrev_tac `cut = (LAST ps).fr_lo` >>
  qabbrev_tac `eb = fmp_frame_base (w2n fmp) stk` >>
  qabbrev_tac `elo = fmp_frame_lo (w2n vs'.vs_initial_fmp) ts` >>
  `fmp_ledger_ok (fn_insts fn) env t lo (ps ++ ks) /\
   EVERY (\r. elo <= r.fr_lo) (ps ++ ks) /\ fmp_ledger_link sm eb lo (ps ++ ks)` by
    (qpat_assum `regions = ps ++ ks` (fn th => pure_rewrite_tac[GSYM th]) >> simp[]) >>
  `elo <= cut /\ cut <= lo` by
    (simp[Abbr `cut`] >> drule_all fmp_stage_cut_bounds >> simp[]) >>
  `lookup_var target t = SOME (n2w cut)` by
    (`MEM (LAST ps) (ps ++ ks)` by simp[LAST_MEM] >>
     drule_all fmpLedgerPropsTheory.fmp_ledger_mark >> simp[Abbr `cut`]) >>
  `?dst id. lookup_block t.vs_current_bb fn'.fn_blocks = SOME dst /\
      t.vs_inst_idx < LENGTH dst.bb_instructions /\
      EL t.vs_inst_idx dst.bb_instructions = mk_inst id ASSIGN [Var target] [runner]` by
    (mp_tac (Q.INST [`idx` |-> `s.vs_inst_idx`] fmp_restore_lowered_code) >>
     (impl_tac >- (simp[Abbr `point`] >> metis_tac[])) >>
     disch_then (qx_choosel_then [`dst`,`id`,`pos`,`ki`] strip_assume_tac) >>
     `bb.bb_label = t.vs_current_bb` by metis_tac[] >>
     qpat_x_assum `bb.bb_label = t.vs_current_bb` SUBST_ALL_TAC >>
     qpat_x_assum `s.vs_current_bb = t.vs_current_bb` SUBST_ALL_TAC >>
     `t.vs_inst_idx = ki` suffices_by
       (disch_then SUBST1_TAC >> qexistsl [`dst`,`id`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `fmp_stage_roots _ _ _ = _` kall_tac >>
     reverse (Cases_on `fn_is_context_entry ctx fn`)
     >- (gvs[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
         Cases_on `t.vs_current_bb = rl` >> simp[fmp_stage_tidx_def]) >>
     `?labels. fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels` by metis_tac[] >>
     `!ls (p:string -> num) lbl. ALOOKUP (MAP (\l. (l,p l)) ls) lbl =
        if MEM lbl ls then SOME (p lbl) else NONE` by
       (rpt gen_tac >> Cases_on `MEM lbl ls` >>
        simp[alistTheory.ALOOKUP_TABULATE, alistTheory.ALOOKUP_NONE, MAP_MAP_o, combinTheory.o_DEF]) >>
     `fn_entry_label fn = SOME rl /\
      ?users retpc tail. split_fmp_entry fn = SOME (FmpEntryLayout users retpc tail) /\
          rp = LENGTH users + LENGTH (OPTION_TO_LIST retpc)` by
       (Cases_on `fn.fn_blocks` >> Cases_on `split_fmp_entry fn` >>
        gvs[fmp_stage_root_def, fn_entry_label_def, entry_block_def] >>
        rename1 `split_fmp_entry fn = SOME layout` >> Cases_on `layout` >> gvs[] >>
        metis_tac[]) >>
     `t.vs_current_bb = rl ==>
        LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions) = rp` by
       (disch_then SUBST_ALL_TAC >> drule_all fmp_control_entry_prefix >> simp[]) >>
     Cases_on `MEM t.vs_current_bb labels` >> Cases_on `t.vs_current_bb = rl` >>
     gvs[fmp_stage_root_at_def, fmp_stage_roots_def]) >>
  drule_all fmp_restore_target_run >> strip_tac >>
  qabbrev_tac `sm' = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < cut}` >>
  qabbrev_tac `t1 = (update_var runner (n2w cut) t) with vs_inst_idx := SUC t.vs_inst_idx` >>
  `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < eb ==> c + z <= elo` by
    (rpt strip_tac >> qpat_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _` drule >> simp[]) >>
  `sm' = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < (LAST ps).fr_lo}` by
    simp[Abbr `sm'`, Abbr `cut`] >>
  `fmp_env_rel sm' fn (live_vars_at live t.vs_current_bb eidx)
     G tn.t_var s t` by
    (irule (PURE_REWRITE_RULE [pairTheory.FST, pairTheory.SND]
       (Q.INST [`p` |-> `(t.vs_current_bb,eidx)`] fmp_restore_cut_env_erased)) >>
     qexistsl [`eb`,`elo`,`env`,`fmp0`,`infos`,`EL s.vs_inst_idx bb.bb_instructions`,
               `pop1`,`ks`,`lo`,`pop0`,`ps`,`s.vs_fmp`,`raw0`,`sm`,`st`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     gvs[Abbr `point`, Abbr `erased`]) >>
  `fmp_env_rel sm' fn (live_vars_at live t.vs_current_bb eidx)
     G tn.t_var s t1` by
    (simp[NoAsms, Abbr `t1`] >> irule fmp_restore_env_update_dead >>
     simp[Abbr `live`, Abbr `erased`] >>
     metis_tac[fmp_stage_runner_not_erased_live]) >>
  `~MEM runner (MAP (\r. r.fr_mark) (ps ++ ks))` by
    (drule_all fmp_stage_witness_pin >> strip_tac >>
     drule_all fmpStepAnalysisTheory.fmp_reclaim_states_stack >> strip_tac >>
     CCONTR_TAC >>
     `MEM runner st.frs_stack` by
       (qpat_assum `MAP (\r. r.fr_mark) regions = st.frs_stack` (SUBST1_TAC o SYM) >>
        qpat_assum `regions = ps ++ ks` SUBST1_TAC >>
        qpat_x_assum `~~MEM runner (MAP _ (ps ++ ks))` mp_tac >> simp[NoAsms]) >>
     qpat_x_assum `EVERY (fmp_dalloca_output erased) st.frs_stack`
       (mp_tac o Q.SPEC `runner` o REWRITE_RULE [EVERY_MEM]) >>
     simp[fmpStepStackTheory.fmp_dalloca_output_def, Abbr `erased`,
          fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, MEM_FILTER] >>
     qx_gen_tac `inst'` >>
     qpat_assum `!i. MEM i (fn_insts fn) ==> _` (qspec_then `inst'` mp_tac) >>
     simp[NoAsms] >> tautLib.TAUT_TAC) >>
  `fmp_ledger_ok (fn_insts fn) env t cut ks` by
    (drule_all fmpLedgerPropsTheory.fmp_ledger_split >> simp[Abbr `cut`]) >>
  `fmp_ledger_ok (fn_insts fn) env (update_var runner (n2w cut) t) cut ks` by
    (irule fmpLedgerPropsTheory.fmp_ledger_update_fresh >> fs[MEM_MAP]) >>
  `fmp_ledger_ok (fn_insts fn) env t1 cut ks` by
    (simp[NoAsms, Abbr `t1`] >> irule fmpLedgerPropsTheory.fmp_ledger_frame >>
     goal_assum (drule_at Any) >> simp[lookup_var_def]) >>
  `!base. fmp_sites_ok sm base raw0 lo s.vs_fmp ==> fmp_sites_ok sm' base raw0 cut s.vs_fmp` by
    (rpt strip_tac >> drule_all fmp_restore_cut_sites >> simp[Abbr `cut`]) >>
  `fmp_frame_covers sm' env eb cut
     (DRESTRICT G (set (live_vars_at live t.vs_current_bb eidx)))` by
    (irule fmp_restore_cut_covers >> qexistsl [`lo`,`sm`] >> simp[Abbr `sm'`]) >>
  `fmp_ledger_link sm' eb cut ks` by
    (drule_all fmp_restore_cut_link >> simp[Abbr `cut`]) >>
  `fmp_params_rel sm' PG s t` by
    (simp[NoAsms, Abbr `sm'`] >> irule fmp_restore_params_rel >> gvs[Abbr `elo`] >> metis_tac[]) >>
  `fmp_params_rel sm' PG s t1` by
    (simp[NoAsms, Abbr `t1`, fmp_params_rel_def, update_var_def] >>
     qpat_x_assum `fmp_params_rel sm' PG s t` mp_tac >> simp[NoAsms, fmp_params_rel_def]) >>
  `fmp_saved_rel C' sm' fmp0 raw0 stk ts` by
    (simp[NoAsms, Abbr `sm'`] >>
     qpat_assum `raw0 = w2n fmp` SUBST1_TAC >>
     irule fmp_restore_saved_rel >> gvs[Abbr `elo`] >> metis_tac[]) >>
  `fmp0 <= cut` by
    (drule fmp_restore_saved_lower >> fs[Abbr `elo`] >> decide_tac) >>
  (* The restriction preserves the cross-frame bounds and both frontier cases. *)
  `!b z c id. FLOOKUP sm' (b,z) = SOME (c,id) ==>
      (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)` by
    (simp[NoAsms, Abbr `sm'`, FLOOKUP_DRESTRICT] >> rpt strip_tac >>
     qpat_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _` drule >> simp[]) >>
  `~fn_is_context_entry ctx fn ==> fmp_frontier_rel elo eb cut s.vs_fmp` by
    (strip_tac >> qpat_x_assum `if fn_is_context_entry ctx fn then _ else _` mp_tac >>
     simp[] >> strip_tac >> simp[Abbr `cut`] >>
     drule_all fmp_restore_frontier_cut >> simp[]) >>
  `fn_is_context_entry ctx fn ==>
    ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0 s.vs_current_bb seed /\
           seed <= cut /\ fmp_frontier_rel seed raw0 cut s.vs_fmp /\
           EVERY (\r. seed <= r.fr_lo) ks` by
    (strip_tac >> qpat_x_assum `if fn_is_context_entry ctx fn then _ else _` mp_tac >>
     simp[] >> strip_tac >> qexists_tac `seed` >>
     `EVERY (\r. seed <= r.fr_lo) (ps ++ ks)` by simp[EVERY_APPEND] >>
     `seed <= cut` by
       (simp[Abbr `cut`] >>
        qpat_assum `EVERY (\r. seed <= r.fr_lo) ps`
          (mp_tac o Q.SPEC `LAST ps` o REWRITE_RULE [EVERY_MEM]) >> simp[LAST_MEM]) >>
     simp[Abbr `cut`] >> drule_all fmp_restore_frontier_cut >> simp[]) >>
  `fmp_frame_rel sm' fmp0 raw0 eb elo cut T fn fn' PG G tn.t_var s t1` by
    (mp_tac (Q.INST [`ctx` |-> `ctx`, `env` |-> `env`, `infos` |-> `infos`,
       `insts` |-> `bb.bb_instructions`, `ks` |-> `ks`, `lo` |-> `lo`,
       `plan` |-> `fmp_stage_plan infos ctx fn`, `rl` |-> `rl`, `rp` |-> `rp`,
       `runner` |-> `runner`, `st` |-> `st`, `states` |-> `states`, `t` |-> `t`,
       `sm'` |-> `sm'`, `fmp0` |-> `fmp0`, `raw0` |-> `raw0`, `eb` |-> `eb`,
       `elo` |-> `elo`, `cut` |-> `cut`, `fn` |-> `fn`, `fn'` |-> `fn'`,
       `PG` |-> `PG`, `G` |-> `G`, `tv` |-> `tn.t_var`, `s` |-> `s`, `t1` |-> `t1`]
       fmp_restore_postroot_frame_at) >>
     impl_tac
     >- (map_every (fn tm => qpat_assum tm
           (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE[th]) >> PURE_REWRITE_TAC[th]))
           [`s.vs_current_bb = t.vs_current_bb`,
            `fmp0 = w2n vs'.vs_initial_fmp`, `raw0 = w2n fmp`] >>
         map_every (fn tm => qpat_assum tm
           (pure_rewrite_tac o single o GSYM o REWRITE_RULE[markerTheory.Abbrev_def]))
           [`Abbrev (erased = _)`, `Abbrev (live = _)`, `Abbrev (eidx = _)`,
            `Abbrev (t1 = _)`] >>
         qpat_assum `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb`
           (fn th => pure_rewrite_tac[th, optionTheory.option_case_def]) >>
         `EVERY (\r. elo <= r.fr_lo) ks` by
           (qpat_assum `EVERY (\r. elo <= r.fr_lo) (ps ++ ks)` mp_tac >>
            simp[NoAsms, EVERY_APPEND]) >>
         `point = (t.vs_current_bb,eidx)` by simp[Abbr `point`] >>
         qpat_assum `point = (t.vs_current_bb,eidx)` (SUBST1_TAC o SYM) >>
         qpat_assum `fmp_pop_at _ _ _ _ point _ _ = _`
           (fn th => pure_rewrite_tac[th, pairTheory.SND]) >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
         simp[NoAsms] >>
         TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
         rpt strip_tac >>
         qpat_assum `fn_is_context_entry ctx fn ==> ?seed. _` drule >>
         strip_tac >> qexists_tac `seed` >> simp[]) >>
     simp[]) >>
  `(case floor of NONE => sm' = FEMPTY
    | SOME seed => fmp_sites_ok sm' seed raw0 cut s.vs_fmp)` by
    (qpat_x_assum `case floor of NONE => sm = FEMPTY | SOME _ => _` mp_tac >>
     Cases_on `floor` >- (simp[NoAsms, Abbr `sm'`] >> disch_then SUBST1_TAC >> simp[]) >>
     simp[]) >>
  `ld_memory_agree (fmp_ld_sites sm') (fmp_memory_ceiling eom floor)
     tn.t_mem s.vs_memory t.vs_memory` by
    (simp[NoAsms, Abbr `sm'`] >> irule fmp_memory_agree_drestrict >> first_assum ACCEPT_TAC) >>
  (* A saved entry snapshot is independent of the current frame's cut. *)
  `?floor'. fmp_locked_floor C' fmp0 raw0 fn s cut stk ts floor' /\
      (case floor' of NONE => sm' = FEMPTY
       | SOME seed => fmp_sites_ok sm' seed raw0 cut s.vs_fmp) /\
      ld_memory_agree (fmp_ld_sites sm') (fmp_memory_ceiling eom floor')
        tn.t_mem s.vs_memory t.vs_memory` by
    (Cases_on `stk` >> Cases_on `ts` >>
     TRY (qpat_assum `fmp_saved_rel C' sm fmp0 raw0 _ _`
            (mp_tac o REWRITE_RULE [fmp_saved_rel_def]) >> simp[NoAsms] >> NO_TAC)
     >- (qpat_x_assum `fmp_locked_floor C' fmp0 raw0 fn s lo [] [] floor` mp_tac >>
         simp[NoAsms, fmp_locked_floor_def, fmp_entry_snapshot_def] >>
         strip_tac >>
         rename1 `fmp_stage_lowered ei ec er fn entry'` >>
         `entry' = fn'` by
           (qpat_x_assum `lookup_function fn.fn_name C'.ctx_functions = SOME entry'` mp_tac >>
            simp[]) >>
         qpat_x_assum `entry' = fn'` SUBST_ALL_TAC >>
         `fn_is_context_entry ctx fn` by
           (drule frame_reachable_entry_frame >> simp[] >> strip_tac >>
            drule ctxLookupAgreeHelpersTheory.lookup_function_selected_name >> strip_tac >>
            drule_all (Q.INST [`infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`]
                        fmp_stage_witness_pin) >> simp[]) >>
         `wf_function fn /\ all_reachable fn` by
           (qpat_assum `o1_fn_shape C fn` mp_tac >>
            qpat_assum `make_ssa_input_ok fn` mp_tac >>
            simp[NoAsms, o1_fn_shape_def, make_ssa_input_ok_def]) >>
         `fn_inst_ids_distinct fn'` by
           (`lookup_function fn.fn_name C.ctx_functions = SOME fn` by
              (drule frame_reachable_entry_frame >> simp[] >> strip_tac >>
               qpat_x_assum `lookup_function _ C.ctx_functions = SOME fn`
                 (fn th => assume_tac th >>
                    mp_tac (MATCH_MP ctxLookupAgreeHelpersTheory.lookup_function_selected_name th)) >>
               disch_then (SUBST_ALL_TAC o SYM) >> first_assum ACCEPT_TAC) >>
            drule_all fmp_call_target_wf >> simp[venomWfTheory.wf_function_def]) >>
         `fmp_stage_roots ei ec fn = fmp_stage_roots infos ctx fn` by
           (irule fmp_stage_entry_roots_agree >> simp[] >> metis_tac[]) >>
         Cases_on `fmp_stage_entry_phase ei ec fn s.vs_current_bb s.vs_inst_idx`
         >- (qexists_tac `floor` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
             qexistsl [`fn'`,`ei`,`ec`,`er`] >>
             qpat_assum `fmp_stage_entry_phase ei ec fn _ _ = FmpBeforeUse`
               (fn th => simp[NoAsms, th]) >>
             rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
             qpat_x_assum `case FmpBeforeUse of FmpBeforeUse => _
               | FmpPendingRoot => _ | FmpAfterUse => _` mp_tac >> simp[NoAsms])
         >- (qpat_x_assum `case FmpPendingRoot of FmpBeforeUse => _
               | FmpPendingRoot => _ | FmpAfterUse => _` mp_tac >> simp[NoAsms] >> strip_tac >>
             (* Pending floors select the installed root in this block. *)
             `?p. fmp_stage_root_at ei ec fn s.vs_current_bb = SOME p` by
               (Cases_on `fmp_stage_root_at ei ec fn s.vs_current_bb` >> simp[] >>
                qpat_x_assum `fmp_stage_entry_phase ei ec fn _ _ = FmpPendingRoot` mp_tac >>
                simp[fmp_stage_entry_phase_def, fmpEntryRootPhaseTheory.fmp_entry_phase_def] >>
                IF_CASES_TAC >> simp[]) >>
             `fmp_stage_root_at infos ctx fn s.vs_current_bb = SOME p` by
               (qpat_x_assum `fmp_stage_root_at ei ec fn s.vs_current_bb = SOME p` mp_tac >>
                simp[NoAsms, fmp_stage_root_at_def] >>
                qpat_assum `fmp_stage_roots ei ec fn = fmp_stage_roots infos ctx fn` SUBST1_TAC >>
                simp[NoAsms]) >>
             `!ii cc rr seed. fmp_stage_root_at ii cc fn s.vs_current_bb = SOME p /\
                 fmp_entry_floor_witness ii cc rr fn fn' fmp0 s.vs_current_bb seed ==>
                 ?iid bound. get_instruction dst (SND p) =
                      SOME (mk_inst iid INITIAL_FMP [Lit bound] [rr]) /\
                      seed = venomLayout$initial_fmp_value fmp0 (w2n bound)` by
               (rpt strip_tac >>
                qpat_x_assum `fmp_entry_floor_witness ii cc rr fn fn' fmp0 _ seed`
                  (mp_tac o REWRITE_RULE [fmp_entry_floor_witness_def]) >>
                strip_tac >>
                rename1 `lookup_block root_lbl fn'.fn_blocks = SOME root_bb` >>
                rename1 `get_instruction root_bb root_idx = SOME (mk_inst iid INITIAL_FMP [Lit bound] [rr])` >>
                `root_lbl = s.vs_current_bb` by
                  (qpat_x_assum `IS_SOME (fmp_stage_root_at ii cc fn _) ==> _` mp_tac >> simp[]) >>
                qpat_x_assum `root_lbl = _` SUBST_ALL_TAC >>
                `p = (s.vs_current_bb,root_idx)` by
                  (qpat_x_assum `fmp_stage_root_at ii cc fn _ = SOME (_,root_idx)` mp_tac >> simp[]) >>
                `root_bb = dst` by
                  (qpat_x_assum `lookup_block s.vs_current_bb fn'.fn_blocks = SOME root_bb` mp_tac >> simp[]) >>
                qpat_x_assum `root_bb = dst` SUBST_ALL_TAC >>
                qpat_x_assum `p = (s.vs_current_bb,root_idx)` SUBST_ALL_TAC >>
                qexistsl [`iid`,`bound`] >> simp[]) >>
             qpat_assum `fn_is_context_entry ctx fn ==> ?seed. _` drule >> strip_tac >>
             `seed = lo` by
               (qpat_assum `!ii cc rr seed. _` (qspecl_then [`ei`,`ec`,`er`,`lo`] mp_tac) >>
                impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
                qpat_x_assum `!ii cc rr seed. _` (qspecl_then [`infos`,`ctx`,`runner`,`seed`] mp_tac) >>
                impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
                qpat_x_assum `get_instruction dst (SND p) = SOME (mk_inst _ INITIAL_FMP _ [runner])`
                  mp_tac >> simp[mk_inst_def]) >>
             `cut = lo` by decide_tac >>
             qexists_tac `floor` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
             qexistsl [`fn'`,`ei`,`ec`,`er`] >>
             qpat_assum `fmp_stage_entry_phase ei ec fn _ _ = FmpPendingRoot`
               (fn th => simp[NoAsms, th]) >>
             qpat_assum `cut = lo` SUBST1_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC)
         >> qpat_x_assum `case FmpAfterUse of FmpBeforeUse => _
              | FmpPendingRoot => _ | FmpAfterUse => _` mp_tac >> simp[NoAsms] >> strip_tac >>
            rename1 `floor = SOME old_seed` >>
            Cases_on `old_seed <= cut`
            >- (qexists_tac `floor` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
                qexistsl [`fn'`,`ei`,`ec`,`er`] >>
                qpat_assum `fmp_stage_entry_phase ei ec fn _ _ = FmpAfterUse`
                  (fn th => simp[NoAsms, th]) >>
                rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
                qexists_tac `old_seed` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
            (* The active seed can replace an older lock above the cut. *)
            qpat_assum `fn_is_context_entry ctx fn ==> ?seed. _` drule >> strip_tac >>
            `fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
              (`fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx =
                fmp_stage_entry_phase ei ec fn s.vs_current_bb s.vs_inst_idx` suffices_by
                 (disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
               irule fmp_stage_entry_phase_agrees >> simp[] >> metis_tac[]) >>
            `seed <= raw0 /\ raw0 <= w2n s.vs_fmp` by
              (qpat_assum `fmp_frontier_rel seed raw0 cut s.vs_fmp` mp_tac >>
               simp[NoAsms, fmpLowerSequenceExecTheory.fmp_frontier_rel_def]) >>
            qexists_tac `SOME seed` >> simp[NoAsms] >> rpt conj_tac
            >- (qexistsl [`fn'`,`infos`,`ctx`,`runner`] >>
                qpat_assum `fmp_stage_entry_phase infos ctx fn _ _ = FmpAfterUse`
                  (fn th => simp[NoAsms, th]) >>
                rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
                qexists_tac `seed` >> simp[NoAsms] >> rpt conj_tac >> first_assum ACCEPT_TAC)
            >- (`fmp_sites_ok sm' old_seed raw0 cut s.vs_fmp` by
                  (qpat_x_assum `case floor of NONE => sm' = FEMPTY | SOME x => _` mp_tac >>
                   qpat_assum `floor = SOME old_seed` (fn th => simp[NoAsms, th])) >>
                qpat_x_assum `fmp_sites_ok sm' old_seed raw0 cut s.vs_fmp` mp_tac >>
                simp[NoAsms, fmp_sites_ok_def] >> strip_tac >>
                conj_tac >- (rpt gen_tac >> strip_tac >>
                   qpat_assum `!b z c id. FLOOKUP sm' (b,z) = SOME (c,id) ==> 0 < z /\ _` drule >>
                   strip_tac >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> decide_tac) >>
                (strip_tac >> metis_tac []))
            >> `ld_memory_agree (fmp_ld_sites sm') (MIN eom old_seed)
                  tn.t_mem s.vs_memory t.vs_memory` by
                 (qpat_x_assum `ld_memory_agree (fmp_ld_sites sm') _ _ _ _` mp_tac >>
                  qpat_assum `floor = SOME old_seed`
                    (fn th => simp[NoAsms, th, fmp_memory_ceiling_def])) >>
               qpat_x_assum `ld_memory_agree (fmp_ld_sites sm') (MIN eom old_seed) _ _ _` mp_tac >>
               pure_rewrite_tac [fmp_memory_ceiling_def,
                 o1LowerDloadRelocationKernelTheory.ld_memory_agree_def] >>
               strip_tac >> conj_tac
               >- (rpt strip_tac >> qpat_assum `!i. i < MIN eom old_seed /\ _ ==> _` irule >>
                   simp[arithmeticTheory.MIN_LT] >>
                   qpat_x_assum `_ < MIN eom seed` mp_tac >> simp[NoAsms, arithmeticTheory.MIN_LT] >>
                   decide_tac) >>
               first_assum ACCEPT_TAC)
     >> rename1 `fmp_saved_rel C' sm fmp0 raw0 (_::_) (p::_)` >> PairCases_on `p` >>
        qexists_tac `floor` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
        qpat_assum `fmp_locked_floor C' fmp0 raw0 fn s lo _ _ floor` mp_tac >>
        simp[NoAsms, fmp_locked_floor_def, fmp_entry_snapshot_def]) >>
  qexistsl [`1`,`t1`,`cut`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms] >> conj_tac
  >- (qexists_tac `dst` >> conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `s.vs_current_bb = t.vs_current_bb` (SUBST1_TAC o SYM) >>
      qpat_assum `t.vs_inst_idx = fmp_stage_tidx _ _ _ _ _` (SUBST1_TAC o SYM) >>
      first_assum ACCEPT_TAC) >>
  `sm' = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < cut}` by
    simp[NoAsms, Abbr `sm'`] >>
  pop_assum (SUBST1_TAC o SYM) >>
  qpat_assum `fmp0 = w2n vs'.vs_initial_fmp` (SUBST1_TAC o SYM) >>
  qpat_assum `raw0 = w2n fmp` (SUBST1_TAC o SYM) >>
  simp[NoAsms, fmp_stage_rel_def] >>
  conj_tac >- (first_assum irule >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (qexists_tac `fn'` >> conj_tac >- first_assum ACCEPT_TAC >>
      qpat_x_assum `fmp_frame_rel sm' fmp0 raw0 eb elo cut T _ _ _ _ _ _ _` mp_tac >>
      simp[NoAsms, Abbr `eb`, Abbr `elo`] >>
      qpat_assum `fmp0 = w2n vs'.vs_initial_fmp` (SUBST1_TAC o SYM) >>
      qpat_assum `raw0 = w2n fmp` (SUBST1_TAC o SYM) >> simp[NoAsms]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms, Abbr `t1`, update_var_def] >> conj_tac
  >- (qexists_tac `floor'` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (qpat_assum `s.vs_call_ctx = t.vs_call_ctx` SUBST1_TAC >>
      qpat_x_assum `ld_shared_agree D t.vs_call_ctx.cc_address tn s t` mp_tac >>
      simp[NoAsms, o1LowerDloadSharedTheory.ld_shared_agree_def]) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Resume fmp_stage_restore[idle]:
  `fmp_frame_rel sm (w2n vs'.vs_initial_fmp) (w2n fmp)
     (fmp_frame_base (w2n fmp) stk)
     (fmp_frame_lo (w2n vs'.vs_initial_fmp) ts) lo T
     fn fn' PG G tn.t_var s t` by
    (irule fmp_restore_idle_frame >> simp[] >>
     (conj_tac >- metis_tac[]) >>
     qexistsl [`ctx`, `infos`, `runner`] >> gvs[]) >>
  `DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo} = sm` by
    metis_tac[fmpStageFmpStepsLedgerRestrictTheory.fmp_restrict_identity] >>
  qexistsl [`0`, `t`, `lo`] >> simp[fmp_stage_rel_def] >>
  reverse conj_tac >- metis_tac[] >>
  drule_all fmp_restore_active_bound >> strip_tac >>
  irule fmp_restore_target_run_zero >>
  qexistsl [`bb'`, `fn'`] >> gvs[]
QED
*)
Resume fmp_stage_restore[idle]:
  `fmp_frame_rel sm (w2n vs'.vs_initial_fmp) (w2n s.vs_initial_fmp)
     (fmp_frame_base (w2n s.vs_initial_fmp) stk)
     (fmp_frame_lo (w2n vs'.vs_initial_fmp) ts) lo T
     fn fn' PG G tn.t_var s t` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `fn'` |-> `fn'`, `bb` |-> `bb`,
       `sm` |-> `sm`, `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n s.vs_initial_fmp`,
       `eb` |-> `fmp_frame_base (w2n s.vs_initial_fmp) stk`,
       `elo` |-> `fmp_frame_lo (w2n vs'.vs_initial_fmp) ts`,
       `lo` |-> `lo`, `PG` |-> `PG`, `G` |-> `G`, `tv` |-> `tn.t_var`,
       `s` |-> `s`, `t` |-> `t`, `infos` |-> `infos`, `ctx` |-> `ctx`,
       `runner` |-> `runner`] fmp_restore_idle_frame) >>
     qpat_assum `s.vs_current_bb = t.vs_current_bb` (fn th =>
       RULE_ASSUM_TAC (PURE_REWRITE_RULE [th]) >> PURE_REWRITE_TAC [th]) >>
     qpat_assum `s.vs_initial_fmp = fmp` (fn th =>
       RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM th]) >> PURE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `t.vs_initial_fmp = vs'.vs_initial_fmp`
       (fn th => PURE_REWRITE_TAC [th]) >>
     impl_tac
     >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
         simp[NoAsms] >>
         qpat_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _` mp_tac >>
         simp[NoAsms]) >>
     simp[]) >>
  `DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo} = sm` by
    metis_tac[fmpStageFmpStepsLedgerRestrictTheory.fmp_restrict_identity] >>
  qexistsl [`0`, `t`, `lo`] >> simp[fmp_stage_rel_def] >>
  reverse conj_tac >- metis_tac[] >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  drule_all fmp_restore_idle_bound >> strip_tac >>
  irule fmp_restore_target_run_zero >> qexistsl [`target`, `fn'`] >> fs[] >>
  qpat_assum `s.vs_current_bb = t.vs_current_bb` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Resume fmp_stage_restore[execute]:
  drule_all fmp_restore_planned_needs >> strip_tac >>
  `!rl' rp'. fmp_stage_root infos ctx fn = SOME (rl',rp') /\
     bb.bb_label = rl' ==> rp' <= s.vs_inst_idx` by (rpt strip_tac >> gvs[] >> decide_tac) >>
  `?bb' id. lookup_block bb.bb_label fn'.fn_blocks = SOME bb' /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      bb.bb_label bb.bb_instructions s.vs_inst_idx < LENGTH bb'.bb_instructions /\
    EL (fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      bb.bb_label bb.bb_instructions s.vs_inst_idx) bb'.bb_instructions =
      mk_inst id ASSIGN [Var (LAST ps).fr_mark] [runner]` by
    (irule fmp_restore_lowered_code >> simp[] >>
     qexists `info` >> simp[]) >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
   t.vs_inst_idx < LENGTH bb'.bb_instructions /\
   EL t.vs_inst_idx bb'.bb_instructions =
      mk_inst id ASSIGN [Var (LAST ps).fr_mark] [runner]` by gvs[] >>
  drule_all fmp_restore_target_run >> strip_tac >>
  qabbrev_tac `cut = (LAST ps).fr_lo` >>
  qabbrev_tac `sm' = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < cut}` >>
  qabbrev_tac `t1 = (update_var runner (n2w cut) t) with vs_inst_idx := SUC t.vs_inst_idx` >>
  suspend "transport"
QED

Resume fmp_stage_restore[transport]:
  `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\
    b < fmp_frame_base (w2n s.vs_initial_fmp) stk ==>
    c + z <= fmp_frame_lo (w2n vs'.vs_initial_fmp) ts` by metis_tac[] >>
  `fmp_env_rel sm' fn
    (live_vars_at (liveness_analyze fn) t.vs_current_bb s.vs_inst_idx) G tn.t_var s t` by
    (`EVERY (\r. fmp_frame_lo (w2n vs'.vs_initial_fmp) ts <= r.fr_lo) (ps ++ ks)` by simp[] >>
     `sm' = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < (LAST ps).fr_lo}` by
       simp[Abbr `sm'`, Abbr `cut`] >>
     drule (PURE_REWRITE_RULE [pairTheory.FST, pairTheory.SND]
       (Q.INST [`p` |-> `(t.vs_current_bb,s.vs_inst_idx)`] (SPEC_ALL fmp_restore_cut_env))) >>
     disch_then irule >> simp[Abbr `sm'`, Abbr `cut`] >>
     (conj_tac >- metis_tac[]) >>
     qexistsl [`fmp_frame_base (w2n s.vs_initial_fmp) stk`,
       `fmp_frame_lo (w2n vs'.vs_initial_fmp) ts`, `w2n vs'.vs_initial_fmp`,
       `s.vs_fmp`, `w2n s.vs_initial_fmp`, `sm`] >> simp[] >> metis_tac[]) >>
  suspend "frame"
QED

Resume fmp_stage_restore[frame]:
  `~MEM runner (MAP (\r. r.fr_mark) (ps ++ ks))` by
    (drule_all fmp_stage_witness_pin >> strip_tac >>
     drule_all fmpStepAnalysisTheory.fmp_reclaim_states_stack >>
     gvs[EVERY_MEM, fmpStepStackTheory.fmp_dalloca_output_def] >> metis_tac[]) >>
  drule_all fmpLedgerPropsTheory.fmp_ledger_split >> strip_tac >>
  `fmp_ledger_ok (fn_insts fn) env (update_var runner (n2w cut) t) cut ks` by
    (irule fmpLedgerPropsTheory.fmp_ledger_update_fresh >>
     gvs[Abbr `cut`, MEM_MAP, MEM_APPEND]) >>
  `fmp_ledger_ok (fn_insts fn) env t1 cut ks` by
    (simp[Abbr `t1`] >> irule fmpLedgerPropsTheory.fmp_ledger_frame >>
     goal_assum (drule_at Any) >> simp[lookup_var_def]) >>
  `fmp_env_rel sm' fn
    (live_vars_at (liveness_analyze fn) t.vs_current_bb s.vs_inst_idx) G tn.t_var s t1` by
    (simp[Abbr `t1`] >> irule fmp_restore_env_update_dead >>
     simp[] >> metis_tac[fmp_stage_runner_not_live]) >>
  suspend "cutfields"
QED

Resume fmp_stage_restore[cutfields]:
  `EVERY (\r. fmp_frame_lo (w2n vs'.vs_initial_fmp) ts <= r.fr_lo) (ps ++ ks)` by simp[] >>
  `sm' = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < (LAST ps).fr_lo}` by
    simp[Abbr `sm'`, Abbr `cut`] >>
  `fmp_sites_ok sm' (w2n vs'.vs_initial_fmp) (w2n s.vs_initial_fmp) cut s.vs_fmp` by
    (drule_all fmp_restore_cut_sites >> simp[Abbr `cut`]) >>
  `fmp_frame_covers sm' env (fmp_frame_base (w2n s.vs_initial_fmp) stk) cut G` by
    (irule fmp_restore_cut_covers >> metis_tac[]) >>
  `fmp_ledger_link sm' (fmp_frame_base (w2n s.vs_initial_fmp) stk) cut ks` by
    (drule_all fmp_restore_cut_link >> simp[Abbr `cut`]) >>
  `fmp_params_rel sm' PG s t` by
    (simp[NoAsms, Abbr `sm'`] >> irule fmp_restore_params_rel >> metis_tac[]) >>
  `fmp_params_rel sm' PG s t1` by
    (simp[NoAsms, Abbr `t1`, fmp_params_rel_def, update_var_def] >>
     qpat_x_assum `fmp_params_rel sm' PG s t` mp_tac >>
     metis_tac[fmp_params_rel_def]) >>
  `w2n vs'.vs_initial_fmp <= cut` by
    (drule fmp_restore_saved_lower >> strip_tac >> decide_tac) >>
  suspend "reconstruct"
QED

Resume fmp_stage_restore[reconstruct]:
  `!b z c id. FLOOKUP sm' (b,z) = SOME (c,id) ==>
    (fmp_frame_base (w2n s.vs_initial_fmp) stk <= b <=>
     fmp_frame_lo (w2n vs'.vs_initial_fmp) ts <= c) /\
    (b < fmp_frame_base (w2n s.vs_initial_fmp) stk ==>
     c + z <= fmp_frame_lo (w2n vs'.vs_initial_fmp) ts /\
     b + z <= fmp_frame_base (w2n s.vs_initial_fmp) stk)` by
    (simp[NoAsms, Abbr `sm'`, FLOOKUP_DRESTRICT] >> rpt strip_tac >>
     qpat_x_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _` drule >> simp[]) >>
  `fmp_frame_rel sm' (w2n vs'.vs_initial_fmp) (w2n s.vs_initial_fmp)
    (fmp_frame_base (w2n s.vs_initial_fmp) stk)
    (fmp_frame_lo (w2n vs'.vs_initial_fmp) ts) cut T fn fn' PG G tn.t_var s t1` by
    (qpat_x_assum `Abbrev (ps = _)` kall_tac >>
     qpat_x_assum `Abbrev (ks = _)` kall_tac >>
     irule fmp_restore_postroot_frame >>
     rpt conj_tac
     >- first_assum MATCH_ACCEPT_TAC
     >- first_assum MATCH_ACCEPT_TAC
     >- first_assum MATCH_ACCEPT_TAC
     >- first_assum MATCH_ACCEPT_TAC
     >- simp[]
     >- (qexists `lo` >> conj_tac >> first_assum MATCH_ACCEPT_TAC)
     >- simp[]
     >- (qexistsl [`ctx`, `env`, `infos`, `bb.bb_instructions`, `ks`,
               `fmp_stage_plan infos ctx fn`, `rl`, `rp`, `runner`, `st`, `states`, `t`] >>
         qpat_assum `s.vs_current_bb = _` (fn th => rewrite_tac[th]) >>
         rpt conj_tac >> simp[Abbr `t1`]) >>
     metis_tac[]) >>
  suspend "joint"
QED

Resume fmp_stage_restore[joint]:
  `fmp_saved_rel C' sm' (w2n vs'.vs_initial_fmp) (w2n s.vs_initial_fmp) stk ts` by
    (simp[NoAsms, Abbr `sm'`] >> irule fmp_restore_saved_rel >> metis_tac[]) >>
  `ld_memory_agree (fmp_ld_sites sm') eom tn.t_mem s.vs_memory t.vs_memory` by
    (simp[NoAsms, Abbr `sm'`] >>
     irule fmp_memory_agree_drestrict >>
     first_assum MATCH_ACCEPT_TAC) >>
  qexistsl [`1`, `t1`, `cut`] >>
  qpat_x_assum `Abbrev (ps = _)` kall_tac >>
  qpat_x_assum `Abbrev (ks = _)` kall_tac >>
  simp[NoAsms] >>
  (conj_tac >- first_assum MATCH_ACCEPT_TAC) >>
  (conj_tac >- first_assum MATCH_ACCEPT_TAC) >>
  (conj_tac >- metis_tac[]) >>
  `fmp_stage_rel D C' sm' (w2n vs'.vs_initial_fmp)
    (w2n s.vs_initial_fmp) eom T stk PG G tn fn s cut t1 ts`
    suffices_by simp[NoAsms, Abbr `sm'`] >>
  simp[NoAsms, fmp_stage_rel_def] >>
  (conj_tac >- first_assum MATCH_ACCEPT_TAC) >>
  (conj_tac >- (qexists `fn'` >> conj_tac >> first_assum MATCH_ACCEPT_TAC)) >>
  (conj_tac >- first_assum MATCH_ACCEPT_TAC) >>
  simp[NoAsms, Abbr `t1`, update_var_def] >>
  (conj_tac >- first_assum MATCH_ACCEPT_TAC) >>
  (conj_tac >-
    (qpat_x_assum `ld_shared_agree _ _ _ _ _` mp_tac >>
     simp[NoAsms, o1LowerDloadSharedTheory.ld_shared_agree_def] >>
     simp[])) >>
  simp[]
QED

Finalise fmp_stage_restore

Theorem fmp_stage_entry:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  enters_block fn
    (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                vs_inst_idx := 0 |>) s1 /\
  active_inst fn inst s1 ==>
  ?n t1 lo bb' fn'.
    lookup_function name C'.ctx_functions = SOME fn' /\
    lookup_block lbl fn'.fn_blocks = SOME bb' /\
    (!k. fmp_target_run k C' name
           (vs' with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                        vs_inst_idx := 0 |>) n t1) /\
    fmp_stage_rel D C' FEMPTY (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
      [] [] FEMPTY entry_taint fn s1 lo t1 [] /\
    ((n = 0 /\ t1 = (vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) \/
     (n = 1 /\ ?id bound runner tail.
        bb'.bb_instructions = mk_inst id INITIAL_FMP [Lit bound] [runner]::tail /\
        t1 = (update_var runner (n2w (initial_fmp_value (w2n vs'.vs_initial_fmp) (w2n bound))) vs')
             with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 1|>))
Proof
  strip_tac >> drule_all fmp_stage_entry_with_marks >>
  disch_then (qx_choosel_then [`n`, `t1`, `lo`, `bb'`, `fn'`]
    (map_every assume_tac o CONJUNCTS)) >>
  drule fmpStageRelWithMarksTheory.fmp_stage_rel_with_marks_imp >> strip_tac >>
  qexistsl_tac [`n`, `t1`, `lo`, `bb'`, `fn'`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem fmp_stage_invoke_call:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn ivk s /\ active_inst fn ivk s /\
  ~s.vs_halted /\ ivk.inst_opcode = INVOKE /\
  decode_invoke ivk = SOME (nm,ops) /\ C.ctx_entry <> SOME nm /\
  lookup_function nm C.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
  enters_block callee cs s1 /\ active_inst callee inst s1 /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' ivk' t ==>
  ?ops' callee' args' cs' t1.
    ivk'.inst_opcode = INVOKE /\ decode_invoke ivk' = SOME (nm,ops') /\
    lookup_function nm C'.ctx_functions = SOME callee' /\
    eval_operands ops' t = SOME args' /\
    setup_callee callee' args' t = SOME cs' /\
    enters_block callee' cs' t1 /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F
      (<| cf_fn := fn; cf_inst := ivk; cf_state := s; cf_params := PG;
          cf_prov := G; cf_tvar := tn.t_var |> :: stk)
      (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) callee s1
      lo t1 ((t,lo)::ts)
Proof
  strip_tac >>
  drule_all fmp_call_match >> strip_tac >>
  mp_tac fmp_stage_invoke_call_from_match >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED

Theorem fmp_return_saved_restrict[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\
  fmp_saved_rel C' sm fmp0 raw0 stk ts /\
  EVERY (\f. w2n f.cf_state.vs_fmp <= cut) stk ==>
  fmp_saved_rel C' (DRESTRICT sm {key | FST key < cut}) fmp0 raw0 stk ts
Proof
  strip_tac >> irule fmp_saved_rel_drestrict >> simp[] >> conj_tac
  >- (rpt strip_tac >> `b < cut` suffices_by simp[FLOOKUP_DRESTRICT] >>
      `?pre rest. stk = pre ++ f::rest` by metis_tac[MEM_SPLIT] >>
      gvs[] >> drule_all fmp_stage_saved_facts >> strip_tac >>
      gvs[EVERY_MEM] >> res_tac >> decide_tac) >>
  rpt strip_tac >> `b < cut` suffices_by simp[FLOOKUP_DRESTRICT] >>
  `?pre rest. stk = pre ++ f::rest` by metis_tac[MEM_SPLIT] >>
  gvs[] >> drule_all fmp_stage_saved_facts >> strip_tac >>
  fs[EVERY_EL] >> first_x_assum (qspec_then `k` mp_tac) >>
  simp[] >> strip_tac >> fs[EVERY_MEM] >> res_tac >> decide_tac
QED

Theorem fmp_stage_invoke_return:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C (f::stk) PG G tn fn rinst s /\
  active_inst fn rinst s /\ ~s.vs_halted /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T (f::stk) PG G tn fn s lo t
    ((tc,lc)::ts) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' rinst' t /\
  step_inst k C rinst s = IntRet ret s_end /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) =
    SOME s' /\
  active_inst f.cf_fn inst'
    (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
  ?ret' t_end fc' ivk' t'.
    (!k'. step_inst k' C' rinst' t = IntRet ret' t_end) /\
    ret'.iret_values = ret.iret_values /\
    lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME fc' /\
    active_inst fc' ivk' tc /\
    bind_outputs ivk'.inst_outputs ret'.iret_values
      (adopt_return_fmp ret' (merge_callee_state tc t_end)) = SOME t' /\
    fmp_stage_rel D C'
      (DRESTRICT sm {key | FST key < w2n f.cf_state.vs_fmp})
      fmp0 raw0 eom F stk f.cf_params
      (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
      (tn with t_var :=
         DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      f.cf_fn (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) lc
      (t' with vs_inst_idx := SUC tc.vs_inst_idx) ts
Proof
  strip_tac >>
  `s.vs_call_ctx = f.cf_state.vs_call_ctx` by
    (drule ptr_reachable_stack_call_ctx >> simp[]) >>
  drule_all fmp_stage_ret_exec >> strip_tac >> gvs[] >>
  `?tn0. tn0.t_var = f.cf_tvar /\
    frame_reachable vs C stk f.cf_params f.cf_prov tn0
      f.cf_fn f.cf_inst f.cf_state /\
    active_inst f.cf_fn f.cf_inst f.cf_state /\
    f.cf_inst.inst_opcode = INVOKE /\
    EVERY (\g. w2n g.cf_state.vs_fmp <= w2n f.cf_state.vs_fmp) stk` by
    (mp_tac (Q.INST [`pre` |-> `[]`, `rest` |-> `stk`,
                      `inst` |-> `rinst`] fmp_stage_saved_facts) >>
     simp[] >> metis_tac[]) >>
  `fmp_saved_rel C' (DRESTRICT sm {key | FST key < w2n f.cf_state.vs_fmp})
      (w2n vs'.vs_initial_fmp) (w2n fmp) (f::stk) ((tc,lc)::ts)` by
    (irule fmp_return_saved_restrict >> simp[] >>
     conj_tac >- fs[fmp_stage_rel_def] >> metis_tac[]) >>
  fs[fmp_saved_rel_def] >>
  drule_at (Pos (el 2)) fmp_return_caller >> simp[] >>
  disch_then drule_all >>
  disch_then (qspec_then `t` strip_assume_tac) >>
  qexistsl_tac [`j`,`t1`] >> simp[] >>
  simp[fmp_stage_rel_def] >>
  qspec_then `\u. u with vs_vars := FEMPTY` mp_tac bind_outputs_preserves >>
  simp[update_var_def] >> disch_then imp_res_tac >>
  gvs[venom_state_component_equality, adopt_return_fmp_def,
     merge_callee_state_def] >>
  fs[fmp_stage_rel_def] >>
  `!b z c id.
    FLOOKUP sm (b,z) = SOME (c,id) /\ b < w2n f.cf_state.vs_fmp ==>
    c + z <= lc /\ b + z <= w2n f.cf_state.vs_fmp` by
    (rpt strip_tac >>
     qpat_assum `fmp_frame_rel sm _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o
        SIMP_RULE (srw_ss())
          [fmp_frame_rel_def, fmp_frame_base_def, fmp_frame_lo_def, LET_THM]) >>
     qpat_x_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _`
       drule >>
     simp[]) >>
  conj_tac >- metis_tac[fmp_sites_ok_return_restrict] >>
  conj_tac
  >- (qexists_tac `floor` >>
      conj_tac
      >- (irule fmp_locked_floor_ordinary_suc >> simp[] >>
          conj_tac
          >- (rpt strip_tac >>
              irule fmp_entry_phase_ordinary_suc >>
              `MEM f.cf_fn C.ctx_functions /\ o1_fn_shape C f.cf_fn` by
                (drule_all_then strip_assume_tac
                   (Q.INST [`fn` |-> `f.cf_fn`, `s` |-> `f.cf_state`,
                            `inst` |-> `f.cf_inst`] fmp_stage_frame_facts) >>
                 simp[]) >>
              `~MEM f.cf_inst.inst_opcode [PHI; RETPC_PARAM]` by simp[] >>
              metis_tac[fmp_ordinary_root_boundary]) >>
          PURE_REWRITE_TAC [fmp_locked_floor_def] >>
          qpat_assum `fmp_locked_floor _ _ _ fn s lo (f::stk) _ floor`
            (MATCH_ACCEPT_TAC o
             PURE_REWRITE_RULE [fmp_locked_floor_def, fmp_entry_snapshot_def])) >>
      conj_tac
      >- (Cases_on `floor` >> fs[] >>
          metis_tac[fmp_sites_ok_return_restrict]) >>
      metis_tac[fmp_memory_agree_drestrict]) >>
  fs[o1LowerDloadSharedTheory.ld_shared_agree_def]
QED
