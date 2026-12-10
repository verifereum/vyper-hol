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
  fmpStageCallArity fmpStageRetStep
  fmpStageFmpStepsRetpcControl fmpStageFmpStepsRetpcFrame
  fmpStageFmpStepsRetpcPreservation fmpLowerDefs unitShapeDefs
  fmpStageFmpStepsCallMatch fmpStageFmpStepsCallAssemble
  fmpStageFmpStepsDallocaExec fmpStageFmpStepsDallocaFrame
  fmpStageFmpStepsDallocaSaved fmpStageFmpStepsDallocaShared
  fmpStepAnalysis fmpStepStack fmpStepSupply
  fmpStageFmpStepsRestoreControl fmpStageFmpStepsRestoreCut
  fmpStageFmpStepsRestoreIdle fmpStageFmpStepsRestoreFrame
  fmpStageFmpStepsLedgerSaved fmpRestoreProps
  fmpStageFmpStepsRestoreBounds fmpStageFmpStepsRestorePosition
  fmpStageFmpStepsEntryLayout fmpStageFmpStepsEntryInitialization
  fmpStageFmpStepsRetCaller fmpStageFmpStepsRetExec
  fmpStageFmpStepsLedgerRestrict fmpStageFmpStepsRetSource
  fmpStageFmpStepsLive fmpStageOpFrame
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

Theorem fmp_restore_saved_lower[local]:
  !stk ts. fmp_saved_rel C' sm fmp0 raw0 stk ts ==>
  fmp0 <= fmp_frame_lo fmp0 ts
Proof
  Induct >> Cases_on `ts` >> simp[fmp_saved_rel_def, fmp_frame_lo_def] >>
  PairCases_on `h` >> simp[fmp_saved_rel_def, fmp_frame_lo_def] >>
  rpt strip_tac >> first_x_assum drule >>
  gvs[fmp_frame_rel_def] >> decide_tac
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

Theorem fmp_dalloca_retained_marks_fresh[local]:
  wf_function fn /\ ssa_form fn /\ all_reachable fn /\
  fmp_reclaim_states infos fn = SOME states /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode = DALLOCA /\
  (EL k bb.bb_instructions).inst_outputs = [out] /\
  df_at NONE states bb.bb_label k = SOME st /\
  MAP (\r. r.fr_mark) regions = SND (fmp_pop_at infos fn live env
    (bb.bb_label,k) (EL k bb.bb_instructions) st) /\
  EVERY (\v. ~MEM v (fn_ir_vars fn)) fresh ==>
  EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions)) (fresh ++ [out])
Proof
  strip_tac >>
  drule_all fmp_stage_out_not_kept >> strip_tac >>
  drule_all fmp_reclaim_states_stack >> strip_tac >>
  `EVERY (\v. v <> out) st.frs_stack` by (fs[EVERY_MEM] >> metis_tac[]) >>
  drule fmp_pop_at_every >> strip_tac >>
  `EVERY (fmp_dalloca_output fn) (SND (fmp_pop_at infos fn live env
    (bb.bb_label,k) (EL k bb.bb_instructions) st))` by
    (irule (cj 2 fmp_pop_at_every) >> simp[]) >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  `fmp_dalloca_output fn v` by metis_tac[] >>
  gvs[fmp_dalloca_output_def, fn_ir_vars_member, venomInstTheory.fn_insts_def,
      fn_insts_blocks_MEM, MEM_FLAT, MEM_MAP] >> metis_tac[]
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
  `(fn_is_context_entry ctx fn ==>
     ?labels. fmp_entry_root_blocks infos fn = SOME labels /\ labels <> [])` by
    (strip_tac >> drule fmpStageControlLayoutTheory.fmp_control_rewrite >>
     disch_then (qspec_then `info` mp_tac) >> simp[] >> strip_tac >>
     qexists `labels` >> simp[] >>
     qpat_x_assum `fmp_entry_root_blocks _ _ = _` mp_tac >>
     Cases_on `fn.fn_blocks` >> simp[fmp_entry_root_blocks_def] >> rw[] >> gvs[]) >>
  `fmp_stage_roots infos ctx fn <> []` by
    (Cases_on `fn_is_context_entry ctx fn` >> gvs[fmp_stage_roots_def]) >>
  qpat_x_assum `case fmp_stage_roots _ _ _ of [] => _ | _ => _` mp_tac >>
  Cases_on `fmp_stage_roots infos ctx fn` >- fs[] >> simp[] >> strip_tac >>
  `df_at NONE states bb.bb_label s.vs_inst_idx = SOME st` by metis_tac[] >>
  drule_all fmp_restore_planned_target >> strip_tac >>
  qabbrev_tac `point = (bb.bb_label,s.vs_inst_idx)` >>
  qabbrev_tac `pop = fmp_pop_at infos fn (liveness_analyze fn) env point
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
     `?labels. fmp_entry_root_blocks infos fn = SOME labels` by metis_tac[] >>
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
  `fmp_env_rel sm' fn (live_vars_at (liveness_analyze fn) t.vs_current_bb s.vs_inst_idx)
     G tn.t_var s t` by
    (irule (PURE_REWRITE_RULE [pairTheory.FST, pairTheory.SND]
       (Q.INST [`p` |-> `(t.vs_current_bb,s.vs_inst_idx)`] fmp_restore_cut_env)) >>
     qexistsl [`eb`,`elo`,`env`,`fmp0`,`infos`,`EL s.vs_inst_idx bb.bb_instructions`,
               `pop1`,`ks`,`lo`,`pop0`,`ps`,`s.vs_fmp`,`raw0`,`sm`,`st`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     gvs[Abbr `point`]) >>
  `fmp_env_rel sm' fn (live_vars_at (liveness_analyze fn) t.vs_current_bb s.vs_inst_idx)
     G tn.t_var s t1` by
    (simp[NoAsms, Abbr `t1`] >> irule fmp_restore_env_update_dead >>
     simp[] >> metis_tac[fmp_stage_runner_not_live]) >>
  `~MEM runner (MAP (\r. r.fr_mark) (ps ++ ks))` by
    (drule_all fmp_stage_witness_pin >> strip_tac >>
     drule_all fmpStepAnalysisTheory.fmp_reclaim_states_stack >> strip_tac >>
     gvs[EVERY_MEM, fmpStepStackTheory.fmp_dalloca_output_def] >> metis_tac[]) >>
  `fmp_ledger_ok (fn_insts fn) env t cut ks` by
    (drule_all fmpLedgerPropsTheory.fmp_ledger_split >> simp[Abbr `cut`]) >>
  `fmp_ledger_ok (fn_insts fn) env (update_var runner (n2w cut) t) cut ks` by
    (irule fmpLedgerPropsTheory.fmp_ledger_update_fresh >> fs[MEM_MAP]) >>
  `fmp_ledger_ok (fn_insts fn) env t1 cut ks` by
    (simp[NoAsms, Abbr `t1`] >> irule fmpLedgerPropsTheory.fmp_ledger_frame >>
     goal_assum (drule_at Any) >> simp[lookup_var_def]) >>
  `!base. fmp_sites_ok sm base raw0 lo s.vs_fmp ==> fmp_sites_ok sm' base raw0 cut s.vs_fmp` by
    (rpt strip_tac >> drule_all fmp_restore_cut_sites >> simp[Abbr `cut`]) >>
  `fmp_frame_covers sm' env eb cut G` by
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
    (strip_tac >> irule fmpLowerSequenceExecTheory.fmp_restore_frontier >> conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `lo` >> conj_tac >- first_assum ACCEPT_TAC >>
     qpat_x_assum `if ~fn_is_context_entry ctx fn then _ else _` mp_tac >> simp[]) >>
  qpat_x_assum `Abbrev (ps = TAKE _ _)` kall_tac >>
  qpat_x_assum `Abbrev (ks = DROP _ _)` kall_tac >>
  `fn_is_context_entry ctx fn ==>
    ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0 s.vs_current_bb seed /\
           seed <= cut /\ fmp_frontier_rel seed raw0 cut s.vs_fmp /\
           EVERY (\r. seed <= r.fr_lo) ks` by
    (strip_tac >> qpat_x_assum `fn_is_context_entry ctx fn ==> ?seed. _` drule >>
     strip_tac >> qexists_tac `seed` >>
     qpat_x_assum `EVERY (\r. seed <= r.fr_lo) regions` mp_tac >>
     simp[EVERY_APPEND] >> strip_tac >>
     `seed <= cut` by
       (simp[NoAsms, Abbr `cut`] >>
        qpat_assum `EVERY (\r. seed <= r.fr_lo) ps`
          (mp_tac o Q.SPEC `LAST ps` o REWRITE_RULE [EVERY_MEM]) >> simp[LAST_MEM]) >>
     simp[] >> irule fmpLowerSequenceExecTheory.fmp_restore_frontier >> simp[] >>
     qexists_tac `lo` >> simp[]) >>
  `fmp_frame_rel sm' fmp0 raw0 eb elo cut T fn fn' PG G tn.t_var s t1` by
    (irule fmp_restore_postroot_frame >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
     >- (qexists_tac `lo` >> first_assum ACCEPT_TAC)
     >- simp[]
     >- (qexistsl [`ctx`, `env`, `infos`, `bb.bb_instructions`, `ks`,
                   `fmp_stage_plan infos ctx fn`, `rl`, `rp`, `runner`, `st`, `states`, `t`] >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
         TRY (simp[EVERY_APPEND] >> NO_TAC) >>
         TRY (simp[NoAsms, Abbr `t1`] >> NO_TAC) >>
         TRY (qpat_x_assum `EVERY (\r. elo <= r.fr_lo) (ps ++ ks)` mp_tac >>
              simp[EVERY_APPEND] >> NO_TAC)
         >- (qpat_x_assum `fmp_pop_at _ _ _ _ point _ _ = _` mp_tac >>
             simp[Abbr `point`] >> disch_then SUBST1_TAC >> simp[])
         >> strip_tac >> qpat_x_assum `fn_is_context_entry ctx fn ==> ?seed. _` drule >>
            strip_tac >> qexists_tac `seed` >> simp[])
     >> qpat_assum `s.vs_current_bb = t.vs_current_bb` SUBST1_TAC >>
        first_assum ACCEPT_TAC) >>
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
                qexists_tac `old_seed` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
                irule fmpLowerSequenceExecTheory.fmp_restore_frontier >>
                conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `lo` >>
                conj_tac >> first_assum ACCEPT_TAC) >>
            (* The active seed can replace an older lock above the cut. *)
            qpat_assum `fn_is_context_entry ctx fn ==> ?seed. _` drule >> strip_tac >>
            `fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
              (`fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx =
                fmp_stage_entry_phase ei ec fn s.vs_current_bb s.vs_inst_idx` suffices_by
                 (disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
               irule fmp_stage_entry_phase_agrees >> simp[] >> metis_tac[]) >>
            qexists_tac `SOME seed` >> simp[NoAsms] >> rpt conj_tac
            >- (qexistsl [`fn'`,`infos`,`ctx`,`runner`] >>
                qpat_assum `fmp_stage_entry_phase infos ctx fn _ _ = FmpAfterUse`
                  (fn th => simp[NoAsms, th]) >>
                rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
                qexists_tac `seed` >> simp[NoAsms] >> conj_tac >> first_assum ACCEPT_TAC)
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
  `?target. lookup_block t.vs_current_bb fn'.fn_blocks = SOME target /\
     t.vs_inst_idx <= LENGTH target.bb_instructions` by
    (`MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
       metis_tac[venomExecProofsTheory.lookup_block_MEM,
                 venomExecProofsTheory.lookup_block_label] >>
     `!labels (pos:string -> num) lbl.
        ALOOKUP (MAP (\l. (l,pos l)) labels) lbl =
        if MEM lbl labels then SOME (pos lbl) else NONE` by
       (rpt gen_tac >> Cases_on `MEM lbl labels` >>
        simp[alistTheory.ALOOKUP_TABULATE, alistTheory.ALOOKUP_NONE, MAP_MAP_o, combinTheory.o_DEF]) >>
     drule_all fmp_restore_active_bound >> strip_tac >>
     qpat_x_assum `s.vs_current_bb = t.vs_current_bb` SUBST_ALL_TAC >>
     Cases_on `fmp_stage_root infos ctx fn`
     >- (qexists `bb'` >> fs[fmp_stage_root_at_def, fmp_stage_roots_def,
                              alistTheory.ALOOKUP_def] >> decide_tac) >>
     rename1 `fmp_stage_root infos ctx fn = SOME p` >> PairCases_on `p` >>
     reverse (Cases_on `fn_is_context_entry ctx fn`)
     >- (qexists `bb'` >> fs[fmp_stage_root_at_def, fmp_stage_roots_def,
                              alistTheory.ALOOKUP_def] >>
         Cases_on `t.vs_current_bb = p0` >> gvs[fmp_stage_tidx_def] >> decide_tac) >>
     Cases_on `fmp_entry_root_blocks infos fn`
     >- (qexists `bb'` >> fs[fmp_stage_root_at_def, fmp_stage_roots_def,
                              alistTheory.ALOOKUP_def] >>
         gvs[fmp_stage_tidx_def] >>
         Cases_on `t.vs_current_bb = p0` >> fs[] >>
         Cases_on `p1 <= s.vs_inst_idx` >> fs[] >> decide_tac) >>
     rename1 `fmp_entry_root_blocks infos fn = SOME labels` >>
     Cases_on `MEM t.vs_current_bb labels`
     >- (Cases_on `t.vs_current_bb = p0`
         >- (qexists `bb'` >> fs[fmp_stage_root_at_def, fmp_stage_roots_def] >> decide_tac) >>
         `fn_entry_label fn = SOME p0 /\
          ?info. FLOOKUP infos fn.fn_name = SOME info /\
                 (info.fi_needs_fmp \/ info.fi_publishes_fmp)` by
           (qpat_assum `fmp_stage_root _ _ _ = SOME _` mp_tac >>
            Cases_on `FLOOKUP infos fn.fn_name` >>
            Cases_on `fn.fn_blocks` >> Cases_on `split_fmp_entry fn` >>
            gvs[fmp_stage_root_def, fn_entry_label_def, entry_block_def] >>
            rename1 `split_fmp_entry fn = SOME layout` >> Cases_on `layout` >> gvs[] >>
            metis_tac[]) >>
         `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
             bb.bb_label = rl ==> rp <= s.vs_inst_idx` by simp[] >>
         drule fmp_restore_postroot_bound >>
         disch_then (qspecl_then [`s.vs_inst_idx`, `bb`] mp_tac) >>
         (impl_tac >- (simp[] >> metis_tac[])) >>
         disch_then (qx_choose_then `target` strip_assume_tac) >>
         qpat_x_assum `bb.bb_label = t.vs_current_bb` SUBST_ALL_TAC >>
         qexists `target` >>
         qpat_x_assum `fmp_stage_tidx _ (if _ then _ else _) _ _ _ < LENGTH target.bb_instructions` mp_tac >>
         `p0 <> t.vs_current_bb` by metis_tac[] >>
         simp[fmp_stage_root_at_def, fmp_stage_roots_def] >> decide_tac) >>
     qexists `bb'` >> fs[fmp_stage_root_at_def, fmp_stage_roots_def] >> decide_tac) >>
  irule fmp_restore_target_run_zero >> qexistsl [`target`, `fn'`] >> simp[]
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

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule_all fmp_dalloca_execution >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  `all_reachable fn` by fs[make_ssa_input_ok_def] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   inst = EL s.vs_inst_idx bb.bb_instructions` by
    (fs[contextCodegenRelTheory.active_inst_def] >>
     imp_res_tac venomExecProofsTheory.wf_lookup_block >> gvs[]) >>
  `EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions))
    ([plus31;mask;aligned;runner] ++ [out])` by
    (irule fmp_dalloca_retained_marks_fresh >> metis_tac[]) >>
  `fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
   fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
    (fmp_frame_lo fmp0 ts) lo T fn fn' PG G tn.t_var s t` by
    fs[fmp_stage_rel_def] >>
  `raw0 <= w2n s.vs_fmp /\ fmp0 <= lo` by
    (fs[fmp_frame_rel_def, fmpLowerSequenceExecTheory.fmp_frontier_rel_def]) >>
  qabbrev_tac `sm1 = if z=0 then sm else
    sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))` >>
  `fmp_frame_rel sm1 fmp0 raw0 (fmp_frame_base raw0 stk)
    (fmp_frame_lo fmp0 ts) (lo+z) F fn fn' PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1` by
    (drule fmp_dalloca_frame >> disch_then irule >>
     rpt conj_tac >> rpt (goal_assum (drule_at Any)) >>
     gvs[Abbr `sm1`] >> metis_tac[]) >>
  `fmp_saved_rel C' sm1 fmp0 raw0 stk ts` by
    (simp[Abbr `sm1`] >> irule fmp_dalloca_saved >> metis_tac[]) >>
  `fmp_sites_ok sm1 fmp0 raw0 (lo+z) s1.vs_fmp /\
   ld_memory_agree (fmp_ld_sites sm1) eom
    (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory /\
   ld_shared_agree D s1.vs_call_ctx.cc_address (step_taint inst s s1 tn)
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 /\
   s1.vs_returndata = t1.vs_returndata /\ s1.vs_halted = t1.vs_halted` by
    (drule fmp_dalloca_shared >> disch_then irule >>
     rpt conj_tac >> rpt (goal_assum (drule_at Any)) >>
     gvs[Abbr `sm1`] >> metis_tac[]) >>
  `w2n s1.vs_fmp = w2n s.vs_fmp + z` by
    simp[update_var_def, w2n_n2w] >>
  `w2n s1.vs_fmp - w2n s.vs_fmp = z /\
   ((w2n s1.vs_fmp = w2n s.vs_fmp) <=> (z=0))` by decide_tac >>
  qexistsl [`s1`,`t1`] >>
  pure_asm_rewrite_tac[] >>
  fs[fmp_stage_rel_def, Abbr `sm1`, update_var_def] >> gvs[]
QED
*)
Theorem fmp_stage_dalloca_step:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?s1 t1.
    r = OK s1 /\ (!k'. fmp_target_run k' C' fn.fn_name t 4 t1) /\
    fmp_stage_rel D C'
      (if w2n s1.vs_fmp = w2n s.vs_fmp then sm
       else sm |+ ((w2n s.vs_fmp, w2n s1.vs_fmp - w2n s.vs_fmp),
                  (lo, inst.inst_id)))
      fmp0 raw0 eom F stk PG (step_prov PG G inst s1)
      (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (lo + (w2n s1.vs_fmp - w2n s.vs_fmp)) t1 ts
Proof
  strip_tac >> drule_all fmp_dalloca_execution >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  `all_reachable fn` by fs[make_ssa_input_ok_def] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   inst = EL s.vs_inst_idx bb.bb_instructions` by
    (fs[contextCodegenRelTheory.active_inst_def] >>
     imp_res_tac venomExecProofsTheory.wf_lookup_block >> gvs[]) >>
  `EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions))
    ([plus31;mask;aligned;runner] ++ [out])` by
    (irule fmp_dalloca_retained_marks_fresh >> metis_tac[]) >>
  `fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
   fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
    (fmp_frame_lo fmp0 ts) lo T fn fn' PG G tn.t_var s t` by
    fs[fmp_stage_rel_def] >>
  `raw0 <= w2n s.vs_fmp` by
    (drule_all fmp_source_memory >> strip_tac >>
     qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def]) >> gvs[]) >>
  `!frames saved top.
       fmp_saved_rel C' sm fmp0 raw0 frames saved /\
       fmp_frame_lo fmp0 saved <= top ==> fmp0 <= top` by
    (Induct >- (Cases_on `saved` >> simp[fmp_saved_rel_def, fmp_frame_lo_def]) >>
     Cases_on `saved` >> simp[fmp_saved_rel_def] >>
     rename1 `fmp_saved_rel _ _ _ _ _ (pair::saved)` >>
     PairCases_on `pair` >>
     simp[fmp_saved_rel_def, fmp_frame_lo_def] >>
     rpt strip_tac >>
     `fmp_frame_lo fmp0 saved <= pair1` by
       (qpat_assum `fmp_frame_rel _ _ _ _ _ pair1 _ _ _ _ _ _ _ _`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def]) >> fs[]) >>
     qpat_assum `!saved top. fmp_saved_rel _ _ _ _ frames saved /\ _ ==> _`
       (qspecl_then [`saved`, `pair1`] mp_tac) >> simp[] >> decide_tac) >>
  `fmp0 <= lo` by
    (first_x_assum irule >> qexistsl [`stk`, `ts`] >>
     fs[fmp_stage_rel_def] >>
     qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def]) >> gvs[]) >>
  qabbrev_tac `sm1 = if z=0 then sm else
    sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))` >>
  `fmp_frame_rel sm1 fmp0 raw0 (fmp_frame_base raw0 stk)
    (fmp_frame_lo fmp0 ts) (lo+z) F fn fn' PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1` by
    (drule fmp_dalloca_frame >> disch_then irule >>
     rpt conj_tac >> rpt (goal_assum (drule_at Any)) >>
     gvs[Abbr `sm1`] >> metis_tac[]) >>
  `fmp_saved_rel C' sm1 fmp0 raw0 stk ts` by
    (simp[Abbr `sm1`] >> irule fmp_dalloca_saved >> metis_tac[]) >>
  `fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name` by
    (drule_all fmp_stage_witness_pin >> simp[]) >>
  `?names. callee_first names C.ctx_functions` by
    (fs[fmp_stage_ctx_def, o1_inv_def] >> metis_tac[]) >>
  `EVERY wf_function C.ctx_functions` by
    (fs[fmp_stage_ctx_def, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `!parent ivk ps nm ops child' sig.
      MEM parent C.ctx_functions /\ active_inst parent ivk ps /\
      ivk.inst_opcode = INVOKE /\ decode_invoke ivk = SOME (nm,ops) /\
      lookup_function nm C'.ctx_functions = SOME child' /\
      child'.fn_fmp_signature = SOME sig /\ sig.fms_has_fmp_param ==>
      ?parent' pi pc pr.
        lookup_function parent.fn_name C'.ctx_functions = SOME parent' /\
        fmp_stage_lowered pi pc pr parent parent' /\
        (C.ctx_entry = SOME parent.fn_name ==>
          fn_is_context_entry pc parent /\
          fmp_stage_entry_phase pi pc parent ps.vs_current_bb ps.vs_inst_idx =
            FmpAfterUse) /\
        (C.ctx_entry <> SOME parent.fn_name ==>
          ?sig'. parent'.fn_fmp_signature = SOME sig' /\ sig'.fms_has_fmp_param)` by
    (rpt strip_tac >>
     `wf_function parent /\ all_reachable parent /\ parent.fn_fmp_signature = NONE` by
       (fs[fmp_stage_ctx_def, o1_ctx_shape_def, o1_fn_shape_def, o1_inv_def,
           o1_static_inv_def, fmp_free_ctx_def, make_ssa_input_ok_def, EVERY_MEM] >>
        metis_tac[]) >>
     `lookup_function parent.fn_name C.ctx_functions = SOME parent` by
       (irule venomInstPropsTheory.lookup_function_self >>
        gvs[fmp_stage_ctx_def, o1_ctx_shape_def, venomWfTheory.ctx_wf_def,
            venomWfTheory.ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
     drule_all fmp_call_actual_witness >> strip_tac >>
     rename1 `analyze_fmp_context observed.cu_context = SOME pis` >>
     rename1 `fmp_stage_lowered pis observed.cu_context (FST (fresh_ir_var sp))
       parent parent'` >>
     `MEM nm (fn_invoke_targets parent)` by
       metis_tac[lowerDloadLiveAllocationTheory.active_invoke_target] >>
     drule_all fmp_call_walk_signature >> strip_tac >>
     `FLOOKUP pis nm = SOME (fmp_info_of_signature sig)` by
       (rename1 `lookup_function nm observed.cu_context.ctx_functions = SOME seen` >>
        `MEM seen observed.cu_context.ctx_functions /\ seen.fn_name = nm` by
          metis_tac[lookup_function_MEM, ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
        `seen.fn_fmp_signature = SOME sig` by metis_tac[] >>
        drule_all fmpAnalysisPropsTheory.analyze_fmp_context_sealed_lookup >> simp[]) >>
     qpat_assum `active_inst parent ivk ps`
       (strip_assume_tac o PURE_REWRITE_RULE [contextCodegenRelTheory.active_inst_def]) >>
     rename1 `MEM call_bb parent.fn_blocks` >>
     `lookup_block ps.vs_current_bb parent.fn_blocks = SOME call_bb` by
       (irule venomExecProofsTheory.MEM_lookup_block >>
        fs[venomWfTheory.wf_function_def, fn_labels_def]) >>
     `MEM ps.vs_current_bb (cfg_analyze parent).cfg_dfs_pre` by
       (irule makeSsaCurrentLiveTransportTheory.current_all_labels_dfs_pre >>
        simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     `fmp_callee_info pis ivk = SOME (fmp_info_of_signature sig)` by
       fs[fmpReclaimDefsTheory.fmp_callee_info_def, fmpAnalysisDefsTheory.fmp_invoke_target_def, decode_invoke_def, AllCaseEqs()] >>
     `MEM call_bb (fmp_entry_touch_blocks pis parent)` by
       (simp[fmpEntryRootPhaseTheory.fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
        qexists_tac `ivk` >> simp[fmpAnalysisDefsTheory.fmp_info_of_signature_def] >> metis_tac[EL_MEM]) >>
     `IS_SOME (fmp_stage_root pis observed.cu_context parent)` by
       (drule_all fmp_stage_root_iff_touch >> metis_tac[MEM]) >>
     qexistsl [`parent'`, `pis`, `observed.cu_context`,
               `FST (fresh_ir_var sp)`] >>
     gvs[fmpWfDefsTheory.fn_is_context_entry_def] >>
     conj_tac
     >- (strip_tac >>
         qpat_assum `IS_SOME (fmp_stage_root pis observed.cu_context parent)`
           (strip_assume_tac o PURE_REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
         rename1 `fmp_stage_root pis observed.cu_context parent = SOME root` >>
         PairCases_on `root` >>
         `fn_is_context_entry observed.cu_context parent` by simp[fmpWfDefsTheory.fn_is_context_entry_def] >>
         `~MEM (EL ps.vs_inst_idx call_bb.bb_instructions).inst_opcode
             [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
         drule_all (Q.INST [`infos` |-> `pis`, `ctx` |-> `observed.cu_context`]
                     fmpStageFmpStepsInvokePositionTheory.fmp_stage_entry_touch_locked) >>
         simp[]) >>
     strip_tac >>
     `~fn_is_context_entry observed.cu_context parent` by simp[fmpWfDefsTheory.fn_is_context_entry_def] >>
     drule_all fmp_call_lowered_signature_root >> metis_tac[]) >>
  `!frames child cs P Q U j st child' sig.
      frame_reachable vs C frames P Q U child j st /\
      matched_prefix_stack vs C frames child cs /\ frames <> [] /\
      lookup_function child.fn_name C'.ctx_functions = SOME child' /\
      child'.fn_fmp_signature = SOME sig /\ sig.fms_has_fmp_param ==>
      ?entry' ei ec er.
        lookup_function (LAST frames).cf_fn.fn_name C'.ctx_functions = SOME entry' /\
        fmp_stage_lowered ei ec er (LAST frames).cf_fn entry' /\
        fn_is_context_entry ec (LAST frames).cf_fn /\
        fmp_stage_entry_phase ei ec (LAST frames).cf_fn
          (LAST frames).cf_state.vs_current_bb (LAST frames).cf_state.vs_inst_idx =
          FmpAfterUse` by
    (Induct >- simp[] >>
     gen_tac >>
     rename1 `_ (caller::frames)` >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `matched_prefix_stack _ _ (_::_) _ _`
       (strip_assume_tac o REWRITE_RULE [frameRawProjectionTheory.matched_prefix_stack_def]) >>
     `nm = child.fn_name` by metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
     `?tn0. frame_reachable vs C frames caller.cf_params caller.cf_prov tn0
         caller.cf_fn caller.cf_inst caller.cf_state /\ MEM caller.cf_fn C.ctx_functions` by
       (qpat_assum `frame_reachable _ _ (caller::frames) _ _ _ _ _ _`
          (mp_then Any mp_tac fmp_stage_saved_source) >>
        disch_then (qspecl_then [`[]`, `caller`, `frames`] mp_tac) >>
        simp[] >> metis_tac[frameAllocationOwnershipTheory.frame_reachable_functions_member]) >>
     qpat_assum `!parent ivk ps nm ops child' sig. _`
       (qspecl_then [`caller.cf_fn`, `caller.cf_inst`, `caller.cf_state`,
                    `nm`, `ops`, `child'`, `sig`] mp_tac) >>
     simp[] >> strip_tac >>
     Cases_on `frames` >> fs[LAST_DEF]
     >- (drule frame_reachable_entry_frame >> simp[] >> strip_tac >>
         `C.ctx_entry = SOME caller.cf_fn.fn_name` by
           metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
         metis_tac[]) >>
     `C.ctx_entry <> SOME caller.cf_fn.fn_name` by
       (qpat_assum `matched_prefix_stack _ _ (_::_) caller.cf_fn _`
          (strip_assume_tac o REWRITE_RULE [frameRawProjectionTheory.matched_prefix_stack_def]) >>
        `?tn1. frame_reachable vs C t' h.cf_params h.cf_prov tn1 h.cf_fn h.cf_inst h.cf_state` by
          (qpat_assum `frame_reachable _ _ (h::t') _ _ _ _ _ _` (mp_then Any mp_tac fmp_stage_saved_source) >>
           disch_then (qspecl_then [`[]`, `h`, `t'`] mp_tac) >> simp[] >> metis_tac[]) >>
        metis_tac[fmpStageRunnerFactsTheory.fmp_invoke_not_entry,
          ctxLookupAgreeHelpersTheory.lookup_function_selected_name]) >>
     metis_tac[]) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qpat_assum `fmp_locked_floor _ _ _ _ _ _ _ _ floor`
    (mp_tac o REWRITE_RULE [fmp_locked_floor_def]) >>
  disch_then (qx_choosel_then [`entry`, `src`, `elo`, `entry'`, `infos'`, `ctx'`, `er'`]
               strip_assume_tac) >>
  `fmp_stage_entry_phase infos' ctx' entry src.vs_current_bb src.vs_inst_idx =
      FmpAfterUse` by
    (Cases_on `stk = []`
     >- (`entry = fn /\ src = s` by
           (drule fmp_entry_snapshot_source >> simp[]) >>
         qpat_x_assum `entry = fn` SUBST_ALL_TAC >>
         qpat_x_assum `src = s` SUBST_ALL_TAC >>
         `entry' = fn'` by metis_tac[optionTheory.SOME_11] >>
         qpat_x_assum `entry' = fn'` SUBST_ALL_TAC >>
         `fn_inst_ids_distinct fn'` by
           (`lookup_function fn.fn_name C.ctx_functions = SOME fn` by
              (irule venomInstPropsTheory.lookup_function_self >>
               fs[fmp_stage_ctx_def, o1_ctx_shape_def, venomWfTheory.ctx_wf_def,
                  venomWfTheory.ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
            metis_tac[fmp_call_target_wf, venomWfTheory.wf_function_def]) >>
         `fn_is_context_entry ctx fn` by
           (drule frame_reachable_entry_frame >> simp[] >>
            metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name]) >>
         `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
           (irule makeSsaCurrentLiveTransportTheory.current_all_labels_dfs_pre >>
            simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
         `MEM bb (fmp_entry_touch_blocks infos fn)` by
           (simp[fmpEntryRootPhaseTheory.fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
            qexists_tac `inst` >> simp[fmpAnalysisDefsTheory.fmp_opcode_needs_fmp_def] >>
            metis_tac[EL_MEM]) >>
         `fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
           (`~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
                 [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by
              (qpat_assum `inst = EL _ _` (SUBST1_TAC o SYM) >> simp[]) >>
            drule_all (Q.INST [`infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`]
                        fmpStageFmpStepsInvokePositionTheory.fmp_stage_entry_touch_locked) >>
            simp[]) >>
         metis_tac[fmp_stage_entry_phase_agrees]) >>
     `?cs. matched_prefix_stack vs C stk fn cs` by
       (drule frameRawProjectionTheory.frame_reachable_prefix_stack >>
        disch_then drule >> metis_tac[]) >>
     `~fn_is_context_entry ctx fn` by
       (Cases_on `stk` >> fs[] >>
        qpat_assum `matched_prefix_stack _ _ (_::_) _ _`
          (strip_assume_tac o REWRITE_RULE [frameRawProjectionTheory.matched_prefix_stack_def]) >>
        `?tn1. frame_reachable vs C t' h.cf_params h.cf_prov tn1 h.cf_fn h.cf_inst h.cf_state` by
          (qpat_assum `frame_reachable _ _ (h::t') _ _ _ fn _ _`
             (mp_then Any mp_tac fmp_stage_saved_source) >>
           disch_then (qspecl_then [`[]`, `h`, `t'`] mp_tac) >>
           simp[] >> metis_tac[]) >>
        `nm = fn.fn_name` by metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
        `C.ctx_entry <> SOME nm` by
          (drule_all fmpStageRunnerFactsTheory.fmp_invoke_not_entry >> simp[]) >>
        metis_tac[]) >>
     `?sig. fn'.fn_fmp_signature = SOME sig /\ sig.fms_has_fmp_param` by
       (drule_all fmp_call_lowered_signature_root >> simp[]) >>
     `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` by metis_tac[] >>
     qpat_assum `!frames child cs P Q U j st child' sig. _`
       (qspecl_then [`stk`,`fn`,`cs`,`PG`,`G`,`tn`,`inst`,`s`,`fn'`,`sig`] mp_tac) >>
     impl_tac >- metis_tac[] >>
     disch_then (qx_choosel_then [`observed_entry`, `ei`, `ec`, `er`] strip_assume_tac) >>
     `entry = (LAST stk).cf_fn /\ src = (LAST stk).cf_state` by
       (drule fmp_entry_snapshot_source >> simp[]) >>
     `?name. lookup_function name C.ctx_functions = SOME entry` by
       (drule frame_reachable_entry_frame >> simp[] >> metis_tac[]) >>
     `lookup_function entry.fn_name C.ctx_functions = SOME entry` by
       metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
     `wf_function entry /\ all_reachable entry /\ entry.fn_fmp_signature = NONE` by
       (`MEM entry C.ctx_functions` by metis_tac[lookup_function_MEM] >>
        fs[fmp_stage_ctx_def, o1_ctx_shape_def, o1_fn_shape_def, o1_inv_def,
           o1_static_inv_def, fmp_free_ctx_def, make_ssa_input_ok_def, EVERY_MEM] >>
        metis_tac[]) >>
     `fn_inst_ids_distinct entry'` by metis_tac[fmp_call_target_wf, venomWfTheory.wf_function_def] >>
     `observed_entry = entry'` by metis_tac[optionTheory.SOME_11] >>
     `fmp_stage_lowered ei ec er entry entry' /\ fn_is_context_entry ec entry /\
      fmp_stage_entry_phase ei ec entry src.vs_current_bb src.vs_inst_idx = FmpAfterUse` by
       gvs[] >>
     mp_tac
       (Q.INST [`infos` |-> `infos'`, `ctx` |-> `ctx'`, `runner` |-> `er'`,
                `infos2` |-> `ei`, `ctx2` |-> `ec`, `runner2` |-> `er`,
                `fn` |-> `entry`, `fn'` |-> `entry'`, `lbl` |-> `src.vs_current_bb`,
                `idx` |-> `src.vs_inst_idx`]
         fmp_stage_entry_phase_agrees) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `?seed. floor = SOME seed /\
     fmp_entry_floor_witness infos' ctx' er' entry entry' fmp0 src.vs_current_bb seed /\
     fmp_frontier_rel seed raw0 elo src.vs_fmp` by (fs[] >> metis_tac[]) >>
  `fmp_frame_lo fmp0 ts <= lo` by
    (qpat_assum `fmp_frame_rel _ _ _ _ _ _ T fn _ _ _ _ s t`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
     first_assum ACCEPT_TAC) >>
  `!frames saved top start_fn start_state ent snap_state bound.
       fmp_saved_rel C' sm fmp0 raw0 frames saved /\
       fmp_frame_lo fmp0 saved <= top /\
       fmp_entry_snapshot start_fn start_state top frames saved = SOME (ent,snap_state,bound) ==>
       bound <= top` by
    (Induct >- (Cases_on `saved` >> simp[fmp_saved_rel_def, fmp_entry_snapshot_def]) >>
     Cases_on `saved` >> simp[fmp_saved_rel_def] >>
     rename1 `fmp_saved_rel _ _ _ _ _ (pair::saved)` >>
     PairCases_on `pair` >>
     simp[fmp_saved_rel_def, fmp_frame_lo_def, fmp_entry_snapshot_def] >>
     rpt strip_tac >>
     rename1 `fmp_entry_snapshot caller.cf_fn caller.cf_state pair1 frames saved = _` >>
     `fmp_frame_lo fmp0 saved <= pair1` by
       (qpat_assum `fmp_frame_rel _ _ _ _ _ pair1 _ _ _ _ _ _ _ _`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
        simp[]) >>
     qpat_assum `!saved top start_fn start_state ent snap_state bound. fmp_saved_rel _ _ _ _ frames saved /\ _ ==> _`
       (qspecl_then [`saved`, `pair1`, `caller.cf_fn`, `caller.cf_state`,
                     `ent`, `snap_state`, `bound`] mp_tac) >>
     simp[] >> decide_tac) >>
  `seed <= lo` by metis_tac[fmpLowerSequenceExecTheory.fmp_frontier_rel_def, arithmeticTheory.LESS_EQ_TRANS] >>
  qabbrev_tac `snext = s1 with vs_inst_idx := SUC s.vs_inst_idx` >>
  `fmp_locked_floor C' fmp0 raw0 fn snext (lo+z) stk ts (SOME seed)` by
    (PURE_REWRITE_TAC [fmp_locked_floor_def] >>
     Cases_on `stk = []`
     >- (`ts = []` by (Cases_on `ts` >> fs[fmp_saved_rel_def]) >>
         `entry = fn /\ src = s /\ elo = lo` by fs[fmp_entry_snapshot_def] >>
         qpat_x_assum `entry = fn` SUBST_ALL_TAC >>
         qpat_x_assum `src = s` SUBST_ALL_TAC >>
         qpat_x_assum `elo = lo` SUBST_ALL_TAC >>
         `fmp_stage_entry_phase infos' ctx' fn s.vs_current_bb (SUC s.vs_inst_idx) =
             FmpAfterUse` by
           (qpat_assum `fmp_stage_entry_phase infos' ctx' fn _ _ = FmpAfterUse` mp_tac >>
            PURE_REWRITE_TAC [fmp_stage_entry_phase_def] >>
            Cases_on `fmp_stage_root_at infos' ctx' fn s.vs_current_bb` >- simp[] >>
            rename1 `fmp_stage_root_at infos' ctx' fn s.vs_current_bb = SOME root_pair` >>
            PairCases_on `root_pair` >>
            `root_pair1 <= s.vs_inst_idx ==> root_pair1 <= SUC s.vs_inst_idx` by decide_tac >>
            Cases_on `root_pair1 <= s.vs_inst_idx` >>
            Cases_on `root_pair1 <= SUC s.vs_inst_idx` >>
            Cases_on `MEM s.vs_current_bb (fmp_entry_after_use infos' fn)` >>
            fs[fmpEntryRootPhaseTheory.fmp_entry_phase_def]) >>
         `fmp_frontier_rel seed raw0 (lo+z) snext.vs_fmp` by
           (qpat_assum `fmp_frontier_rel seed raw0 lo s.vs_fmp`
              (strip_assume_tac o PURE_REWRITE_RULE [fmpLowerSequenceExecTheory.fmp_frontier_rel_def]) >>
            fs[Abbr `snext`, update_var_def, w2n_n2w,
               fmpLowerSequenceExecTheory.fmp_frontier_rel_def] >> decide_tac) >>
         qexistsl [`fn`, `snext`, `lo+z`, `entry'`, `infos'`, `ctx'`, `er'`] >>
         gvs[fmp_entry_snapshot_def, Abbr `snext`, update_var_def]) >>
     `fmp_entry_snapshot fn snext (lo+z) stk ts = SOME (entry,src,elo)` by
       (Cases_on `stk` >> Cases_on `ts` >> fs[fmp_saved_rel_def] >>
        rename1 `fmp_entry_snapshot _ _ _ (_::_) (pair::_) = _` >>
        PairCases_on `pair` >> fs[fmp_entry_snapshot_def]) >>
     qexistsl [`entry`, `src`, `elo`, `entry'`, `infos'`, `ctx'`, `er'`] >>
     gvs[]) >>
  `fmp_sites_ok sm seed raw0 lo s.vs_fmp` by (fs[] >> metis_tac[]) >>
  `snext.vs_fmp = n2w (w2n s.vs_fmp + z)` by
    simp[Abbr `snext`, update_var_def, arithmeticTheory.ADD_COMM] >>
  `w2n s.vs_fmp + z < dimword (:256)` by simp[arithmeticTheory.ADD_COMM] >>
  `fmp_sites_ok sm1 fmp0 raw0 (lo+z) snext.vs_fmp /\
   fmp_sites_ok sm1 seed raw0 (lo+z) snext.vs_fmp` by
    (qpat_assum `snext.vs_fmp = _` SUBST1_TAC >> conj_tac >>
     irule fmp_dalloca_sites >> simp[Abbr `sm1`] >> metis_tac[]) >>
  `w2n s1.vs_fmp = w2n s.vs_fmp + z` by
    simp[update_var_def, w2n_n2w, arithmeticTheory.ADD_COMM] >>
  `s1.vs_memory = s.vs_memory /\ t1.vs_memory = t.vs_memory` by simp[update_var_def] >>
  `ld_memory_agree (fmp_ld_sites sm1) (fmp_memory_ceiling eom (SOME seed))
     (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory` by
    (irule fmp_dalloca_memory >> simp[Abbr `sm1`] >> metis_tac[]) >>
  `ld_shared_agree D s1.vs_call_ctx.cc_address (step_taint inst s s1 tn)
     (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 /\
    s1.vs_returndata = t1.vs_returndata /\ s1.vs_halted = t1.vs_halted` by
    (irule fmp_dalloca_shared_fields >>
     simp[arithmeticTheory.ADD_COMM] >> metis_tac[]) >>
  `w2n s1.vs_fmp - w2n s.vs_fmp = z /\
   ((w2n s1.vs_fmp = w2n s.vs_fmp) <=> (z=0))` by decide_tac >>
  `(if w2n s1.vs_fmp = w2n s.vs_fmp then sm
    else sm |+ ((w2n s.vs_fmp,w2n s1.vs_fmp - w2n s.vs_fmp),(lo,inst.inst_id))) = sm1` by
    simp[Abbr `sm1`] >>
  qexistsl [`s1`, `t1`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `(if _ then sm else _) = sm1` SUBST1_TAC >>
  qpat_assum `w2n s1.vs_fmp - w2n s.vs_fmp = z` SUBST1_TAC >>
  qpat_assum `Abbrev (snext = _)`
    (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  PURE_REWRITE_TAC [fmp_stage_rel_def] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (qexists_tac `fn'` >> conj_tac >- first_assum ACCEPT_TAC >> asm_rewrite_tac[])
  >- first_assum ACCEPT_TAC
  >- (qexists_tac `SOME seed` >> gvs[Abbr `snext`]) >>
  gvs[Abbr `snext`]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  drule_all fmp_retpc_source_step >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  drule_all fmp_retpc_layout >> strip_tac >>
  `t.vs_inst_idx = s.vs_inst_idx` by
    (Cases_on `fn.fn_blocks` >- fs[split_fmp_entry_def] >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME h` by
       simp[lookup_block_def, FIND_thm] >>
     drule fmp_retpc_prefix_tidx >> gvs[] >> metis_tac[]) >>
  `fmp_stage_root infos ctx fn <> NONE ==>
     LENGTH users < LENGTH t.vs_params /\
     EL (LENGTH users) t.vs_params = n2w lo` by
    (strip_tac >> gvs[] >> fs[]) >>
  `wf_function fn /\ all_reachable fn` by
    fs[o1_fn_shape_def, make_ssa_input_ok_def] >>
  `retpc_var fn pc` by
    (simp[retpc_var_def] >> irule copy_phi_var_seed >>
     qexists_tac `inst` >> gvs[]) >>
  `fmp_stage_root infos ctx fn <> NONE ==> pc <> runner` by
    (strip_tac >> drule_all fmp_stage_witness_pin >> strip_tac >>
     gvs[] >> first_x_assum (qspec_then `inst` mp_tac) >> simp[]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      s.vs_current_bb
      (case lookup_block s.vs_current_bb fn.fn_blocks of
         SOME bb => bb.bb_instructions | NONE => []) (SUC s.vs_inst_idx) =
    t.vs_inst_idx + (if fmp_stage_root infos ctx fn = NONE then 1 else 2)` by
    (Cases_on `fn.fn_blocks` >- fs[split_fmp_entry_def] >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME h` by
       simp[lookup_block_def, FIND_thm] >>
     drule fmp_retpc_successor_tidx >> gvs[] >> metis_tac[]) >>
  mp_tac fmp_retpc_target_run >>
  (impl_tac >- gvs[]) >> strip_tac >>
  qexistsl_tac [`update_var pc s.vs_return_pc_token s`, `n`, `t1`] >>
  (conj_tac >- simp[] >>
   conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
   irule fmp_retpc_preserves >> gvs[] >>
   qexistsl_tac [`ctx`, `infos`, `runner`, `t`] >> gvs[] >> metis_tac[])
QED
*)
Theorem fmp_stage_retpc_step:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = RETPC_PARAM /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?s1 n t1.
    r = OK s1 /\ 1 <= n /\ n <= 2 /\
    (!k'. fmp_target_run k' C' fn.fn_name t n t1) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
      (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo t1 ts
Proof
  strip_tac >>
  drule_all fmp_retpc_source_step >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_retpc_source_facts >> strip_tac >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  drule_all fmp_retpc_layout >>
  disch_then (qx_choosel_then [`users`, `suffix`, `p`] (map_every assume_tac o CONJUNCTS)) >>
  `p = pc /\ idx = n2w (LENGTH users)` by
    (qpat_x_assum `inst.inst_outputs = [pc]` mp_tac >>
     qpat_x_assum `inst.inst_operands = [Lit idx]` mp_tac >> simp[]) >>
  `?entry rest. fn.fn_blocks = entry::rest /\
      s.vs_current_bb = entry.bb_label /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME entry` by
    (Cases_on `fn.fn_blocks` >- fs[split_fmp_entry_def] >>
     qexistsl [`h`, `t'`] >> fs[lookup_block_def, FIND_thm]) >>
  `!ii cc root.
     (root = NONE \/ root = SOME (s.vs_current_bb,SUC s.vs_inst_idx)) ==>
     fmp_stage_tidx (fmp_stage_plan ii cc fn) root
       s.vs_current_bb entry.bb_instructions s.vs_inst_idx = LENGTH users` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`root` |-> `root`, `n` |-> `LENGTH users`,
                     `infos` |-> `ii`, `ctx` |-> `cc`, `entry` |-> `entry`]
                    fmp_retpc_prefix_tidx) >> gvs[]) >>
  `fmp_stage_root_at infos ctx fn s.vs_current_bb = fmp_stage_root infos ctx fn` by
    (qpat_assum `_ = NONE \/ _` strip_assume_tac >>
     gvs[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def]) >>
  `t.vs_inst_idx = LENGTH users` by
    (qpat_x_assum `t.vs_inst_idx = _` mp_tac >> simp[] >> metis_tac[]) >>
  `lo = fmp_frame_lo fmp0 ts` by
    (qpat_x_assum `case fmp_stage_roots _ _ _ of [] => _ | _ => _` mp_tac >>
     qpat_assum `_ = NONE \/ _` strip_assume_tac >>
     simp[fmp_stage_roots_def, fmp_stage_before_root_def] >> metis_tac[]) >>
  `?ii cc rr. fmp_stage_lowered ii cc rr fn fn' /\
      ~fn_is_context_entry cc fn /\
      (fmp_stage_root ii cc fn = NONE \/
       fmp_stage_root ii cc fn = SOME (s.vs_current_bb,SUC s.vs_inst_idx) /\
       pc <> rr /\
       LENGTH s.vs_params = LENGTH users /\
       LENGTH users < LENGTH t.vs_params /\
       EL (LENGTH users) t.vs_params = n2w lo /\
       ?env states st.
         fmp_base_analyze (fn_insts fn) = SOME env /\
         fmp_reclaim_states ii fn = SOME states /\
         df_at NONE states s.vs_current_bb s.vs_inst_idx = SOME st /\
         fmp_frame_covers sm env (fmp_frame_base raw0 stk) lo G /\
         st.frs_stack = [])` by
    (qpat_assum `_ = NONE \/ _` strip_assume_tac
     >- (drule_all fmpStageOpBaseActualTheory.fmp_stage_actual_witness >> strip_tac >>
         `~fn_is_context_entry ctx0 fn` by metis_tac[] >>
         `fmp_stage_root infos0 ctx0 fn = NONE` by
           (`FILTER (\i. i.inst_opcode = INITIAL_FMP \/ i.inst_opcode = FMP_PARAM)
                     (fn_insts fn') = []` by
              (mp_tac fmpStageOpBaseRootTheory.fmp_stage_lowered_root_fingerprint >> simp[]) >>
            mp_tac (Q.INST [`infos` |-> `infos0`, `ctx` |-> `ctx0`, `runner` |-> `runner0`]
                     fmpStageOpBaseRootTheory.fmp_stage_lowered_root_fingerprint) >>
            Cases_on `fmp_stage_root infos0 ctx0 fn` >> simp[]) >>
         qexistsl [`infos0`, `ctx0`, `runner0`] >> simp[]) >>
     qexistsl [`infos`, `ctx`, `runner`] >> simp[] >>
     `pc <> runner` by
       (drule_all fmp_stage_witness_pin >> strip_tac >>
        first_x_assum (qspec_then `inst` mp_tac) >> simp[] >> metis_tac[]) >>
     qpat_x_assum `case fmp_stage_roots _ _ _ of [] => _ | _ => _` mp_tac >>
     simp[fmp_stage_roots_def, fmp_stage_before_root_def] >> metis_tac[]) >>
  `retpc_var fn pc` by
    (simp[retpc_var_def] >> irule copy_phi_var_seed >> qexists `inst` >> simp[]) >>
  `wf_function fn /\ all_reachable fn` by fs[o1_fn_shape_def, make_ssa_input_ok_def] >>
  mp_tac (Q.INST [`infos` |-> `ii`, `ctx` |-> `cc`, `runner` |-> `rr`]
                  fmp_retpc_target_run) >>
  (impl_tac >- (simp[] >> metis_tac[])) >> strip_tac >>
  qexistsl [`update_var pc s.vs_return_pc_token s`, `n`, `t1`] >>
  (conj_tac >- simp[]) >> (conj_tac >- first_assum ACCEPT_TAC) >>
  (conj_tac >- first_assum ACCEPT_TAC) >> (conj_tac >- first_assum ACCEPT_TAC) >>
  `fmp_stage_root_at ii cc fn s.vs_current_bb = fmp_stage_root ii cc fn` by
    (qpat_assum `fmp_stage_root ii cc fn = _` (fn th =>
       simp[th, fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def])) >>
  `fmp_stage_tidx (fmp_stage_plan ii cc fn) (fmp_stage_root ii cc fn)
       s.vs_current_bb entry.bb_instructions (SUC s.vs_inst_idx) =
       t.vs_inst_idx + (if fmp_stage_root ii cc fn = NONE then 1 else 2)` by
    (mp_tac (Q.INST [`root` |-> `fmp_stage_root ii cc fn`, `infos` |-> `ii`,
                     `ctx` |-> `cc`, `entry` |-> `entry`] fmp_retpc_successor_tidx) >> gvs[]) >>
  irule fmp_retpc_preserves >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (qexists `idx` >> first_assum ACCEPT_TAC >> NO_TAC) >>
  qexistsl [`cc`, `fmp_frame_base raw0 stk`, `fmp_frame_lo fmp0 ts`, `fn'`, `ii`,
            `entry.bb_instructions`, `pc`, `fmp_stage_plan ii cc fn`,
            `fmp_stage_root ii cc fn`, `rr`, `t`,
            `t.vs_inst_idx + (if fmp_stage_root ii cc fn = NONE then 1 else 2)`] >>
  qpat_x_assum `if fmp_stage_root ii cc fn = NONE then _ else _` mp_tac >>
  qpat_x_assum `fmp_stage_tidx (fmp_stage_plan ii cc fn) _ _ _ (SUC _) = _` mp_tac >>
  gvs[] >> rpt strip_tac >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  qpat_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _` drule >> simp[]
QED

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
  strip_tac >>
  drule_all fmp_entry_source_shape >> strip_tac >>
  drule_all fmpStageFmpStepsCallAbiTheory.fmp_call_actual_witness >> strip_tac >>
  `wf_function fn /\ first_block_no_preds fn` by
    (gvs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def, lookup_function_MEM]) >>
  `fn_is_context_entry observed.cu_context fn` by
    simp[fmpWfDefsTheory.fn_is_context_entry_def] >>
  `entry_fn_no_params fn'` by
    (irule fmp_lower_function_entry_no_params >>
     qexistsl_tac [`observed.cu_context`, `fn`, `sp`, `out.fpo_supply`] >>
     gvs[fmp_lower_function_def]) >>
  `max_live_eom C' = max_live_eom C` by
    (qpat_assum `fmp_stage_ctx _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_ctx_def]) >>
     irule ctx_pass_stage_max_live_eom >> goal_assum (drule_at Any) >>
     simp[fn_pass_static_layout_effect_def, fn_pass_tag_def]) >>
  qpat_x_assum `fmp_stage_ctx _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def]) >>
  `!l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom` by
    (qpat_x_assum `!entry out. C.ctx_entry = SOME entry /\ _ ==> _`
       (qspecl_then [`name`, `fn`] mp_tac) >>
     fs[] >> metis_tac[]) >>
  `s1 = vs' with <|vs_fmp := fmp; vs_initial_fmp := fmp;
                   vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` by
    gvs[] >>
  mp_tac (Q.INST [`s` |-> `s1`, `v` |-> `vs'`, `fmp` |-> `fmp`, `lbl` |-> `lbl`,
                  `ctx` |-> `observed.cu_context`, `infos` |-> `infos`,
                  `runner` |-> `FST (fresh_ir_var sp)`, `fn` |-> `fn`, `fn'` |-> `fn'`,
                  `C4` |-> `C'`, `D` |-> `D`, `eom` |-> `eom`]
    fmp_run_context_entry) >>
  impl_tac >- (gvs[] >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`bb`, `p`, `t`, `seed`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`p`, `t`, `seed`, `bb`, `fn'`] >> gvs[] >> metis_tac[]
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
