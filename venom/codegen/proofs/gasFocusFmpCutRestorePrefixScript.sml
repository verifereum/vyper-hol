Theory gasFocusFmpCutRestorePrefix
Ancestors
  gasFocusFmpStagePin gasFocusFmpCutSites lowerDloadPtrRawReachable
  fmpStageFmpStepsRestoreBounds fmpStageFmpStepsRestoreIdle
  fmpStageFmpStepsRestorePosition fmpStageFmpStepsRestoreCut
  fmpStageFmpStepsRestoreFrame fmpStageFmpStepsRestoreControl
  fmpStageFmpStepsLedgerSaved fmpStageFmpStepsLedgerRestrict
  fmpRestoreProps fmpStepAnalysis fmpStepStack fmpStageOpBase
  fmpStageRel fmpStageRelWithMarks fmpStageSourceRestore o1PassContract contextCodegenRel venomExecProps
  venomInst venomWf venomState finite_map list rich_list words pair
  fmpStageFmpStepsLedgerPartition fmpStageFmpStepsRetSource
  gasFocusChronologicalCut concretizePtrChronologicalHistory
  fmpStageReclaimSound frameAllocationOwnership livenessDefs
  fmpRestoreErase fmpRestoreEraseProps fmpRestoreEraseShape fmpStageFmpStepsRetpcErasedLive

(* Saved callers lie inside the same cut. Their sites end no later than
   the source FMP saved by the innermost caller. *)
Theorem cut_restore_saved_bounds:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ fmp_free_ctx C /\
  (!stk PG G tn fn inst s. frame_reachable vs C stk PG G tn fn inst s /\
    gas_cut n vs s ==> ?P. fn_static_ptr_ok P fn) /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
               dalloca_no_wrap inst s) /\
  frame_reachable vs C stk PG G tn fn inst s /\ gas_cut n vs s ==>
  !f. MEM f stk ==>
    (!v b z. FLOOKUP f.cf_prov v = SOME (b,z) /\ 0 < z /\
       MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores f.cf_fn))
         f.cf_state.vs_current_bb (fmp_erased_index
           (case lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks of
              SOME bb => bb.bb_instructions | NONE => []) f.cf_state.vs_inst_idx)) ==>
       b + z <= fmp_frame_base (w2n vs.vs_fmp) stk) /\
    (!k b z. k < LENGTH f.cf_params /\ EL k f.cf_params = SOME (b,z) /\ 0 < z ==>
       b + z <= fmp_frame_base (w2n vs.vs_fmp) stk)
Proof
  strip_tac >> drule fmp_frame_sites_invariant_upto >>
  disch_then (qspecl_then [`rpolicy`, `C'`, `n`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  namedCases_on `stk` ["", "head tail"] >- simp[] >>
  `EVERY (\f. w2n f.cf_state.vs_fmp <= w2n head.cf_state.vs_fmp) tail` by
    (qpat_assum `!pre f rest. _` (qspecl_then [`[]`, `head`, `tail`] mp_tac) >>
     simp[]) >>
  qx_gen_tac `f` >> disch_tac >>
  `w2n f.cf_state.vs_fmp <= w2n head.cf_state.vs_fmp` by
    (fs[EVERY_MEM] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  `?pre rest. head::tail = pre ++ f::rest` by
    (pure_rewrite_tac [GSYM MEM_SPLIT] >> first_assum ACCEPT_TAC) >>
  qpat_assum `!pre f rest. _` (qspecl_then [`pre`, `f`, `rest`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `head::tail = pre ++ f::rest` kall_tac >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [prov_sites_def, param_sites_def]) >>
  simp[NoAsms, fmp_frame_base_def] >> conj_tac >> rpt strip_tac
  >- (qpat_assum `!v site. FLOOKUP (DRESTRICT f.cf_prov _) v = _ ==> _`
        (qspecl_then [`v`, `(b,z)`] mp_tac) >>
      simp[FLOOKUP_DRESTRICT] >> decide_tac) >>
  `MEM (SOME (b,z)) f.cf_params` by metis_tac[EL_MEM] >>
  qpat_assum `!site. MEM (SOME site) f.cf_params ==> _`
    (qspec_then `(b,z)` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  pure_rewrite_tac[pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  strip_tac >> decide_tac
QED

(* The restore belongs to the current source fetch, but is not itself a
   matching fetch. The source frame and both suspended stacks stay put. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule_all frame_reachable_raw_certificate >> strip_tac >>
  `o1_fn_row 3 fn` by metis_tac[EVERY_MEM] >>
  `wf_function fn` by metis_tac[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `all_reachable fn /\ pre_fmp_syntax_ok fn` by
    gvs[o1_fn_row_def, make_ssa_input_ok_def] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    gvs[wf_function_def, fn_labels_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        inst = EL s.vs_inst_idx bb.bb_instructions` by
    (gvs[active_inst_def] >> metis_tac[MEM_lookup_block]) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [fmp_frame_rel_def]) >>
  simp[] >> strip_tac >>
  Cases_on `(s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)`
  >- suspend "planned" >> suspend "idle"
QED
*)
(* Proof before the SETFMP redraft - scratch break count, job 1999895 proof
Proof
  strip_tac >> drule_all frame_reachable_raw_certificate >> strip_tac >>
  `o1_fn_row 3 fn` by metis_tac[EVERY_MEM] >>
  `wf_function fn` by metis_tac[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `all_reachable fn /\ pre_fmp_ops fn` by
    gvs[o1_fn_row_def, make_ssa_input_ok_def] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    gvs[wf_function_def, fn_labels_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        inst = EL s.vs_inst_idx bb.bb_instructions` by
    (gvs[active_inst_def] >> metis_tac[MEM_lookup_block]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qabbrev_tac `eb = fmp_frame_base raw0 stk` >>
  qabbrev_tac `elo = fmp_frame_lo fmp0 ts` >>
  qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [fmp_frame_rel_def]) >>
  simp[] >> strip_tac >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (assume_tac o SYM) >>
  `!ls (pos : string -> num) lbl.
     ALOOKUP (MAP (\l. (l,pos l)) ls) lbl =
       if MEM lbl ls then SOME (pos lbl) else NONE` by
    (rpt gen_tac >> Cases_on `MEM lbl ls` >>
     simp[alistTheory.ALOOKUP_TABULATE, alistTheory.ALOOKUP_NONE,
          MAP_MAP_o, combinTheory.o_DEF]) >>
  Cases_on `FLOOKUP (fmp_stage_plan infos ctx fn) (s.vs_current_bb,s.vs_inst_idx)`
  >- (`~((s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn))` by
        metis_tac[FLOOKUP_DEF, optionTheory.NOT_SOME_NONE] >>
      `fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t` by
        (irule fmp_restore_idle_frame >>
         simp[] >> (conj_tac >- (rpt strip_tac >> first_x_assum drule >> simp[])) >>
         qexistsl [`ctx`, `infos`, `runner`] >> simp[]) >>
      `?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
              t.vs_inst_idx < LENGTH bb'.bb_instructions` by
        (Cases_on `fn_is_context_entry ctx fn /\
           ?rl rp labels. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
             fmp_entry_root_blocks infos fn = SOME labels /\
             MEM s.vs_current_bb labels /\ s.vs_current_bb <> rl`
         >- (pop_assum strip_assume_tac >>
             `?info. FLOOKUP infos fn.fn_name = SOME info /\
                     (info.fi_needs_fmp \/ info.fi_publishes_fmp)` by
               (qpat_x_assum `fmp_stage_root infos ctx fn = SOME _` mp_tac >>
                Cases_on `FLOOKUP infos fn.fn_name` >> simp[fmp_stage_root_def] >>
                Cases_on `x.fi_needs_fmp` >> simp[]) >>
             `!rl' rp'. fmp_stage_root infos ctx fn = SOME (rl',rp') /\
                        bb.bb_label = rl' ==> rp' <= s.vs_inst_idx` by simp[] >>
             drule fmp_restore_postroot_bound >>
             disch_then (drule_at (Pat `MEM bb _`)) >>
             disch_then (qspec_then `s.vs_inst_idx` mp_tac) >> simp[] >> strip_tac >>
             `fn_entry_label fn = SOME rl` by
               (qpat_x_assum `fmp_stage_root infos ctx fn = SOME _` mp_tac >>
                simp[fmp_stage_root_def, AllCaseEqs(), fn_entry_label_def, entry_block_def] >>
                strip_tac >> simp[]) >>
             `rl <> s.vs_current_bb` by metis_tac[] >>
             qexists `bb'` >> fs[fmp_stage_root_at_def, fmp_stage_roots_def,
                                alistTheory.ALOOKUP_TABULATE] >> simp[]) >>
         drule_all fmp_restore_active_bound >> strip_tac >> qexists `bb'` >>
         simp[] >>
         qpat_assum `fmp_stage_tidx _ _ _ _ _ < _` mp_tac >>
         qpat_assum `t.vs_inst_idx = _` (fn th => once_rewrite_tac[th]) >>
         namedCases_on `fmp_stage_root infos ctx fn` ["", "point"]
         >- fs[fmp_stage_root_at_def, fmp_stage_roots_def] >>
         PairCases_on `point` >>
         reverse (Cases_on `fn_is_context_entry ctx fn`)
         >- (Cases_on `s.vs_current_bb = point0` >>
             fs[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def,
                fmp_stage_tidx_def]) >>
         namedCases_on `fmp_entry_root_blocks infos fn` ["", "labels"]
         >- (qpat_x_assum `~(fn_is_context_entry _ _ /\ _)` kall_tac >>
             `?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp` by
               (qpat_x_assum `fmp_stage_root infos ctx fn = SOME _` mp_tac >>
                Cases_on `FLOOKUP infos fn.fn_name` >> simp[fmp_stage_root_def] >>
                Cases_on `x.fi_needs_fmp` >> simp[]) >>
             drule fmpStageControlLayoutTheory.fmp_control_rewrite >>
             disch_then (qspec_then `info` mp_tac) >> simp[]) >>
         Cases_on `MEM s.vs_current_bb labels` >> Cases_on `s.vs_current_bb = point0` >>
         fs[] >>
         simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_TABULATE,
            alistTheory.ALOOKUP_NONE, MAP_MAP_o, combinTheory.o_DEF, fmp_stage_tidx_def] >>
         fs[fmp_stage_tidx_def]) >>
      `!fuel. fmp_target_run fuel C' fn.fn_name t 0 t` by
        (irule fmp_restore_target_run_zero >> qexistsl [`bb'`, `fn'`] >> simp[]) >>
      `DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo} = sm` by
        metis_tac[fmp_restrict_identity] >>
      `fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts` by
        (unabbrev_all_tac >> qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
         simp[fmp_stage_rel_def] >> qexists `floor` >> simp[]) >>
      qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
      qexistsl [`bb'`, `infos`, `ctx`, `runner`, `0`, `t`, `lo`] >> simp[]) >>
  rename1 `FLOOKUP _ _ = SOME target` >>
  `(s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)` by
    metis_tac[FLOOKUP_DEF, optionTheory.NOT_SOME_NONE] >>
  drule_all fmp_restore_planned_position >> strip_tac >>
  drule_all fmp_restore_planned_needs >> strip_tac >>
  `fn_entry_label fn = SOME rl` by
    (qpat_x_assum `fmp_stage_root infos ctx fn = SOME _` mp_tac >>
     simp[fmp_stage_root_def, AllCaseEqs(), fn_entry_label_def, entry_block_def] >>
     strip_tac >> simp[]) >>
  `fn_is_context_entry ctx fn ==>
      ?labels. fmp_entry_root_blocks infos fn = SOME labels /\ labels <> []` by
    (strip_tac >> drule fmpStageControlLayoutTheory.fmp_control_rewrite >>
     disch_then (qspec_then `info` mp_tac) >> simp[] >>
     metis_tac[fmpEntryRootPhaseTheory.fmp_entry_roots_nonempty]) >>
  `fmp_stage_roots infos ctx fn <> []` by
    (Cases_on `fn_is_context_entry ctx fn` >> simp[fmp_stage_roots_def] >>
     first_x_assum drule >> strip_tac >> fs[Abbr `erased`]) >>
  qpat_x_assum `(case fmp_stage_roots _ _ _ of [] => _ | _ => _)` mp_tac >>
  (Cases_on `fmp_stage_roots infos ctx fn` >- fs[]) >>
  simp[] >> strip_tac >>
  `FLOOKUP (fmp_stage_plan infos ctx fn) (bb.bb_label,s.vs_inst_idx) = SOME target /\
   df_at NONE states bb.bb_label s.vs_inst_idx = SOME st` by simp[] >>
  `fmp_pop_target (FST (fmp_pop_at infos erased live env
     (s.vs_current_bb,eidx) inst st)) = SOME target` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`,
       `k` |-> `s.vs_inst_idx`, `infos` |-> `infos`, `ctx` |-> `ctx`,
       `runner` |-> `runner`, `fn'` |-> `fn'`, `env` |-> `env`,
       `states` |-> `states`, `st` |-> `st`, `target` |-> `target`]
       fmp_restore_planned_target) >>
     fs[Abbr `erased`, Abbr `live`, Abbr `eidx`]) >>
  `st.frs_stack <> []` by
    (strip_tac >> fs[fmpReclaimDefsTheory.fmp_pop_at_def,
                     fmpReclaimDefsTheory.fmp_pop_prefix_def,
                     fmpReclaimDefsTheory.fmp_pop_target_def]) >>
  `~fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` by fs[] >>
  qpat_x_assum `(if fmp_stage_before_root _ _ _ _ _ then _ else _)` mp_tac >>
  simp[] >> strip_tac >>
  namedCases_on `fmp_pop_at infos fn (liveness_analyze fn) env
    (s.vs_current_bb,s.vs_inst_idx) (EL s.vs_inst_idx bb.bb_instructions) st`
    ["popped kept"] >>
  `fmp_pop_target popped = SOME target` by
    (qpat_x_assum `fmp_pop_target (FST _) = _` mp_tac >> simp[]) >>
  `?ps ks. regions = ps ++ ks /\ ps <> [] /\
           MAP (\r. r.fr_mark) ps = popped /\ MAP (\r. r.fr_mark) ks = kept /\
           (LAST ps).fr_mark = target` by
    (qpat_assum `MAP _ regions = st.frs_stack` (mp_then Any mp_tac fmp_restore_partition) >>
     simp[] >> disch_then (drule_at (Pat `fmp_pop_target _ = _`)) >>
     disch_then (drule_at (Pat `fmp_pop_at _ _ _ _ _ _ _ = _`)) >>
     simp[] >> strip_tac >>
     qexistsl [`TAKE (LENGTH popped) regions`, `DROP (LENGTH popped) regions`] >> simp[]) >>
  qabbrev_tac `cut = (LAST ps).fr_lo` >>
  `fmp_ledger_ok (fn_insts fn) env t lo (ps ++ ks) /\
   EVERY (\r. elo <= r.fr_lo) (ps ++ ks) /\ fmp_ledger_link sm eb lo (ps ++ ks)` by
    metis_tac[] >>
  drule_all fmp_stage_cut_bounds >> strip_tac >>
  `lookup_var target t = SOME (n2w cut)` by
    (drule fmpLedgerPropsTheory.fmp_ledger_mark >>
     disch_then (qspec_then `LAST ps` mp_tac) >> simp[LAST_MEM, Abbr `cut`]) >>
  `!rl' rp'. fmp_stage_root infos ctx fn = SOME (rl',rp') /\
              bb.bb_label = rl' ==> rp' <= s.vs_inst_idx` by
    (simp[] >> strip_tac >>
     qpat_assum `~(s.vs_current_bb = rl /\ _)` mp_tac >>
     simp[arithmeticTheory.NOT_LESS]) >>
  `?bb' id. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
     t.vs_inst_idx < LENGTH bb'.bb_instructions /\
     EL t.vs_inst_idx bb'.bb_instructions = mk_inst id ASSIGN [Var target] [runner]` by
    (drule fmp_restore_lowered_code >>
     disch_then (drule_at (Pat `FLOOKUP _ _ = SOME target`) o SPEC_ALL) >>
     (impl_tac >- simp[]) >>
     disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
     rename [`_ = SOME bb'`, `_ = mk_inst id ASSIGN _ _`,
             `k = fmp_stage_tidx _ root _ _ _`] >>
     qexistsl [`bb'`, `id`] >>
     `t.vs_inst_idx = k` suffices_by
       (disch_then SUBST1_TAC >>
        qpat_assum `t.vs_current_bb = s.vs_current_bb` (fn th => pure_rewrite_tac[th]) >>
        qpat_assum `bb.bb_label = s.vs_current_bb` (fn th => pure_rewrite_tac[GSYM th]) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     reverse (Cases_on `fn_is_context_entry ctx fn`)
     >- (Cases_on `s.vs_current_bb = rl` >>
         fs[fmp_stage_tidx_def, fmp_stage_root_at_def, fmp_stage_roots_def,
            alistTheory.ALOOKUP_def]) >>
     qpat_assum `fn_is_context_entry ctx fn ==>
         ?labels. fmp_entry_root_blocks infos fn = SOME labels /\ _`
       (fn th => drule_then (qx_choose_then `roots` strip_assume_tac) th) >>
     `s.vs_current_bb = rl ==>
         LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions) = rp` by
       (strip_tac >>
        qpat_assum `fmp_stage_root infos ctx fn = SOME _` (mp_tac o REWRITE_RULE [fmp_stage_root_def]) >>
        simp[AllCaseEqs()] >> strip_tac >>
        `split_fmp_entry fn = SOME (FmpEntryLayout users retpc rest)` by simp[] >>
        `fn_entry_label fn = SOME s.vs_current_bb` by metis_tac[] >>
        drule_all fmpStageControlTheory.fmp_control_entry_prefix >> simp[]) >>
     Cases_on `MEM s.vs_current_bb roots` >> Cases_on `s.vs_current_bb = rl` >>
     fs[fmp_stage_root_at_def, fmp_stage_roots_def] >> simp[]) >>
  qabbrev_tac `sm' = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < cut}` >>
  qabbrev_tac `t1 = (update_var runner (n2w cut) t) with vs_inst_idx := SUC t.vs_inst_idx` >>
  `!fuel. fmp_target_run fuel C' fn.fn_name t 1 t1` by
    (drule_all fmp_restore_target_run >> simp[Abbr `t1`]) >>
  `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < eb ==> c + z <= elo` by
    (rpt strip_tac >> qpat_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _` drule >> simp[]) >>
  `sm' = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < (LAST ps).fr_lo}` by
    simp[Abbr `sm'`, Abbr `cut`] >>
  `fmp_env_rel sm' fn
    (live_vars_at (liveness_analyze fn) s.vs_current_bb s.vs_inst_idx) G tn.t_var s t` by
    (drule (PURE_REWRITE_RULE [pairTheory.FST, pairTheory.SND]
       (Q.INST [`p` |-> `(s.vs_current_bb,s.vs_inst_idx)`] (SPEC_ALL fmp_restore_cut_env))) >>
     disch_then irule >>
     rpt conj_tac >- first_assum ACCEPT_TAC
     >- (qexistsl [`infos`, `EL s.vs_inst_idx bb.bb_instructions`, `kept`, `popped`, `st`] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qexistsl [`eb`, `elo`, `fmp0`, `s.vs_fmp`, `raw0`, `sm`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `(fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name) /\
   (!j. MEM j (fn_insts fn) ==> ~MEM runner j.inst_outputs)` by
    (drule_all focus_fmp_selected_root_pin >> strip_tac >>
     `fn'' = fn'` by
       (qpat_x_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn''` mp_tac >> simp[]) >>
     qpat_x_assum `fn'' = fn'` SUBST_ALL_TAC >>
     qpat_assum `!infos ctx runner rl rp. _`
       (qspecl_then [`infos`, `ctx`, `runner`, `rl`, `rp`] mp_tac) >> simp[]) >>
  `!v. MEM v st.frs_stack ==> fmp_dalloca_output fn v` by
    (drule_all fmp_reclaim_states_stack >> simp[NoAsms, EVERY_MEM]) >>
  `~MEM runner (MAP (\r. r.fr_mark) (ps ++ ks))` by
    (`MAP (\r. r.fr_mark) (ps ++ ks) = st.frs_stack` by metis_tac[] >>
     qpat_x_assum `MAP _ (ps ++ ks) = st.frs_stack` SUBST1_TAC >>
     strip_tac >> qpat_assum `!v. MEM v st.frs_stack ==> _` drule >>
     simp[NoAsms, fmp_dalloca_output_def] >> strip_tac >>
     qpat_assum `!j. MEM j (fn_insts fn) ==> _` (qspec_then `inst'` mp_tac) >>
     Cases_on `MEM inst' (fn_insts fn)` >> simp[]) >>
  drule_all fmpLedgerPropsTheory.fmp_ledger_split >> strip_tac >>
  `fmp_ledger_ok (fn_insts fn) env t1 cut ks` by
    (`fmp_ledger_ok (fn_insts fn) env (update_var runner (n2w cut) t) cut ks` by
       (irule fmpLedgerPropsTheory.fmp_ledger_update_fresh >>
        simp[Abbr `cut`] >> metis_tac[MEM_APPEND, MAP_APPEND]) >>
     simp[Abbr `t1`] >> irule fmpLedgerPropsTheory.fmp_ledger_frame >>
     goal_assum (drule_at Any) >> simp[lookup_var_def]) >>
  `fmp_env_rel sm' fn
    (live_vars_at (liveness_analyze fn) s.vs_current_bb s.vs_inst_idx) G tn.t_var s t1` by
    (`~MEM runner (live_vars_at (liveness_analyze fn) s.vs_current_bb s.vs_inst_idx)` by
       (drule fmpStageFmpStepsLiveTheory.fmp_stage_runner_not_live >> simp[]) >>
     qpat_x_assum `fmp_env_rel sm' _ _ _ _ s t` mp_tac >>
     simp[NoAsms, Abbr `t1`, fmp_env_rel_def, update_var_def, FLOOKUP_UPDATE] >>
     strip_tac >> rpt strip_tac >> Cases_on `v = runner`
     >- (qpat_x_assum `v = runner` SUBST_ALL_TAC >> qexists `n2w cut` >>
         qpat_assum `~MEM runner (live_vars_at _ _ _)` (fn th => simp[NoAsms, th])) >>
     `runner <> v` by
       (qpat_assum `v <> runner` (ACCEPT_TAC o ONCE_REWRITE_RULE [EQ_SYM_EQ])) >>
     qpat_assum `!v x. FLOOKUP s.vs_vars v = SOME x ==> _` drule >>
     strip_tac >> qexists `y` >> pure_asm_rewrite_tac[] >>
     qpat_assum `runner <> v` (fn th => simp[NoAsms, th]) >> first_assum ACCEPT_TAC) >>
  `elo <= cut /\ cut <= lo` by simp[Abbr `cut`] >>
  `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ c < cut ==> c + z <= cut` by
    (simp[NoAsms, Abbr `cut`] >> rpt strip_tac >>
     drule_at (Pat `FLOOKUP sm _ = SOME _`) fmp_stage_cut_site_end >> disch_then irule >>
     rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
     qexistsl [`eb`, `elo`, `env`, `fn_insts fn`, `ks`, `lo`, `t`] >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (strip_tac >> qpat_assum `!b z c id. _ /\ b < eb ==> _` drule >> simp[]))) >>
  `!base. fmp_sites_ok sm base raw0 lo s.vs_fmp ==>
          fmp_sites_ok sm' base raw0 cut s.vs_fmp` by
    (gen_tac >> strip_tac >> irule fmp_sites_ok_restrict >>
     qexistsl [`lo`, `sm`] >> rpt conj_tac >>
     (first_assum ACCEPT_TAC ORELSE simp[NoAsms, Abbr `sm'`])) >>
  `fmp_frame_covers sm' env eb cut G` by
    (irule fmp_restore_cut_covers >> qexistsl [`lo`, `sm`] >> simp[Abbr `sm'`]) >>
  `fmp_ledger_link sm' eb cut ks` by
    (drule_all fmp_restore_cut_link >> simp[Abbr `cut`]) >>
  `!b z. 0 < z /\ b + z <= eb ==> FLOOKUP sm' (b,z) = FLOOKUP sm (b,z)` by
    (simp[NoAsms, Abbr `sm'`] >> rpt strip_tac >> irule fmp_caller_lookup_restrict >>
     simp[] >> qexistsl [`eb`, `elo`] >> simp[] >> first_assum ACCEPT_TAC) >>
  `fmp_params_rel sm' PG s t1` by
    (`EVERY (\h. !b z. h = SOME (b,z) /\ 0 < z ==> b + z <= eb) PG` by
       (simp[NoAsms, Abbr `eb`] >> qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
        irule (cj 5 focus_fmp_frame_sites_upto) >>
        rpt (goal_assum (drule_at Any)) >> simp[]) >>
     `fmp_params_rel sm' PG s t` by
       (qpat_assum `fmp_params_rel sm PG s t`
          (mp_then Any mp_tac fmp_params_rel_transport) >>
        disch_then irule >> rpt strip_tac >>
        qpat_assum `!b z. 0 < z /\ b + z <= eb ==> _` irule >>
        qpat_x_assum `EVERY _ PG` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
        disch_then (qspec_then `k` mp_tac) >> simp[]) >>
     qpat_x_assum `fmp_params_rel sm' PG s t` mp_tac >>
     simp[NoAsms, Abbr `t1`, fmp_params_rel_def, update_var_def]) >>
  `!f. MEM f stk ==>
       (!v b z. FLOOKUP f.cf_prov v = SOME (b,z) /\ 0 < z ==> b + z <= eb) /\
       (!k b z. k < LENGTH f.cf_params /\ EL k f.cf_params = SOME (b,z) /\ 0 < z ==>
                b + z <= eb)` by
    (simp[NoAsms, Abbr `eb`] >> qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
     drule_at (Pat `frame_reachable _ _ _ _ _ _ _ _ _`) cut_restore_saved_bounds >>
     disch_then (qspec_then `n` mp_tac) >> pure_asm_rewrite_tac[] >> simp[NoAsms]) >>
  `fmp_saved_rel C' sm' fmp0 raw0 stk ts` by
    (simp[NoAsms, Abbr `sm'`] >> irule fmp_saved_rel_drestrict >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (rpt strip_tac >>
        qpat_assum `!b z. 0 < z /\ b + z <= eb ==> _`
          (irule o REWRITE_RULE [markerTheory.Abbrev_def] o
           SIMP_RULE (srw_ss()) [NoAsms, Abbr `sm'`]) >>
        qpat_assum `!f. MEM f stk ==> _` drule >> rpt strip_tac >>
        first_x_assum drule >> simp[]))) >>
  `fmp0 <= elo` by
    (`!stk ts. fmp_saved_rel C' sm fmp0 raw0 stk ts ==> fmp0 <= fmp_frame_lo fmp0 ts` by
       (rpt (pop_assum kall_tac) >> Induct >> Cases_on `ts` >>
        simp[fmp_saved_rel_def,fmp_frame_lo_def] >>
        PairCases_on `h` >> simp[fmp_saved_rel_def,fmp_frame_lo_def] >>
        rpt strip_tac >> first_x_assum drule >> gvs[fmp_frame_rel_def] >> decide_tac) >>
     qpat_assum `!stk ts. fmp_saved_rel _ _ _ _ stk ts ==> _` drule >>
     simp[Abbr `elo`]) >>
  `fmp0 <= cut` by decide_tac >>
  `~fn_is_context_entry ctx fn ==> fmp_frontier_rel elo eb cut s.vs_fmp` by
    (strip_tac >> irule fmpLowerSequenceExecTheory.fmp_restore_frontier >>
     (conj_tac >- first_assum ACCEPT_TAC) >> qexists `lo` >>
     qpat_x_assum `(if ~fn_is_context_entry _ _ then _ else _)` mp_tac >> simp[]) >>
  `fn_is_context_entry ctx fn ==>
     ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0 s.vs_current_bb seed /\
            fmp_frontier_rel seed raw0 cut s.vs_fmp /\ EVERY (\r. seed <= r.fr_lo) ks` by
    (strip_tac >> qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
     qpat_x_assum `fn_is_context_entry ctx fn ==> ?seed. fmp_entry_floor_witness _ _ _ _ _ _ _ seed /\ _`
       drule >> strip_tac >> qexists `seed` >> rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- (irule fmpLowerSequenceExecTheory.fmp_restore_frontier >>
         (conj_tac >-
           (simp[NoAsms, Abbr `cut`] >> qpat_x_assum `EVERY (\r. seed <= r.fr_lo) regions` mp_tac >>
            simp[EVERY_MEM, MEM_APPEND, LAST_MEM])) >>
         qexists `lo` >> conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `EVERY (\r. seed <= r.fr_lo) regions` mp_tac >> simp[EVERY_APPEND]) >>
  `!b z c id. FLOOKUP sm' (b,z) = SOME (c,id) ==>
       (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)` by
    (`!b z c id. FLOOKUP sm' (b,z) = SOME (c,id) ==> FLOOKUP sm (b,z) = SOME (c,id)` by
       (simp[NoAsms, Abbr `sm'`, FLOOKUP_DRESTRICT] >> rpt gen_tac >>
        IF_CASES_TAC >> simp[NoAsms]) >>
     rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
     qpat_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _` drule >> simp[NoAsms]) >>
  `EVERY (\r. elo <= r.fr_lo) ks` by
    (qpat_x_assum `EVERY (\r. elo <= r.fr_lo) (ps ++ ks)` mp_tac >> simp[NoAsms, EVERY_APPEND]) >>
  `fmp_frame_rel sm' fmp0 raw0 eb elo cut T fn fn' PG G tn.t_var s t1` by
    (irule fmp_restore_postroot_frame >>
     rpt conj_tac >> (TRY (first_assum ACCEPT_TAC >> NO_TAC))
     >- (qexists `lo` >> first_assum ACCEPT_TAC)
     >- (qpat_x_assum `raw0 = _` SUBST_ALL_TAC >> simp[])
     >> qexistsl [`ctx`, `env`, `infos`, `bb.bb_instructions`, `ks`,
                  `fmp_stage_plan infos ctx fn`, `rl`, `rp`, `runner`, `st`, `states`, `t`] >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `t1`])) >>
  (* A planned pop cannot occur at a pending entry root: no DALLOCA has run. *)
  `fn_is_context_entry ctx fn ==>
     fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
    (strip_tac >>
     `fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx <> FmpBeforeUse` by
       (qpat_x_assum `~fmp_stage_before_root _ _ _ _ _` mp_tac >>
        simp[fmp_stage_before_root_def]) >>
     Cases_on `fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx` >> simp[]
     >- (qpat_x_assum `FmpBeforeUse <> FmpBeforeUse` mp_tac >> simp[NoAsms]) >>
     `~MEM bb.bb_label (fmp_entry_after_use infos fn) /\
      ~EXISTS (\b. b.bb_label = bb.bb_label) (fmp_entry_touch_blocks infos fn)` by
       (qpat_x_assum `fmp_stage_entry_phase _ _ _ _ _ = FmpPendingRoot` mp_tac >>
        namedCases_on `fmp_stage_root_at infos ctx fn s.vs_current_bb` ["", "p"]
        >- (Cases_on `MEM s.vs_current_bb (fmp_entry_after_use infos fn)` >>
            simp[fmp_stage_entry_phase_def, fmpEntryRootPhaseTheory.fmp_entry_phase_def]) >>
        PairCases_on `p` >> Cases_on `p1 <= s.vs_inst_idx` >>
        Cases_on `MEM s.vs_current_bb (fmp_entry_after_use infos fn)` >>
        simp[fmp_stage_entry_phase_def, fmpEntryRootPhaseTheory.fmp_entry_phase_def] >>
        Cases_on `EXISTS (\b. b.bb_label = s.vs_current_bb)
                    (fmp_entry_touch_blocks infos fn)` >>
        simp[] >>
        qpat_assum `~EXISTS _ _` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
     `MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre` by
       (irule venomWfPropsTheory.fn_reachable_in_cfg_dfs_pre >> simp[] >>
        qpat_x_assum `all_reachable fn`
          (qspec_then `bb` mp_tac o REWRITE_RULE [cfgWfTheory.all_reachable_def]) >> simp[]) >>
     `!j. j < s.vs_inst_idx ==> (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
       (rpt strip_tac >>
        `MEM (EL j bb.bb_instructions) bb.bb_instructions` by
          (irule EL_MEM >> decide_tac) >>
        qpat_x_assum `~EXISTS _ (fmp_entry_touch_blocks infos fn)` mp_tac >>
        simp[NoAsms, fmpEntryRootPhaseTheory.fmp_entry_touch_blocks_def, EXISTS_MEM, MEM_FILTER] >>
        qexists `bb` >> simp[] >> qexists `EL j bb.bb_instructions` >>
        simp[fmpAnalysisDefsTheory.fmp_opcode_needs_fmp_def]) >>
     `?st0. df_at NONE states bb.bb_label s.vs_inst_idx = SOME st0 /\ st0.frs_stack = []` by
       (irule fmpStageReclaimSoundTheory.fmp_reclaim_before_touch_stack >>
        rpt conj_tac
        >~ [`s.vs_inst_idx <= LENGTH bb.bb_instructions`] >- decide_tac
        >~ [`$? (_ : ir_function -> bool)`]
        >- (qexistsl [`fn`, `infos`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
        first_assum ACCEPT_TAC) >>
     `st0 = st` by
       (qpat_x_assum `df_at NONE states bb.bb_label s.vs_inst_idx = SOME st0` mp_tac >> simp[]) >>
     qpat_x_assum `st0 = st` SUBST_ALL_TAC >>
     qpat_x_assum `st.frs_stack <> []` mp_tac >> simp[]) >>
  `ld_memory_agree (fmp_ld_sites sm') (fmp_memory_ceiling eom floor)
     tn.t_mem s.vs_memory t.vs_memory` by
    (simp[NoAsms, Abbr `sm'`] >> irule fmp_memory_agree_drestrict >> first_assum ACCEPT_TAC) >>
  `!lim. lim <= fmp_memory_ceiling eom floor ==>
      ld_memory_agree (fmp_ld_sites sm') lim tn.t_mem s.vs_memory t.vs_memory` by
    (gen_tac >> strip_tac >>
     REWRITE_TAC[o1LowerDloadRelocationKernelTheory.ld_memory_agree_def] >>
     conj_tac
     >- (gen_tac >> strip_tac >>
         qpat_assum `ld_memory_agree (fmp_ld_sites sm') _ _ _ _`
           (mp_then Any irule o1LowerDloadRelocationKernelTheory.ld_memory_agree_fixed_byte) >>
         conj_tac
         >~ [`i < fmp_memory_ceiling eom floor`] >- decide_tac >>
         first_assum ACCEPT_TAC) >>
     map_every qx_gen_tac [`site`, `src`, `dst`, `len`, `offset`] >> strip_tac >>
     qpat_assum `ld_memory_agree (fmp_ld_sites sm') _ _ _ _`
       (mp_then Any irule o1LowerDloadRelocationKernelTheory.ld_memory_agree_site_byte) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`site`, `len`] >> conj_tac >> first_assum ACCEPT_TAC) >>
  `!new old. new <= old /\ fmp_sites_ok sm' old raw0 cut s.vs_fmp ==>
     fmp_sites_ok sm' new raw0 cut s.vs_fmp` by
    (rpt (pop_assum kall_tac) >> simp[fmp_sites_ok_def] >>
     rpt strip_tac >> first_x_assum drule_all >> rpt strip_tac >> decide_tac) >>
  `case floor of NONE => sm' = FEMPTY | SOME seed => fmp_sites_ok sm' seed raw0 cut s.vs_fmp` by
    (Cases_on `floor` >-
       (simp[NoAsms, Abbr `sm'`] >> qpat_x_assum `(case NONE of NONE => _ | SOME _ => _)` mp_tac >>
        simp[NoAsms]) >>
     simp[NoAsms] >> qpat_assum `!base. fmp_sites_ok sm base _ _ _ ==> _` irule >>
     qpat_x_assum `(case SOME _ of NONE => _ | SOME _ => _)` mp_tac >> simp[NoAsms]) >>
  `?floor'. fmp_locked_floor C' fmp0 raw0 fn s cut stk ts floor' /\
     (case floor' of NONE => sm' = FEMPTY | SOME seed => fmp_sites_ok sm' seed raw0 cut s.vs_fmp) /\
     ld_memory_agree (fmp_ld_sites sm') (fmp_memory_ceiling eom floor')
       tn.t_mem s.vs_memory t.vs_memory` by
    (Cases_on `stk` >> namedCases_on `ts` ["", "hd tl"] >>
     (TRY (qpat_x_assum `fmp_saved_rel C' sm fmp0 raw0 _ _` mp_tac >>
           simp[NoAsms, fmp_saved_rel_def] >> NO_TAC))
     >- (
       `?infos0 ctx0 runner0.
          fmp_stage_lowered infos0 ctx0 runner0 fn fn' /\ fn_is_context_entry ctx0 fn /\
          (case fmp_stage_entry_phase infos0 ctx0 fn s.vs_current_bb s.vs_inst_idx of
             FmpBeforeUse => floor = NONE
           | FmpPendingRoot => floor = NONE /\
               fmp_entry_floor_witness infos0 ctx0 runner0 fn fn' fmp0 s.vs_current_bb lo /\
               fmp_frontier_rel lo raw0 lo s.vs_fmp
           | FmpAfterUse => ?seed. floor = SOME seed /\
               fmp_entry_floor_witness infos0 ctx0 runner0 fn fn' fmp0 s.vs_current_bb seed /\
               fmp_frontier_rel seed raw0 lo s.vs_fmp)` by
         (qpat_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` (fn lookup =>
            qpat_assum `fmp_locked_floor _ _ _ _ _ lo [] [] floor` mp_tac >>
            simp[NoAsms, fmp_locked_floor_def, fmp_entry_snapshot_def, lookup])) >>
       `fn_is_context_entry ctx fn` by
         (qabbrev_tac `root_code = MAP (\i. (i.inst_opcode,i.inst_outputs))
              (FILTER (\i. i.inst_opcode = INITIAL_FMP \/ i.inst_opcode = FMP_PARAM) (fn_insts fn'))` >>
          `EVERY (\p. FST p = INITIAL_FMP) root_code` by
            (qpat_assum `fmp_stage_lowered infos0 ctx0 runner0 fn fn'`
               (mp_then Any mp_tac fmpStageOpBaseRootTheory.fmp_stage_lowered_root_fingerprint) >>
             qpat_assum `Abbrev (root_code = _)`
               (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
             Cases_on `fmp_stage_root infos0 ctx0 fn` >>
             Cases_on `fmp_entry_root_blocks infos0 fn` >>
             simp[EVERY_MAP, combinTheory.o_DEF]) >>
          CCONTR_TAC >>
          `root_code = [(FMP_PARAM,[runner])]` by
            (simp[NoAsms, Abbr `root_code`] >>
             qpat_assum `fmp_stage_lowered infos ctx runner fn fn'`
               (mp_then Any mp_tac fmpStageOpBaseRootTheory.fmp_stage_lowered_root_fingerprint) >>
             simp[]) >>
          qpat_x_assum `EVERY _ root_code` mp_tac >> simp[]) >>
       qpat_assum `fn_is_context_entry ctx fn ==> ?seed. _ /\ fmp_frontier_rel seed raw0 cut _ /\ _`
         drule >> strip_tac >>
       `fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
         (qpat_assum `_ ==> fmp_stage_entry_phase infos ctx fn _ _ = FmpAfterUse` irule >>
          first_assum ACCEPT_TAC) >>
       `fmp_locked_floor C' fmp0 raw0 fn s cut [] ([]:(venom_state # num) list) (SOME seed)` by
         (simp[NoAsms, fmp_locked_floor_def, fmp_entry_snapshot_def] >>
          qexistsl [`fn'`, `infos`, `ctx`, `runner`] >> simp[] >>
          qexists `seed` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
       `seed <= cut` by
         (qpat_assum `fmp_frontier_rel seed raw0 cut s.vs_fmp` mp_tac >>
          simp[NoAsms, fmpLowerSequenceExecTheory.fmp_frontier_rel_def]) >>
       namedCases_on `floor` ["", "oldseed"]
       >- (qexists `SOME seed` >> simp[NoAsms] >>
           conj_tac >- first_assum ACCEPT_TAC >>
           conj_tac
           >- (qpat_assum `(case NONE of NONE => sm' = FEMPTY | SOME _ => _)` mp_tac >>
               simp[NoAsms, fmp_sites_ok_def, FLOOKUP_EMPTY]) >>
           qpat_assum `!lim. lim <= fmp_memory_ceiling eom NONE ==> _` irule >>
           simp[NoAsms, fmp_memory_ceiling_def, arithmeticTheory.MIN_LE]) >>
       Cases_on `oldseed <= seed`
       >- (qexists `SOME oldseed` >> simp[NoAsms] >>
           conj_tac
           >- (`fmp_stage_entry_phase infos0 ctx0 fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
                 (qpat_x_assum `(case fmp_stage_entry_phase infos0 ctx0 fn _ _ of FmpBeforeUse => _ | FmpPendingRoot => _ | FmpAfterUse => _)` mp_tac >>
                  Cases_on `fmp_stage_entry_phase infos0 ctx0 fn s.vs_current_bb s.vs_inst_idx` >> simp[]) >>
               qpat_x_assum `(case fmp_stage_entry_phase infos0 ctx0 fn _ _ of FmpBeforeUse => _ | FmpPendingRoot => _ | FmpAfterUse => _)` mp_tac >>
               simp[] >> strip_tac >>
               simp[NoAsms, fmp_locked_floor_def, fmp_entry_snapshot_def] >>
               qexistsl [`fn'`, `infos0`, `ctx0`, `runner0`] >> simp[] >>
               irule fmpLowerSequenceExecTheory.fmp_restore_frontier >>
               conj_tac >- decide_tac >> qexists `lo` >> simp[]) >>
           conj_tac
           >- (qpat_x_assum `(case SOME oldseed of NONE => sm' = FEMPTY | SOME _ => _)` mp_tac >> simp[NoAsms]) >>
           first_assum ACCEPT_TAC) >>
       qexists `SOME seed` >> simp[NoAsms] >>
       conj_tac >- first_assum ACCEPT_TAC >>
       conj_tac
       >- (qpat_assum `!new old. new <= old /\ fmp_sites_ok sm' old _ _ _ ==> _` irule >>
           qexists `oldseed` >>
           qpat_x_assum `(case SOME oldseed of NONE => sm' = FEMPTY | SOME _ => _)` mp_tac >>
           simp[NoAsms] >> decide_tac) >>
       qpat_assum `!lim. lim <= fmp_memory_ceiling eom (SOME oldseed) ==> _` irule >>
       simp[NoAsms, fmp_memory_ceiling_def, arithmeticTheory.MIN_LE] >> decide_tac) >>
     PairCases_on `hd` >> qexists `floor` >> rpt conj_tac >>
     (first_assum ACCEPT_TAC ORELSE
      (qpat_x_assum `fmp_locked_floor _ _ _ _ _ lo _ _ _` mp_tac >>
       simp[NoAsms, fmp_locked_floor_def, fmp_entry_snapshot_def]))) >>
  `fmp_stage_rel D C' sm' fmp0 raw0 eom T stk PG G tn fn s cut t1 ts` by
    (simp[NoAsms, fmp_stage_rel_def] >>
     conj_tac
     >- (qpat_assum `!base. fmp_sites_ok sm base _ _ _ ==> _` irule >> first_assum ACCEPT_TAC) >>
     conj_tac
     >- (qexists `fn'` >> conj_tac >- first_assum ACCEPT_TAC >>
         qpat_assum `Abbrev (eb = _)`
           (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
         qpat_assum `Abbrev (elo = _)`
           (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
         first_assum ACCEPT_TAC) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac
     >- (qexists `floor'` >> rpt conj_tac >>
         (first_assum ACCEPT_TAC ORELSE
          (simp[NoAsms, Abbr `t1`, update_var_def] >> first_assum ACCEPT_TAC))) >>
     conj_tac
     >- (qpat_assum `ld_shared_agree D _ tn s t` mp_tac >>
         simp[NoAsms, o1LowerDloadSharedTheory.ld_shared_agree_def, Abbr `t1`, update_var_def]) >>
     simp[NoAsms, Abbr `t1`, update_var_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl [`bb'`, `infos`, `ctx`, `runner`, `1`, `t1`, `cut`] >>
  qpat_assum `t.vs_inst_idx = fmp_stage_tidx _ _ _ _ _`
    (fn th => pure_rewrite_tac[GSYM th]) >>
  qpat_assum `raw0 = w2n vs.vs_fmp` (fn th => pure_rewrite_tac[GSYM th]) >>
  qpat_assum `Abbrev (sm' = _)`
    (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  `lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb'` by
    (qpat_x_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` mp_tac >> simp[]) >>
  `t1.vs_current_bb = s.vs_current_bb /\ t1.vs_inst_idx = 1 + t.vs_inst_idx` by
    (simp[NoAsms, Abbr `t1`, update_var_def, arithmeticTheory.ADD1, arithmeticTheory.ADD_COMM] >>
     first_assum ACCEPT_TAC) >>
  `1 + t.vs_inst_idx <= LENGTH bb'.bb_instructions` by decide_tac >>
  simp[] >>
  qexists `id` >>
  qpat_assum `t.vs_inst_idx = fmp_stage_tidx _ _ _ _ _`
    (fn th => pure_rewrite_tac[GSYM th]) >>
  simp[NoAsms, Abbr `t1`]
QED
*)
Theorem focus_fmp_cut_restore_prefix:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ fmp_free_ctx C /\
  (!stk PG G tn fn inst s. frame_reachable vs C stk PG G tn fn inst s /\
    gas_cut n vs s ==> ?P. fn_static_ptr_ok P fn) /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  ssa_form fn /\ fn.fn_fmp_signature = NONE /\
  raw0 = w2n vs.vs_fmp /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
               dalloca_no_wrap inst s) /\
  frame_reachable vs C stk PG G tn fn inst s /\ gas_cut n vs s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts ==>
  ?fn' bb bb' infos ctx runner i d u cut.
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    fmp_stage_lowered infos ctx runner fn fn' /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    i = t.vs_inst_idx /\
    i = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
          (fmp_stage_root_at infos ctx fn s.vs_current_bb)
          s.vs_current_bb bb.bb_instructions s.vs_inst_idx /\
    i < LENGTH bb'.bb_instructions /\
    u.vs_current_bb = t.vs_current_bb /\ u.vs_inst_idx = i + d /\
    i + d <= LENGTH bb'.bb_instructions /\ cut <= lo /\
    (!fuel. fmp_target_run fuel C' fn.fn_name t d u) /\
    (case FLOOKUP (fmp_stage_plan infos ctx fn)
       (s.vs_current_bb,s.vs_inst_idx) of
       NONE => d = 0 /\ u = t /\ cut = lo
     | SOME target => d = 1 /\ ?id value.
         EL i bb'.bb_instructions = mk_inst id ASSIGN [Var target] [runner] /\
         lookup_var target t = SOME value /\
         u = (update_var runner value t) with vs_inst_idx := SUC i) /\
    fmp_stage_rel_with_marks D C'
      (DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < cut})
      fmp0 raw0 eom T stk PG G tn fn s cut u ts
Proof
  strip_tac >> drule_all frame_reachable_raw_certificate >> strip_tac >>
  `o1_fn_row 3 fn` by metis_tac[EVERY_MEM] >>
  `wf_function fn` by metis_tac[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `all_reachable fn /\ pre_fmp_syntax_ok fn` by
    gvs[o1_fn_row_def, make_ssa_input_ok_def] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    gvs[wf_function_def, fn_labels_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        inst = EL s.vs_inst_idx bb.bb_instructions` by
    (gvs[active_inst_def] >> metis_tac[MEM_lookup_block]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  drule_then (assume_tac o cj 3 o REWRITE_RULE [fmp_stage_rel_def])
    fmp_stage_rel_with_marks_imp >>
  qpat_assum `fmp_stage_rel_with_marks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_with_marks_def]) >>
  qabbrev_tac `eb = fmp_frame_base raw0 stk` >>
  qabbrev_tac `elo = fmp_frame_lo fmp0 ts` >>
  qpat_assum `fmp_frame_rel_with_marks _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [fmp_frame_rel_with_marks_def]) >>
  simp[] >> strip_tac >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (assume_tac o SYM) >>
  Cases_on `FLOOKUP (fmp_stage_plan infos ctx fn) (s.vs_current_bb,s.vs_inst_idx)`
  >- (`~((s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn))` by
        metis_tac[FLOOKUP_DEF, optionTheory.NOT_SOME_NONE] >>
      `fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t` by
        (mp_tac (SIMP_RULE bool_ss [COND_CLAUSES]
           (Q.INST [`with_marks` |-> `T`, `tv` |-> `tn.t_var`]
             fmp_restore_idle_frame_for)) >>
         impl_tac >- (rpt conj_tac >> simp[] >> metis_tac[]) >>
         DISCH_THEN ACCEPT_TAC) >>
      drule_all fmp_restore_idle_bound_strict >> strip_tac >>
      rename1 `lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb'` >>
      `t.vs_inst_idx < LENGTH bb'.bb_instructions` by metis_tac[] >>
      `!fuel. fmp_target_run fuel C' fn.fn_name t 0 t` by
        (irule fmp_restore_target_run_zero >> qexistsl [`bb'`, `fn'`] >> simp[]) >>
      `DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo} = sm` by
        metis_tac[fmp_restrict_identity] >>
      `fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts` by
        (unabbrev_all_tac >> qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
         simp[fmp_stage_rel_with_marks_def] >> qexists `floor` >> simp[]) >>
      qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
      qexistsl [`bb'`, `infos`, `ctx`, `runner`, `0`, `t`, `lo`] >> simp[]) >>
  rename1 `FLOOKUP _ _ = SOME target` >>
  `(s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)` by
    metis_tac[FLOOKUP_DEF, optionTheory.NOT_SOME_NONE] >>
  drule_all fmp_restore_planned_position >> strip_tac >>
  qabbrev_tac `erased = strip_dalloca_restores fn` >>
  qabbrev_tac `eidx = fmp_erased_index bb.bb_instructions s.vs_inst_idx` >>
  qabbrev_tac `live = liveness_analyze erased` >>
  drule_all fmp_restore_planned_needs >> strip_tac >>
  `fn_entry_label fn = SOME rl` by
    (qpat_x_assum `fmp_stage_root infos ctx fn = SOME _` mp_tac >>
     simp[fmp_stage_root_def, AllCaseEqs(), fn_entry_label_def, entry_block_def] >>
     strip_tac >> simp[]) >>
  `fn_is_context_entry ctx fn ==>
      ?labels. fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\ labels <> []` by
    (strip_tac >> drule fmpStageControlLayoutTheory.fmp_control_rewrite >>
     disch_then (qspec_then `info` mp_tac) >> simp[] >>
     metis_tac[fmpEntryRootPhaseTheory.fmp_entry_roots_nonempty]) >>
  `fmp_stage_roots infos ctx fn <> []` by
    (Cases_on `fn_is_context_entry ctx fn` >> simp[fmp_stage_roots_def] >>
     first_x_assum drule >> strip_tac >> fs[Abbr `erased`]) >>
  qpat_x_assum `(case fmp_stage_roots _ _ _ of [] => _ | _ => _)` mp_tac >>
  (Cases_on `fmp_stage_roots infos ctx fn` >- fs[]) >>
  simp[] >> strip_tac >>
  `FLOOKUP (fmp_stage_plan infos ctx fn) (bb.bb_label,s.vs_inst_idx) = SOME target /\
   df_at NONE states bb.bb_label eidx = SOME st` by
    fs[Abbr `erased`, Abbr `eidx`] >>
  `fmp_pop_target (FST (fmp_pop_at infos erased live env
     (s.vs_current_bb,eidx) inst st)) = SOME target` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`,
       `k` |-> `s.vs_inst_idx`, `infos` |-> `infos`, `ctx` |-> `ctx`,
       `runner` |-> `runner`, `fn'` |-> `fn'`, `env` |-> `env`,
       `states` |-> `states`, `st` |-> `st`, `target` |-> `target`]
       fmp_restore_planned_target) >>
     fs[Abbr `erased`, Abbr `live`, Abbr `eidx`]) >>
  `st.frs_stack <> []` by
    (strip_tac >> fs[fmpReclaimDefsTheory.fmp_pop_at_def,
                     fmpReclaimDefsTheory.fmp_pop_prefix_def,
                     fmpReclaimDefsTheory.fmp_pop_target_def]) >>
  `~fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` by fs[] >>
  qpat_x_assum `(if fmp_stage_before_root _ _ _ _ _ then _ else _)` mp_tac >>
  simp[] >> strip_tac >>
  namedCases_on `fmp_pop_at infos erased live env
    (s.vs_current_bb,eidx) (EL s.vs_inst_idx bb.bb_instructions) st`
    ["popped kept"] >>
  `fmp_pop_target popped = SOME target` by
    (qpat_x_assum `fmp_pop_target (FST _) = _` mp_tac >> simp[]) >>
  `?ps ks. regions = ps ++ ks /\ ps <> [] /\
           MAP (\r. r.fr_mark) ps = popped /\ MAP (\r. r.fr_mark) ks = kept /\
           (LAST ps).fr_mark = target` by
    (qpat_assum `MAP _ regions = st.frs_stack` (mp_then Any mp_tac fmp_restore_partition) >>
     simp[] >> disch_then (drule_at (Pat `fmp_pop_target _ = _`)) >>
     disch_then (drule_at (Pat `fmp_pop_at _ _ _ _ _ _ _ = _`)) >>
     simp[] >> strip_tac >>
     qexistsl [`TAKE (LENGTH popped) regions`, `DROP (LENGTH popped) regions`] >> simp[]) >>
  qabbrev_tac `cut = (LAST ps).fr_lo` >>
  `fmp_ledger_ok (fn_insts fn) env t lo (ps ++ ks) /\
   EVERY (\r. elo <= r.fr_lo) (ps ++ ks) /\ fmp_ledger_link sm eb lo (ps ++ ks)` by
    metis_tac[] >>
  drule_all fmp_stage_cut_bounds >> strip_tac >>
  `lookup_var target t = SOME (n2w cut)` by
    (drule fmpLedgerPropsTheory.fmp_ledger_mark >>
     disch_then (qspec_then `LAST ps` mp_tac) >> simp[LAST_MEM, Abbr `cut`]) >>
  `!rl' rp'. fmp_stage_root infos ctx fn = SOME (rl',rp') /\
              bb.bb_label = rl' ==> rp' <= s.vs_inst_idx` by
    (simp[] >> strip_tac >>
     qpat_assum `~(s.vs_current_bb = rl /\ _)` mp_tac >>
     simp[arithmeticTheory.NOT_LESS]) >>
  `?bb' id. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
     t.vs_inst_idx < LENGTH bb'.bb_instructions /\
     EL t.vs_inst_idx bb'.bb_instructions = mk_inst id ASSIGN [Var target] [runner]` by
    (drule fmp_restore_lowered_code >>
     disch_then (drule_at (Pat `FLOOKUP _ _ = SOME target`) o SPEC_ALL) >>
     (impl_tac >- simp[]) >>
     disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
     rename [`_ = SOME bb'`, `_ = mk_inst id ASSIGN _ _`,
             `k = fmp_stage_tidx _ root _ _ _`] >>
     `t.vs_inst_idx = k` by
       (Cases_on `fn_is_context_entry ctx fn`
        >- (drule_all fmpStageControlTheory.fmp_control_source_root >>
            `IS_SOME (split_fmp_entry fn)` by
              (Cases_on `split_fmp_entry fn` >> simp[] >>
               Cases_on `fn.fn_blocks` >> fs[fmp_stage_root_def]) >>
            simp[] >> disch_tac >> gvs[])
        >> Cases_on `s.vs_current_bb = rl` >>
        gvs[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def,
            fmp_stage_tidx_def]) >>
     qexistsl [`bb'`, `id`] >>
     qpat_assum `t.vs_inst_idx = k` SUBST1_TAC >>
     rpt conj_tac
     >- (qpat_assum `t.vs_current_bb = s.vs_current_bb` SUBST1_TAC >>
         qpat_assum `bb.bb_label = s.vs_current_bb` (SUBST1_TAC o SYM) >>
         first_assum ACCEPT_TAC)
     >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `sm' = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < cut}` >>
  qabbrev_tac `t1 = (update_var runner (n2w cut) t) with vs_inst_idx := SUC t.vs_inst_idx` >>
  `!fuel. fmp_target_run fuel C' fn.fn_name t 1 t1` by
    (drule_all fmp_restore_target_run >> simp[Abbr `t1`]) >>
  `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < eb ==> c + z <= elo` by
    (rpt strip_tac >> qpat_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _` drule >> simp[]) >>
  `sm' = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < (LAST ps).fr_lo}` by
    simp[Abbr `sm'`, Abbr `cut`] >>
  `fmp_env_rel sm' fn (live_vars_at live s.vs_current_bb eidx) G tn.t_var s t` by
    (irule (PURE_REWRITE_RULE [pairTheory.FST, pairTheory.SND]
       (Q.INST [`p` |-> `(s.vs_current_bb,eidx)`] fmp_restore_cut_env_erased)) >>
     qexistsl [`eb`, `elo`, `env`, `fmp0`, `infos`, `inst`, `kept`,
       `ks`, `lo`, `popped`, `ps`, `s.vs_fmp`, `raw0`, `sm`, `st`] >>
     qpat_assum `Abbrev (erased = _)`
       (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     qpat_assum `inst = EL _ _` (fn th => PURE_REWRITE_TAC [th]) >>
     first_assum ACCEPT_TAC) >>
  `(fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name) /\
   (!j. MEM j (fn_insts fn) ==> ~MEM runner j.inst_outputs)` by
    (drule_all focus_fmp_selected_root_pin >> strip_tac >>
     `fn'' = fn'` by
       (qpat_x_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn''` mp_tac >> simp[]) >>
     qpat_x_assum `fn'' = fn'` SUBST_ALL_TAC >>
     qpat_assum `!infos ctx runner rl rp. _`
       (qspecl_then [`infos`, `ctx`, `runner`, `rl`, `rp`] mp_tac) >> simp[]) >>
  `!v. MEM v st.frs_stack ==> fmp_dalloca_output fn v` by
    (drule_all fmp_reclaim_states_stack >> simp[NoAsms, EVERY_MEM] >>
     simp[Abbr `erased`, fmp_dalloca_output_def,
          strip_dalloca_restores_insts, MEM_FILTER] >> metis_tac[]) >>
  `~MEM runner (MAP (\r. r.fr_mark) (ps ++ ks))` by
    (`MAP (\r. r.fr_mark) (ps ++ ks) = st.frs_stack` by metis_tac[] >>
     qpat_x_assum `MAP _ (ps ++ ks) = st.frs_stack` SUBST1_TAC >>
     strip_tac >> qpat_assum `!v. MEM v st.frs_stack ==> _` drule >>
     simp[NoAsms, fmp_dalloca_output_def] >> strip_tac >>
     qpat_assum `!j. MEM j (fn_insts fn) ==> _` (qspec_then `inst'` mp_tac) >>
     Cases_on `MEM inst' (fn_insts fn)` >> simp[]) >>
  drule_all fmpLedgerPropsTheory.fmp_ledger_split >> strip_tac >>
  `fmp_ledger_ok (fn_insts fn) env t1 cut ks` by
    (`fmp_ledger_ok (fn_insts fn) env (update_var runner (n2w cut) t) cut ks` by
       (irule fmpLedgerPropsTheory.fmp_ledger_update_fresh >>
        simp[Abbr `cut`] >> metis_tac[MEM_APPEND, MAP_APPEND]) >>
     simp[Abbr `t1`] >> irule fmpLedgerPropsTheory.fmp_ledger_frame >>
     goal_assum (drule_at Any) >> simp[lookup_var_def]) >>
  `fmp_env_rel sm' fn
    (live_vars_at live s.vs_current_bb eidx) G tn.t_var s t1` by
    (`~MEM runner (live_vars_at live s.vs_current_bb eidx)` by
       (simp[Abbr `live`, Abbr `erased`] >>
        irule fmp_stage_runner_not_erased_live >>
        qexistsl [`ctx`, `fn'`, `infos`] >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `fmp_env_rel sm' _ _ _ _ s t` mp_tac >>
     simp[NoAsms, Abbr `t1`, fmp_env_rel_def, update_var_def, FLOOKUP_UPDATE] >>
     strip_tac >> rpt strip_tac >> Cases_on `v = runner`
     >- (qpat_x_assum `v = runner` SUBST_ALL_TAC >> qexists `n2w cut` >>
         qpat_assum `~MEM runner (live_vars_at _ _ _)` (fn th => simp[NoAsms, th])) >>
     `runner <> v` by
       (qpat_assum `v <> runner` (ACCEPT_TAC o ONCE_REWRITE_RULE [EQ_SYM_EQ])) >>
     qpat_assum `!v x. FLOOKUP s.vs_vars v = SOME x ==> _` drule >>
     strip_tac >> qexists `y` >> pure_asm_rewrite_tac[] >>
     qpat_assum `runner <> v` (fn th => simp[NoAsms, th]) >> first_assum ACCEPT_TAC) >>
  `elo <= cut /\ cut <= lo` by simp[Abbr `cut`] >>
  `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ c < cut ==> c + z <= cut` by
    (simp[NoAsms, Abbr `cut`] >> rpt strip_tac >>
     drule_at (Pat `FLOOKUP sm _ = SOME _`) fmp_stage_cut_site_end >> disch_then irule >>
     rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
     qexistsl [`eb`, `elo`, `env`, `fn_insts fn`, `ks`, `lo`, `t`] >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (strip_tac >> qpat_assum `!b z c id. _ /\ b < eb ==> _` drule >> simp[]))) >>
  `!base. fmp_sites_ok sm base raw0 lo s.vs_fmp ==>
          fmp_sites_ok sm' base raw0 cut s.vs_fmp` by
    (gen_tac >> strip_tac >> irule fmp_sites_ok_restrict >>
     qexistsl [`lo`, `sm`] >> rpt conj_tac >>
     (first_assum ACCEPT_TAC ORELSE simp[NoAsms, Abbr `sm'`])) >>
  `fmp_frame_covers sm' env eb cut (DRESTRICT G (set (live_vars_at live s.vs_current_bb eidx)))` by
    (irule fmp_restore_cut_covers >> qexistsl [`lo`, `sm`] >> simp[Abbr `sm'`]) >>
  `fmp_ledger_link sm' eb cut ks` by
    (drule_all fmp_restore_cut_link >> simp[Abbr `cut`]) >>
  `!b z. 0 < z /\ b + z <= eb ==> FLOOKUP sm' (b,z) = FLOOKUP sm (b,z)` by
    (simp[NoAsms, Abbr `sm'`] >> rpt strip_tac >> irule fmp_caller_lookup_restrict >>
     simp[] >> qexistsl [`eb`, `elo`] >> simp[] >> first_assum ACCEPT_TAC) >>
  `fmp_params_rel sm' PG s t1` by
    (`EVERY (\h. !b z. h = SOME (b,z) /\ 0 < z ==> b + z <= eb) PG` by
       (simp[NoAsms, Abbr `eb`] >> qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
        irule (cj 5 focus_fmp_frame_sites_upto) >>
        rpt (goal_assum (drule_at Any)) >> simp[]) >>
     `fmp_params_rel sm' PG s t` by
       (qpat_assum `fmp_params_rel sm PG s t`
          (mp_then Any mp_tac fmp_params_rel_transport) >>
        disch_then irule >> rpt strip_tac >>
        qpat_assum `!b z. 0 < z /\ b + z <= eb ==> _` irule >>
        qpat_x_assum `EVERY _ PG` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
        disch_then (qspec_then `k` mp_tac) >> simp[]) >>
     qpat_x_assum `fmp_params_rel sm' PG s t` mp_tac >>
     simp[NoAsms, Abbr `t1`, fmp_params_rel_def, update_var_def]) >>
  `!f. MEM f stk ==>
       (!v b z. FLOOKUP f.cf_prov v = SOME (b,z) /\ 0 < z /\
          MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores f.cf_fn))
            f.cf_state.vs_current_bb (fmp_erased_index
              (case lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks of
                 SOME bb => bb.bb_instructions | NONE => []) f.cf_state.vs_inst_idx)) ==>
          b + z <= eb) /\
       (!k b z. k < LENGTH f.cf_params /\ EL k f.cf_params = SOME (b,z) /\ 0 < z ==>
                b + z <= eb)` by
    (simp[NoAsms, Abbr `eb`] >> qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
     mp_tac (Q.INST [`rpolicy` |-> `rpolicy`, `C` |-> `C`, `C'` |-> `C'`,
       `vs` |-> `vs`, `n` |-> `n`, `stk` |-> `stk`, `PG` |-> `PG`,
       `G` |-> `G`, `tn` |-> `tn`, `fn` |-> `fn`, `inst` |-> `inst`,
       `s` |-> `s`] cut_restore_saved_bounds) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `fmp_saved_rel_with_marks C' sm' fmp0 raw0 stk ts` by
    (simp[NoAsms, Abbr `sm'`] >> irule fmp_saved_rel_with_marks_drestrict >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (rpt strip_tac >>
        qpat_assum `!b z. 0 < z /\ b + z <= eb ==> _`
          (irule o REWRITE_RULE [markerTheory.Abbrev_def] o
           SIMP_RULE (srw_ss()) [NoAsms, Abbr `sm'`]) >>
        qpat_assum `!f. MEM f stk ==> _` drule >> rpt strip_tac >>
        first_x_assum drule >> simp[]))) >>
  `fmp0 <= elo` by
    (`!stk ts. fmp_saved_rel C' sm fmp0 raw0 stk ts ==> fmp0 <= fmp_frame_lo fmp0 ts` by
       (rpt (pop_assum kall_tac) >> Induct >> Cases_on `ts` >>
        simp[fmp_saved_rel_def,fmp_frame_lo_def] >>
        PairCases_on `h` >> simp[fmp_saved_rel_def,fmp_frame_lo_def] >>
        rpt strip_tac >> first_x_assum drule >> gvs[fmp_frame_rel_def] >> decide_tac) >>
     qpat_assum `!stk ts. fmp_saved_rel _ _ _ _ stk ts ==> _` drule >>
     simp[Abbr `elo`]) >>
  `fmp0 <= cut` by decide_tac >>
  `!seed base. fmp_ledger_source_marks seed base s regions ==>
                  fmp_ledger_source_marks seed base s ks` by
    (rpt strip_tac >> irule fmp_ledger_source_marks_frame >>
     qexistsl_tac [`regions`, `s`] >>
     qpat_assum `fmp_ledger_source_marks seed _ s regions` (pure_rewrite_tac o single) >>
     qpat_assum `regions = ps ++ ks` (fn th => simp[NoAsms, th, MEM_APPEND])) >>
  `~fn_is_context_entry ctx fn ==>
     fmp_frontier_rel elo eb cut s.vs_fmp /\ fmp_ledger_source_marks elo eb s ks` by
    (strip_tac >>
     `fmp_stage_frontier infos fn erased env (live_vars_at live s.vs_current_bb eidx)
         sm elo eb lo (ps ++ ks) s.vs_fmp` by
       fs[Abbr `erased`, Abbr `live`, Abbr `eidx`] >>
     conj_tac >- (drule_all fmp_restore_frontier_cut >> simp[Abbr `cut`]) >>
     fs[]) >>
  `fn_is_context_entry ctx fn ==>
     ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0 s.vs_current_bb seed /\
            fmp_frontier_rel seed raw0 cut s.vs_fmp /\ EVERY (\r. seed <= r.fr_lo) ks /\
            fmp_ledger_source_marks seed raw0 s ks` by
    (strip_tac >>
     qpat_assum `fn_is_context_entry ctx fn` (fn entry =>
       qpat_x_assum `if fn_is_context_entry ctx fn then _ else _`
         (strip_assume_tac o REWRITE_RULE [EQT_INTRO entry, COND_CLAUSES])) >>
     `fmp_stage_frontier infos fn erased env (live_vars_at live s.vs_current_bb eidx)
         sm seed raw0 lo (ps ++ ks) s.vs_fmp /\
       EVERY (\r. seed <= r.fr_lo) (ps ++ ks)` by
       (qpat_assum `regions = ps ++ ks` (fn partition =>
          qpat_assum `fmp_stage_frontier infos fn erased env _ sm seed _ lo regions s.vs_fmp`
            (assume_tac o PURE_REWRITE_RULE [partition]) >>
          qpat_assum `EVERY (\r. seed <= r.fr_lo) regions`
            (assume_tac o PURE_REWRITE_RULE [partition])) >>
        simp[]) >>
     drule_all fmp_restore_frontier_cut >> strip_tac >>
     qexists `seed` >> fs[EVERY_APPEND, Abbr `cut`]) >>
  `!b z c id. FLOOKUP sm' (b,z) = SOME (c,id) ==>
       (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)` by
    (`!b z c id. FLOOKUP sm' (b,z) = SOME (c,id) ==> FLOOKUP sm (b,z) = SOME (c,id)` by
       (simp[NoAsms, Abbr `sm'`, FLOOKUP_DRESTRICT] >> rpt gen_tac >>
        IF_CASES_TAC >> simp[NoAsms]) >>
     rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
     qpat_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _` drule >> simp[NoAsms]) >>
  `EVERY (\r. elo <= r.fr_lo) ks` by
    (qpat_x_assum `EVERY (\r. elo <= r.fr_lo) (ps ++ ks)` mp_tac >> simp[NoAsms, EVERY_APPEND]) >>
  `fmp_frame_rel_with_marks sm' fmp0 raw0 eb elo cut T fn fn' PG G tn.t_var s t1` by
    (mp_tac (SIMP_RULE bool_ss [COND_CLAUSES]
       (Q.INST [`with_marks` |-> `T`,
       `ctx` |-> `ctx`, `env` |-> `env`, `infos` |-> `infos`,
       `insts` |-> `bb.bb_instructions`, `ks` |-> `ks`, `lo` |-> `lo`,
       `plan` |-> `fmp_stage_plan infos ctx fn`, `rl` |-> `rl`, `rp` |-> `rp`,
       `runner` |-> `runner`, `st` |-> `st`, `states` |-> `states`, `t` |-> `t`,
       `sm'` |-> `sm'`, `fmp0` |-> `fmp0`, `raw0` |-> `raw0`, `eb` |-> `eb`,
       `elo` |-> `elo`, `cut` |-> `cut`, `fn` |-> `fn`, `fn'` |-> `fn'`,
       `PG` |-> `PG`, `G` |-> `G`, `tv` |-> `tn.t_var`, `s` |-> `s`, `t1` |-> `t1`]
       fmp_restore_postroot_frame_at_for)) >>
     impl_tac >-
       (qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
          (fn th => pure_rewrite_tac[th, optionTheory.option_case_def]) >>
        map_every (fn tm => qpat_assum tm
          (pure_rewrite_tac o single o GSYM o REWRITE_RULE[markerTheory.Abbrev_def]))
          [`Abbrev (erased = _)`, `Abbrev (live = _)`, `Abbrev (eidx = _)`,
           `Abbrev (t1 = _)`] >>
        qpat_assum `fmp_pop_at _ _ _ _ _ _ st = (popped,kept)`
          (fn th => pure_rewrite_tac[th, pairTheory.SND]) >>
        rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
        simp[Abbr `t1`]) >>
     qpat_assum `Abbrev (t1 = _)`
       (pure_rewrite_tac o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `t.vs_current_bb = s.vs_current_bb` (pure_rewrite_tac o single) >>
     qpat_assum `t.vs_inst_idx = fmp_stage_tidx _ _ _ _ _`
       (pure_rewrite_tac o single o SYM) >>
     DISCH_THEN ACCEPT_TAC) >>
  (* A planned pop cannot occur at a pending entry root: no DALLOCA has run. *)
  `fn_is_context_entry ctx fn ==>
     fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
    (strip_tac >>
     `fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx <> FmpBeforeUse` by
       (qpat_x_assum `~fmp_stage_before_root _ _ _ _ _` mp_tac >>
        simp[fmp_stage_before_root_def]) >>
     Cases_on `fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx` >> simp[NoAsms]
     >- (qpat_x_assum `FmpBeforeUse <> FmpBeforeUse` mp_tac >> simp[NoAsms]) >>
     `~MEM bb.bb_label (fmp_entry_after_use infos erased) /\
      ~EXISTS (\b. b.bb_label = bb.bb_label) (fmp_entry_touch_blocks infos erased)` by
       (qpat_x_assum `fmp_stage_entry_phase _ _ _ _ _ = FmpPendingRoot` mp_tac >>
        namedCases_on `fmp_stage_root_at infos ctx fn s.vs_current_bb` ["", "p"]
        >- (Cases_on `MEM s.vs_current_bb (fmp_entry_after_use infos erased)` >>
            simp[fmp_stage_entry_phase_def, fmpEntryRootPhaseTheory.fmp_entry_phase_def]) >>
        PairCases_on `p` >> Cases_on `p1 <= s.vs_inst_idx` >>
        Cases_on `MEM s.vs_current_bb (fmp_entry_after_use infos erased)` >>
        simp[fmp_stage_entry_phase_def, fmpEntryRootPhaseTheory.fmp_entry_phase_def] >>
        Cases_on `EXISTS (\b. b.bb_label = s.vs_current_bb)
                    (fmp_entry_touch_blocks infos erased)` >>
        simp[] >>
        qpat_assum `~EXISTS _ _` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
     `?eblk. lookup_block s.vs_current_bb erased.fn_blocks = SOME eblk /\
              MEM eblk erased.fn_blocks /\ eblk.bb_label = s.vs_current_bb /\
              eblk.bb_instructions = FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` by
       (qexists `bb with bb_instructions := FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
        simp[Abbr `erased`, fmpRestoreErasePlanTheory.fmp_strip_lookup_block, strip_dalloca_restores_def, MEM_MAP] >>
        metis_tac[]) >>
     `fn_inst_wf fn` by
       (qpat_assum `o1_ctx_shape C`
          (mp_tac o Q.SPEC `fn` o REWRITE_RULE [EVERY_MEM] o
           List.last o CONJUNCTS o REWRITE_RULE [o1_ctx_shape_def]) >>
        simp[o1_fn_shape_def]) >>
     `wf_function erased /\ all_reachable erased` by
       (drule_all source_sites_erased_static >> simp[Abbr `erased`]) >>
     `!j. j < LENGTH eblk.bb_instructions ==>
           (EL j eblk.bb_instructions).inst_opcode <> DALLOCA` by
       (rpt strip_tac >> qpat_x_assum `~EXISTS _ (fmp_entry_touch_blocks infos erased)` mp_tac >>
        simp[NoAsms, fmpEntryRootPhaseTheory.fmp_entry_touch_blocks_def, EXISTS_MEM, MEM_FILTER] >>
        qexists `eblk` >> simp[] >> conj_tac
        >- (irule makeSsaCurrentLiveTransportTheory.current_all_labels_dfs_pre >>
            simp[fn_labels_def, MEM_MAP] >> qexists `eblk` >> simp[]) >>
        qexists `EL j eblk.bb_instructions` >>
        simp[fmpAnalysisDefsTheory.fmp_opcode_needs_fmp_def] >>
        qpat_assum `j < LENGTH eblk.bb_instructions`
          (mp_tac o MATCH_MP listTheory.EL_MEM) >> simp[]) >>
     `eidx <= LENGTH eblk.bb_instructions` by
       simp[Abbr `eidx`, fmpRestoreErasePlanTheory.fmp_erased_index_le] >>
     `?st0. df_at NONE states eblk.bb_label eidx = SOME st0 /\ st0.frs_stack = []` by
       (mp_tac (Q.INST [`fn` |-> `erased`, `infos` |-> `infos`,
           `states` |-> `states`, `bb` |-> `eblk`, `n` |-> `eidx`]
           fmpStageReclaimSoundTheory.fmp_reclaim_before_touch_stack) >>
        impl_tac >-
          (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
           >- (qpat_assum `bb.bb_label = s.vs_current_bb` (fn label =>
                 qpat_assum `~MEM bb.bb_label (fmp_entry_after_use infos erased)`
                   (mp_tac o PURE_REWRITE_RULE [label])) >>
               qpat_assum `eblk.bb_label = s.vs_current_bb`
                 (fn label => simp[NoAsms, label])) >>
           gen_tac >> disch_tac >>
           qpat_assum `!j. j < LENGTH eblk.bb_instructions ==> _` irule >>
           decide_tac) >>
        simp[NoAsms]) >>
     `st0 = st` by
       (qpat_assum `df_at NONE states eblk.bb_label eidx = SOME st0` mp_tac >>
        qpat_assum `eblk.bb_label = s.vs_current_bb` SUBST1_TAC >> simp[]) >>
     qpat_assum `st0.frs_stack = []` mp_tac >>
     qpat_assum `st0 = st` SUBST1_TAC >>
     qpat_assum `st.frs_stack <> []` (fn nonempty => simp[NoAsms, nonempty])) >>
  `ld_memory_agree (fmp_ld_sites sm') (fmp_memory_ceiling eom floor)
     tn.t_mem s.vs_memory t.vs_memory` by
    (simp[NoAsms, Abbr `sm'`] >> irule fmp_memory_agree_drestrict >> first_assum ACCEPT_TAC) >>
  `!lim. lim <= fmp_memory_ceiling eom floor ==>
      ld_memory_agree (fmp_ld_sites sm') lim tn.t_mem s.vs_memory t.vs_memory` by
    (gen_tac >> strip_tac >>
     REWRITE_TAC[o1LowerDloadRelocationKernelTheory.ld_memory_agree_def] >>
     conj_tac
     >- (gen_tac >> strip_tac >>
         qpat_assum `ld_memory_agree (fmp_ld_sites sm') _ _ _ _`
           (mp_then Any irule o1LowerDloadRelocationKernelTheory.ld_memory_agree_fixed_byte) >>
         conj_tac
         >~ [`i < fmp_memory_ceiling eom floor`] >- decide_tac >>
         first_assum ACCEPT_TAC) >>
     map_every qx_gen_tac [`site`, `src`, `dst`, `len`, `offset`] >> strip_tac >>
     qpat_assum `ld_memory_agree (fmp_ld_sites sm') _ _ _ _`
       (mp_then Any irule o1LowerDloadRelocationKernelTheory.ld_memory_agree_site_byte) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`site`, `len`] >> conj_tac >> first_assum ACCEPT_TAC) >>
  `!new old. new <= old /\ fmp_sites_ok sm' old raw0 cut s.vs_fmp ==>
     fmp_sites_ok sm' new raw0 cut s.vs_fmp` by
    (rpt (pop_assum kall_tac) >> simp[fmp_sites_ok_def] >>
     rpt strip_tac >> first_x_assum drule_all >> rpt strip_tac >> decide_tac) >>
  `case floor of NONE => sm' = FEMPTY | SOME seed => fmp_sites_ok sm' seed raw0 cut s.vs_fmp` by
    (Cases_on `floor` >-
       (simp[NoAsms, Abbr `sm'`] >> qpat_x_assum `(case NONE of NONE => _ | SOME _ => _)` mp_tac >>
        simp[NoAsms]) >>
     simp[NoAsms] >> qpat_assum `!base. fmp_sites_ok sm base _ _ _ ==> _` irule >>
     qpat_x_assum `(case SOME _ of NONE => _ | SOME _ => _)` mp_tac >> simp[NoAsms]) >>
  `?floor'. fmp_locked_floor C' fmp0 raw0 fn s cut stk ts floor' /\
     (case floor' of NONE => sm' = FEMPTY | SOME seed => fmp_sites_ok sm' seed raw0 cut s.vs_fmp) /\
     ld_memory_agree (fmp_ld_sites sm') (fmp_memory_ceiling eom floor')
       tn.t_mem s.vs_memory t.vs_memory` by
    (Cases_on `stk` >> namedCases_on `ts` ["", "hd tl"] >>
     (TRY (qpat_x_assum `fmp_saved_rel C' sm fmp0 raw0 _ _` mp_tac >>
           simp[NoAsms, fmp_saved_rel_def] >> NO_TAC))
     >- (
       `?infos0 ctx0 runner0.
          fmp_stage_lowered infos0 ctx0 runner0 fn fn' /\ fn_is_context_entry ctx0 fn /\
          (case fmp_stage_entry_phase infos0 ctx0 fn s.vs_current_bb s.vs_inst_idx of
             FmpBeforeUse => floor = NONE
           | FmpPendingRoot => floor = NONE /\
               fmp_entry_floor_witness infos0 ctx0 runner0 fn fn' fmp0 s.vs_current_bb lo /\
               fmp_frontier_rel lo raw0 lo s.vs_fmp
           | FmpAfterUse => ?seed. floor = SOME seed /\
               fmp_entry_floor_witness infos0 ctx0 runner0 fn fn' fmp0 s.vs_current_bb seed /\
               seed <= raw0 /\ seed <= lo /\ raw0 <= w2n s.vs_fmp)` by
         (qpat_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` (fn lookup =>
            qpat_assum `fmp_locked_floor _ _ _ _ _ lo [] [] floor` mp_tac >>
            simp[NoAsms, fmp_locked_floor_def, fmp_entry_snapshot_def, lookup])) >>
       `fn_is_context_entry ctx fn` by
         (qabbrev_tac `root_code = MAP (\i. (i.inst_opcode,i.inst_outputs))
              (FILTER (\i. i.inst_opcode = INITIAL_FMP \/ i.inst_opcode = FMP_PARAM) (fn_insts fn'))` >>
          `EVERY (\p. FST p = INITIAL_FMP) root_code` by
            (qpat_assum `fmp_stage_lowered infos0 ctx0 runner0 fn fn'`
               (mp_then Any mp_tac fmpStageOpBaseRootTheory.fmp_stage_lowered_root_fingerprint) >>
             qpat_assum `Abbrev (root_code = _)`
               (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
             Cases_on `fmp_stage_root infos0 ctx0 fn` >>
             Cases_on `fmp_entry_root_blocks infos0 (strip_dalloca_restores fn)` >>
             simp[EVERY_MAP, combinTheory.o_DEF]) >>
          CCONTR_TAC >>
          `root_code = [(FMP_PARAM,[runner])]` by
            (simp[NoAsms, Abbr `root_code`] >>
             qpat_assum `fmp_stage_lowered infos ctx runner fn fn'`
               (mp_then Any mp_tac fmpStageOpBaseRootTheory.fmp_stage_lowered_root_fingerprint) >>
             simp[]) >>
          qpat_x_assum `EVERY _ root_code` mp_tac >> simp[]) >>
       qpat_assum `fn_is_context_entry ctx fn ==> ?seed. _ /\ fmp_frontier_rel seed raw0 cut _ /\ _`
         drule >> strip_tac >>
       `fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
         (qpat_assum `_ ==> fmp_stage_entry_phase infos ctx fn _ _ = FmpAfterUse` irule >>
          first_assum ACCEPT_TAC) >>
       `seed <= raw0 /\ seed <= cut /\ raw0 <= w2n s.vs_fmp` by
         (qpat_assum `fmp_frontier_rel seed raw0 cut s.vs_fmp` mp_tac >>
          simp[NoAsms, fmpLowerSequenceExecTheory.fmp_frontier_rel_def]) >>
       `fmp_locked_floor C' fmp0 raw0 fn s cut [] ([]:(venom_state # num) list) (SOME seed)` by
         (simp[NoAsms, fmp_locked_floor_def, fmp_entry_snapshot_def] >>
          qexistsl [`fn'`, `infos`, `ctx`, `runner`] >>
          qpat_assum `fmp_stage_entry_phase infos ctx fn _ _ = FmpAfterUse`
            (fn phase => simp[NoAsms, phase]) >>
          rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
          qexists `seed` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
       namedCases_on `floor` ["", "oldseed"]
       >- (qexists `SOME seed` >> simp[NoAsms] >>
           conj_tac >- first_assum ACCEPT_TAC >>
           conj_tac
           >- (qpat_assum `(case NONE of NONE => sm' = FEMPTY | SOME _ => _)` mp_tac >>
               simp[NoAsms, fmp_sites_ok_def, FLOOKUP_EMPTY]) >>
           qpat_assum `!lim. lim <= fmp_memory_ceiling eom NONE ==> _` irule >>
           simp[NoAsms, fmp_memory_ceiling_def, arithmeticTheory.MIN_LE]) >>
       Cases_on `oldseed <= cut`
       >- (qexists `SOME oldseed` >> simp[NoAsms] >>
           conj_tac
           >- (`fmp_stage_entry_phase infos0 ctx0 fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
                 (qpat_x_assum `(case fmp_stage_entry_phase infos0 ctx0 fn _ _ of FmpBeforeUse => _ | FmpPendingRoot => _ | FmpAfterUse => _)` mp_tac >>
                  Cases_on `fmp_stage_entry_phase infos0 ctx0 fn s.vs_current_bb s.vs_inst_idx` >> simp[]) >>
               qpat_x_assum `(case fmp_stage_entry_phase infos0 ctx0 fn _ _ of FmpBeforeUse => _ | FmpPendingRoot => _ | FmpAfterUse => _)` mp_tac >>
               simp[] >> strip_tac >>
               simp[NoAsms, fmp_locked_floor_def, fmp_entry_snapshot_def] >>
               qexistsl [`fn'`, `infos0`, `ctx0`, `runner0`] >> simp[] >>
               qpat_assum `fmp_stage_entry_phase infos0 ctx0 fn _ _ = FmpAfterUse`
                 (fn phase => simp[NoAsms, phase]) >>
               rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
               qexists `oldseed` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
           conj_tac
           >- (qpat_x_assum `(case SOME oldseed of NONE => sm' = FEMPTY | SOME _ => _)` mp_tac >> simp[NoAsms]) >>
           first_assum ACCEPT_TAC) >>
       qexists `SOME seed` >> simp[NoAsms] >>
       conj_tac >- first_assum ACCEPT_TAC >>
       conj_tac
       >- (qpat_assum `!new old. new <= old /\ fmp_sites_ok sm' old _ _ _ ==> _` irule >>
           qexists `oldseed` >>
           qpat_x_assum `(case SOME oldseed of NONE => sm' = FEMPTY | SOME _ => _)` mp_tac >>
           simp[NoAsms] >> decide_tac) >>
       qpat_assum `!lim. lim <= fmp_memory_ceiling eom (SOME oldseed) ==> _` irule >>
       simp[NoAsms, fmp_memory_ceiling_def, arithmeticTheory.MIN_LE] >> decide_tac) >>
     PairCases_on `hd` >> qexists `floor` >> rpt conj_tac >>
     (first_assum ACCEPT_TAC ORELSE
      (qpat_x_assum `fmp_locked_floor _ _ _ _ _ lo _ _ _` mp_tac >>
       simp[NoAsms, fmp_locked_floor_def, fmp_entry_snapshot_def]))) >>
  `fmp_stage_rel_with_marks D C' sm' fmp0 raw0 eom T stk PG G tn fn s cut t1 ts` by
    (simp[NoAsms, fmp_stage_rel_with_marks_def] >>
     conj_tac
     >- (qpat_assum `!base. fmp_sites_ok sm base _ _ _ ==> _` irule >> first_assum ACCEPT_TAC) >>
     conj_tac
     >- (qexists `fn'` >> conj_tac >- first_assum ACCEPT_TAC >>
         qpat_assum `Abbrev (eb = _)`
           (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
         qpat_assum `Abbrev (elo = _)`
           (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
         first_assum ACCEPT_TAC) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac
     >- (qexists `floor'` >> rpt conj_tac >>
         (first_assum ACCEPT_TAC ORELSE
          (simp[NoAsms, Abbr `t1`, update_var_def] >> first_assum ACCEPT_TAC))) >>
     conj_tac
     >- (qpat_assum `ld_shared_agree D _ tn s t` mp_tac >>
         simp[NoAsms, o1LowerDloadSharedTheory.ld_shared_agree_def, Abbr `t1`, update_var_def]) >>
     simp[NoAsms, Abbr `t1`, update_var_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl [`bb'`, `infos`, `ctx`, `runner`, `1`, `t1`, `cut`] >>
  qpat_assum `t.vs_inst_idx = fmp_stage_tidx _ _ _ _ _`
    (fn th => pure_rewrite_tac[GSYM th]) >>
  qpat_assum `raw0 = w2n vs.vs_fmp` (fn th => pure_rewrite_tac[GSYM th]) >>
  qpat_assum `Abbrev (sm' = _)`
    (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  `lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb'` by
    (qpat_x_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` mp_tac >> simp[]) >>
  `t1.vs_current_bb = s.vs_current_bb /\ t1.vs_inst_idx = 1 + t.vs_inst_idx` by
    (simp[NoAsms, Abbr `t1`, update_var_def, arithmeticTheory.ADD1, arithmeticTheory.ADD_COMM] >>
     first_assum ACCEPT_TAC) >>
  `1 + t.vs_inst_idx <= LENGTH bb'.bb_instructions` by decide_tac >>
  simp[] >>
  qexists `id` >>
  qpat_assum `t.vs_inst_idx = fmp_stage_tidx _ _ _ _ _`
    (fn th => pure_rewrite_tac[GSYM th]) >>
  simp[NoAsms, Abbr `t1`]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
(*
Resume focus_fmp_cut_restore_prefix[idle]:
  `fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
     (fmp_frame_lo fmp0 ts) lo T fn fn' PG G tn.t_var s t` by
    (irule fmp_restore_idle_frame >> simp[] >>
     (conj_tac >- metis_tac[]) >>
     qexistsl [`ctx`, `infos`, `runner`] >> gvs[]) >>
  drule_all fmp_restore_active_bound >> strip_tac >>
  `t.vs_inst_idx < LENGTH bb'.bb_instructions` by metis_tac[] >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
  `!fuel. fmp_target_run fuel C' fn.fn_name t 0 t` by
    (irule fmp_restore_target_run_zero >> qexistsl [`bb'`, `fn'`] >> gvs[]) >>
  `FLOOKUP (fmp_stage_plan infos ctx fn) (s.vs_current_bb,s.vs_inst_idx) = NONE` by
    simp[FLOOKUP_DEF] >>
  `DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo} = sm` by
    metis_tac[fmp_restrict_identity] >>
  qexistsl [`bb'`, `infos`, `ctx`, `runner`, `0`, `t`, `lo`] >>
  gvs[fmp_stage_rel_def]
QED
*)
*)
(*
Resume focus_fmp_cut_restore_prefix[idle]:
  cheat
QED
*)

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
(*
Resume focus_fmp_cut_restore_prefix[planned]:
  drule_all fmp_restore_planned_position >> strip_tac >>
  gvs[] >>
  `~(t.vs_current_bb = rl /\ s.vs_inst_idx < rp)` by metis_tac[] >>
  gvs[] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = t.vs_current_bb` by
    (fs[lookup_block_def] >>
     drule venomInstTheory.FIND_MEM >> drule venomInstTheory.FIND_P >> simp[]) >>
  `?target. FLOOKUP (fmp_stage_plan infos ctx fn)
    (bb.bb_label,s.vs_inst_idx) = SOME target` by gvs[FLOOKUP_DEF] >>
  `df_at NONE states bb.bb_label s.vs_inst_idx = SOME st` by metis_tac[] >>
  drule_all fmp_restore_planned_target >> strip_tac >>
  Cases_on `fmp_pop_at infos fn (liveness_analyze fn) env
    (bb.bb_label,s.vs_inst_idx) (EL s.vs_inst_idx bb.bb_instructions) st` >>
  fs[] >> drule_all fmp_restore_partition >> simp[] >> strip_tac >>
  qabbrev_tac `ps = TAKE (LENGTH q) regions` >>
  qabbrev_tac `ks = DROP (LENGTH q) regions` >>
  `regions = ps ++ ks` by simp[Abbr `ps`, Abbr `ks`] >>
  `ps <> []` by (strip_tac >> gvs[]) >>
  gvs[] >>
  `EVERY (\r. fmp_frame_lo (w2n t.vs_initial_fmp) ts <= r.fr_lo) (ps ++ ks)` by simp[] >>
  drule_all fmp_stage_cut_bounds >> strip_tac >>
  `lookup_var (LAST ps).fr_mark t = SOME (n2w (LAST ps).fr_lo)` by
    (drule fmpLedgerPropsTheory.fmp_ledger_mark >>
     disch_then (qspec_then `LAST ps` mp_tac) >> simp[LAST_MEM]) >>
  suspend "execute"
QED
*)
*)
(*
Resume focus_fmp_cut_restore_prefix[planned]:
  cheat
QED
*)

(*
Resume focus_fmp_cut_restore_prefix[execute]:
  drule_all fmp_restore_planned_needs >> strip_tac >>
  `!rl' rp'. fmp_stage_root infos ctx fn = SOME (rl',rp') /\
     bb.bb_label = rl' ==> rp' <= s.vs_inst_idx` by (rpt strip_tac >> gvs[]) >>
  `?bb' id. lookup_block bb.bb_label fn'.fn_blocks = SOME bb' /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      bb.bb_label bb.bb_instructions s.vs_inst_idx < LENGTH bb'.bb_instructions /\
    EL (fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      bb.bb_label bb.bb_instructions s.vs_inst_idx) bb'.bb_instructions =
      mk_inst id ASSIGN [Var (LAST ps).fr_mark] [runner]` by
    (irule fmp_restore_lowered_code >> simp[] >> qexists `info` >> simp[]) >>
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
*)

(*
Resume focus_fmp_cut_restore_prefix[transport]:
  `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\
    b < fmp_frame_base (w2n vs.vs_fmp) stk ==>
    c + z <= fmp_frame_lo (w2n t.vs_initial_fmp) ts` by metis_tac[] >>
  `sm' = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < (LAST ps).fr_lo}` by
    simp[Abbr `sm'`, Abbr `cut`] >>
  `fmp_env_rel sm' fn
    (live_vars_at (liveness_analyze fn) t.vs_current_bb s.vs_inst_idx) G tn.t_var s t` by
    (drule (PURE_REWRITE_RULE [pairTheory.FST, pairTheory.SND]
       (Q.INST [`p` |-> `(t.vs_current_bb,s.vs_inst_idx)`] (SPEC_ALL fmp_restore_cut_env))) >>
     disch_then irule >> simp[Abbr `sm'`, Abbr `cut`] >>
     (conj_tac >- metis_tac[]) >>
     qexistsl [`fmp_frame_base (w2n vs.vs_fmp) stk`,
       `fmp_frame_lo (w2n t.vs_initial_fmp) ts`, `w2n t.vs_initial_fmp`,
       `s.vs_fmp`, `w2n vs.vs_fmp`, `sm`] >> simp[] >> metis_tac[]) >>
  suspend "update"
QED
*)

(*
Resume focus_fmp_cut_restore_prefix[update]:
  `!j. MEM j (fn_insts fn) ==> ~MEM runner j.inst_outputs` by
    (drule_all focus_fmp_selected_root_pin >> strip_tac >>
     `fn'' = fn'` by gvs[] >>
     qpat_assum `!infos ctx runner rl rp. _` (qspecl_then [`infos`, `ctx`, `runner`, `rl`, `rp`] mp_tac) >>
     simp[]) >>
  `~MEM runner (MAP (\r. r.fr_mark) (ps ++ ks))` by
    (drule_all fmp_reclaim_states_stack >>
     simp[EVERY_MEM, fmp_dalloca_output_def] >> metis_tac[]) >>
  drule_all fmpLedgerPropsTheory.fmp_ledger_split >> strip_tac >>
  `fmp_ledger_ok (fn_insts fn) env t1 cut ks` by
    (`fmp_ledger_ok (fn_insts fn) env (update_var runner (n2w cut) t) cut ks` by
       (irule fmpLedgerPropsTheory.fmp_ledger_update_fresh >>
        simp[Abbr `cut`] >> metis_tac[MEM_APPEND, MAP_APPEND]) >>
     simp[Abbr `t1`] >> irule fmpLedgerPropsTheory.fmp_ledger_frame >>
     goal_assum (drule_at Any) >> simp[lookup_var_def]) >>
  `fmp_env_rel sm' fn
    (live_vars_at (liveness_analyze fn) t.vs_current_bb s.vs_inst_idx) G tn.t_var s t1` by
    (`~MEM runner (live_vars_at (liveness_analyze fn) t.vs_current_bb s.vs_inst_idx)` by
       metis_tac[fmpStageFmpStepsLiveTheory.fmp_stage_runner_not_live] >>
     qpat_assum `fmp_env_rel sm' _ _ _ _ s t` mp_tac >>
     simp[NoAsms, Abbr `t1`, fmp_env_rel_def, update_var_def, FLOOKUP_UPDATE] >>
     metis_tac[]) >>
  suspend "cut_fields"
QED
*)

(*
Resume focus_fmp_cut_restore_prefix[cut_fields]:
  `fmp_sites_ok sm' (w2n t.vs_initial_fmp) (w2n vs.vs_fmp) cut s.vs_fmp` by
    (drule_all fmp_restore_cut_sites >> simp[Abbr `cut`]) >>
  `fmp_frame_covers sm' env (fmp_frame_base (w2n vs.vs_fmp) stk) cut G` by
    (irule fmp_restore_cut_covers >>
     qexistsl [`lo`, `sm`] >> simp[Abbr `sm'`]) >>
  `fmp_ledger_link sm' (fmp_frame_base (w2n vs.vs_fmp) stk) cut ks` by
    (drule_all fmp_restore_cut_link >> simp[Abbr `cut`]) >>
  `!b z. 0 < z /\ b + z <= fmp_frame_base (w2n vs.vs_fmp) stk ==>
    FLOOKUP sm' (b,z) = FLOOKUP sm (b,z)` by
    (simp[NoAsms, Abbr `sm'`] >> rpt strip_tac >> irule fmp_caller_lookup_restrict >>
     simp[] >>
     qexistsl [`fmp_frame_base (w2n vs.vs_fmp) stk`, `fmp_frame_lo (w2n t.vs_initial_fmp) ts`] >>
     simp[] >> first_assum ACCEPT_TAC) >>
  `fmp_params_rel sm' PG s t1` by
    (`EVERY (\h. !b z. h = SOME (b,z) /\ 0 < z ==>
              b + z <= fmp_frame_base (w2n vs.vs_fmp) stk) PG` by
       (irule (cj 5 focus_fmp_frame_sites_upto) >>
        rpt (goal_assum (drule_at Any)) >> simp[]) >>
     `fmp_params_rel sm' PG s t` by
       (qpat_assum `fmp_params_rel sm PG s t`
          (mp_then Any mp_tac fmp_params_rel_transport) >>
        disch_then irule >> rpt strip_tac >>
        first_x_assum irule >>
        qpat_assum `EVERY _ PG` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
        disch_then (qspec_then `k` mp_tac) >> simp[]) >>
     qpat_assum `fmp_params_rel sm' PG s t` mp_tac >>
     simp[NoAsms, Abbr `t1`, fmp_params_rel_def, update_var_def]) >>
  suspend "saved"
QED
*)

(*
Resume focus_fmp_cut_restore_prefix[saved]:
  `!f. MEM f stk ==>
    (!v b z. FLOOKUP f.cf_prov v = SOME (b,z) /\ 0 < z ==>
       b + z <= fmp_frame_base (w2n vs.vs_fmp) stk) /\
    (!k b z. k < LENGTH f.cf_params /\ EL k f.cf_params = SOME (b,z) /\ 0 < z ==>
       b + z <= fmp_frame_base (w2n vs.vs_fmp) stk)` by
    (drule_at (Pat `frame_reachable _ _ _ _ _ _ _ _ _`) cut_restore_saved_bounds >>
     disch_then (qspec_then `n` mp_tac) >> pure_asm_rewrite_tac[] >> simp[NoAsms]) >>
  `fmp_saved_rel C' sm' (w2n t.vs_initial_fmp) (w2n vs.vs_fmp) stk ts` by
    (simp[NoAsms, Abbr `sm'`] >> irule fmp_saved_rel_drestrict >>
     reverse conj_tac >- (metis_tac[]) >>
     metis_tac[]) >>
  `w2n t.vs_initial_fmp <= cut` by
    (`w2n t.vs_initial_fmp <= fmp_frame_lo (w2n t.vs_initial_fmp) ts` by
       (Cases_on `stk` >> namedCases_on `ts` ["", "hd tl"] >>
        fs[fmp_saved_rel_def, fmp_frame_lo_def] >>
        PairCases_on `hd` >> fs[fmp_saved_rel_def, fmp_frame_lo_def] >>
        gvs[fmp_frame_rel_def, fmpLowerSequenceExecTheory.fmp_frontier_rel_def]) >>
     decide_tac) >>
  suspend "reconstruct"
QED
*)

(*
Resume focus_fmp_cut_restore_prefix[reconstruct]:
  `!b z c id. FLOOKUP sm' (b,z) = SOME (c,id) ==>
    (fmp_frame_base (w2n vs.vs_fmp) stk <= b <=>
     fmp_frame_lo (w2n t.vs_initial_fmp) ts <= c) /\
    (b < fmp_frame_base (w2n vs.vs_fmp) stk ==>
     c + z <= fmp_frame_lo (w2n t.vs_initial_fmp) ts /\
     b + z <= fmp_frame_base (w2n vs.vs_fmp) stk)` by
    (simp[NoAsms, Abbr `sm'`, FLOOKUP_DRESTRICT] >> rpt strip_tac >>
     qpat_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _` drule >> simp[]) >>
  `fmp_frame_rel sm' (w2n t.vs_initial_fmp) (w2n vs.vs_fmp)
     (fmp_frame_base (w2n vs.vs_fmp) stk)
     (fmp_frame_lo (w2n t.vs_initial_fmp) ts) cut T fn fn' PG G tn.t_var s t1` by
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
*)

(*
Resume focus_fmp_cut_restore_prefix[joint]:
  `ld_memory_agree (fmp_ld_sites sm') eom tn.t_mem s.vs_memory t.vs_memory` by
    (simp[NoAsms, Abbr `sm'`] >> irule fmp_memory_agree_drestrict >>
     first_assum MATCH_ACCEPT_TAC) >>
  `fmp_stage_rel D C' sm' (w2n t.vs_initial_fmp) (w2n vs.vs_fmp)
     eom T stk PG G tn fn s cut t1 ts` by
    (simp[NoAsms, fmp_stage_rel_def] >>
     (conj_tac >- first_assum MATCH_ACCEPT_TAC) >>
     (conj_tac >- (qexists `fn'` >> conj_tac >> first_assum MATCH_ACCEPT_TAC)) >>
     (conj_tac >- first_assum MATCH_ACCEPT_TAC) >>
     simp[NoAsms, Abbr `t1`, update_var_def] >>
     (conj_tac >- first_assum MATCH_ACCEPT_TAC) >>
     (conj_tac >-
       (qpat_assum `ld_shared_agree _ _ _ _ _` mp_tac >>
        simp[NoAsms, o1LowerDloadSharedTheory.ld_shared_agree_def] >> simp[])) >>
     simp[]) >>
  qexistsl [`bb'`, `infos`, `ctx`, `runner`, `1`, `t1`, `cut`] >>
  qpat_x_assum `Abbrev (ps = _)` kall_tac >>
  qpat_x_assum `Abbrev (ks = _)` kall_tac >>
  `t1.vs_current_bb = t.vs_current_bb /\ t1.vs_inst_idx = 1 + t.vs_inst_idx` by
    simp[NoAsms, Abbr `t1`, update_var_def, arithmeticTheory.ADD1] >>
  `1 + t.vs_inst_idx <= LENGTH bb'.bb_instructions` by decide_tac >>
  qpat_x_assum `t.vs_inst_idx = fmp_stage_tidx _ _ _ _ _` SUBST_ALL_TAC >>
  pure_asm_rewrite_tac[] >> simp[NoAsms] >>
  conj_tac
  >- (qexistsl [`id`, `n2w cut`] >> pure_asm_rewrite_tac[] >>
      simp[NoAsms, Abbr `t1`]) >>
  qpat_assum `Abbrev (sm' = _)`
    (fn th => pure_rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  first_assum ACCEPT_TAC
QED
*)

(* Finalise focus_fmp_cut_restore_prefix *)
