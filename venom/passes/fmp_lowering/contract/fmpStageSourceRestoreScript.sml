Theory fmpStageSourceRestore
Ancestors
  fmpStageRelWithMarks fmpStageControl fmpStageOpBase
  fmpStageDallocaInput fmpStageDallocaFrontier fmpStageFmpStepsInvokePosition
  fmpStageFmpStepsLedgerRestrict fmpStageFmpStepsLedgerSaved
  fmpSourceRestoreCertificate fmpSourceSiteCuts fmpRestoreEraseCertified
  fmpRestoreEraseProps fmpStageReclaimSound fmpStageRel fmpAliasProps
  fmpLowerSequenceExec fmpEntryRootPhase fmpLedgerProps
  o1LowerDloadRelocationKernel o1LowerDloadShared o1PassContract
  contextActiveInstProps venomState venomExecProofs venomWf
  indexedLists words finite_map list

Triviality fmp_source_restore_cut_lookup:
  sm' = DRESTRICT sm {key | FST key + SND key <= w2n a /\
                            sm ' key <> (r.fr_lo,r.fr_site)} ==>
  (FLOOKUP sm' (b,z) = SOME (c,id) <=>
   FLOOKUP sm (b,z) = SOME (c,id) /\ b+z <= w2n a /\
   (c,id) <> (r.fr_lo,r.fr_site))
Proof
  strip_tac >> gvs[] >>
  Cases_on `(b,z) IN FDOM sm` >>
  simp[FLOOKUP_DEF, DRESTRICT_DEF] >>
  Cases_on `sm ' (b,z) = (c,id)` >> gvs[]
QED

Triviality fmp_source_restore_cut_map:
  fmp_sites_ok sm fmp0 raw0 lo raw /\
  sm' = DRESTRICT sm {key | FST key + SND key <= w2n a /\
                            sm ' key <> (r.fr_lo,r.fr_site)} ==>
  fmp_sites_ok sm' fmp0 raw0 lo a /\
  (!b z. FLOOKUP sm' (b,z) <> SOME (r.fr_lo,r.fr_site))
Proof
  strip_tac >> drule fmp_source_restore_cut_lookup >>
  disch_then (fn th => simp[th, fmp_sites_ok_def]) >>
  fs[fmp_sites_ok_def] >> metis_tac[]
QED

Triviality fmp_source_restore_retains_live:
  fmp_sites_ok sm fmp0 raw0 lo raw /\
  fmp_frame_covers sm env eb lo (DRESTRICT G (set live)) /\
  (~fmp_allocation_live env (fn_insts fn) live r.fr_site) /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < eb ==> c + z <= elo) /\
  elo <= r.fr_lo /\
  (!v b z. MEM v live /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==> b+z <= w2n (a:256 word)) /\
  sm' = DRESTRICT sm {key | FST key + SND key <= w2n a /\
                            sm ' key <> (r.fr_lo,r.fr_site)} /\
  MEM v live /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
  FLOOKUP sm' (b,z) = FLOOKUP sm (b,z)
Proof
  strip_tac >>
  `b+z <= w2n a` by metis_tac[] >>
  Cases_on `FLOOKUP sm (b,z)` >- simp[FLOOKUP_DRESTRICT] >>
  rename1 `FLOOKUP sm (b,z) = SOME site` >> PairCases_on `site` >>
  qsuff_tac `(site0,site1) <> (r.fr_lo,r.fr_site)`
  >- (strip_tac >> gvs[FLOOKUP_DRESTRICT, FLOOKUP_DEF]) >>
  strip_tac >> gvs[] >>
  `eb <= b` by (CCONTR_TAC >> res_tac >> decide_tac) >>
  `r.fr_lo < lo` by
    (qpat_assum `fmp_sites_ok _ _ _ _ _` (strip_assume_tac o SRULE [fmp_sites_ok_def]) >>
     qpat_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _` drule >>
     strip_tac >> decide_tac) >>
  `MEM r.fr_site (fmp_bases env v)` by
    (qpat_assum `fmp_frame_covers _ _ _ _ _`
       (mp_tac o SRULE [fmp_frame_covers_def, FLOOKUP_DRESTRICT]) >>
     disch_then (qspecl_then [`v`,`b`,`z`,`r.fr_lo`,`r.fr_site`] mp_tac) >>
     simp[]) >>
  metis_tac[fmp_allocation_live_variable]
QED


Triviality source_restore_certified_at:
  fmp_stage_lowered infos ctx runner fn fn' /\
  MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
  (EL idx bb.bb_instructions).inst_opcode = SETFMP ==>
  ?block. oEL block fn.fn_blocks = SOME bb /\
          MEM (block,idx) (certified_dalloca_restores infos fn)
Proof
  strip_tac >>
  qpat_x_assum `MEM bb fn.fn_blocks`
    (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qexists `n` >> simp[oEL_THM] >>
  irule fmp_erased_restore_certified >> fs[fmp_stage_lowered_def]
QED

Triviality source_restore_real_root:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = SETFMP ==>
  IS_SOME (fmp_stage_root infos ctx fn) /\ fmp_stage_roots infos ctx fn <> []
Proof
  strip_tac >> drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  `MEM alloc (fn_insts fn)` by
    (qpat_assum `FILTER _ (fn_insts fn) = [alloc]` (mp_tac o AP_TERM ``MEM (alloc:instruction)``) >>
     simp[MEM_FILTER]) >>
  drule_all fmp_dalloca_lowered_needs >> strip_tac >>
  drule_all fmp_stage_root_exists >> strip_tac >> simp[] >>
  Cases_on `fn_is_context_entry ctx fn` >-
    (`IS_SOME (fmp_stage_root infos ctx fn)` by simp[] >>
     drule_all fmp_stage_entry_roots_defined >> strip_tac >>
     drule fmp_entry_roots_nonempty >> simp[fmp_stage_roots_def]) >>
  simp[fmp_stage_roots_def]
QED

Triviality source_restore_below_frame:
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < eb ==> c+z <= elo) /\
  elo <= r.fr_lo /\ eb <= w2n (a:256 word) /\ 0 < z /\ b+z <= eb ==>
  FLOOKUP (DRESTRICT sm {key | FST key + SND key <= w2n a /\
                              sm ' key <> (r.fr_lo,r.fr_site)}) (b,z) =
  FLOOKUP sm (b,z)
Proof
  strip_tac >>
  Cases_on `FLOOKUP sm (b,z)` >- simp[FLOOKUP_DRESTRICT] >>
  rename1 `FLOOKUP sm (b,z) = SOME site` >> PairCases_on `site` >>
  `b < eb /\ b+z <= w2n a` by decide_tac >>
  res_tac >>
  `site0 <> r.fr_lo` by decide_tac >>
  gvs[FLOOKUP_DRESTRICT, FLOOKUP_DEF]
QED

Triviality marked_frame_restrict:
  fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo restored fn fn' PG G tv s t /\
  (!v x b z. FLOOKUP s.vs_vars v = SOME x /\
     MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
       s.vs_current_bb
       (fmp_erased_index
         (case lookup_block s.vs_current_bb fn.fn_blocks of
            SOME bb => bb.bb_instructions | NONE => []) s.vs_inst_idx)) /\
     ~retpc_var fn v /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
     FLOOKUP (DRESTRICT sm keep) (b,z) = FLOOKUP sm (b,z)) /\
  (!k b z. k < LENGTH s.vs_params /\ k < LENGTH PG /\
     EL k PG = SOME (b,z) /\ 0 < z ==>
     FLOOKUP (DRESTRICT sm keep) (b,z) = FLOOKUP sm (b,z)) ==>
  fmp_frame_rel_with_marks (DRESTRICT sm keep) fmp0 raw0 eb elo lo restored
    fn fn' PG G tv s t
Proof
  rw[fmp_frame_rel_with_marks_def] >>
  `!b z c id. FLOOKUP (DRESTRICT sm keep) (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)` by
    (simp[FLOOKUP_DRESTRICT, AllCaseEqs()] >> rpt strip_tac >> res_tac >> simp[]) >>
  `!b z c id. FLOOKUP (DRESTRICT sm keep) (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo)` by
    (rpt strip_tac >> res_tac >> simp[]) >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >> simp[] >>
  conj_tac >- (irule fmp_env_rel_transport >> metis_tac[]) >>
  conj_tac >- (irule fmp_params_rel_transport >> metis_tac[]) >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[]
  >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[fmp_frame_covers_drestrict] >>
  IF_CASES_TAC >> gvs[] >>
  qexists `regions` >> simp[fmp_ledger_link_drestrict] >>
  Cases_on `fn_is_context_entry ctx fn` >> gvs[]
  >- (qexists `seed` >> simp[] >>
      fs[fmp_stage_frontier_def, FLOOKUP_DRESTRICT, AllCaseEqs()] >> metis_tac[]) >>
  fs[fmp_stage_frontier_def, FLOOKUP_DRESTRICT, AllCaseEqs()] >> metis_tac[]
QED

Theorem fmp_saved_rel_with_marks_drestrict:
  fmp_saved_rel_with_marks C' sm fmp0 raw0 stk ts /\
  (!f v x b z. MEM f stk /\ FLOOKUP f.cf_state.vs_vars v = SOME x /\
     MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores f.cf_fn))
       f.cf_state.vs_current_bb
       (fmp_erased_index
         (case lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks of
            SOME bb => bb.bb_instructions | NONE => []) f.cf_state.vs_inst_idx)) /\
     ~retpc_var f.cf_fn v /\ FLOOKUP f.cf_prov v = SOME (b,z) /\
     0 < z ==> FLOOKUP (DRESTRICT sm keep) (b,z) = FLOOKUP sm (b,z)) /\
  (!f k b z. MEM f stk /\ k < LENGTH f.cf_state.vs_params /\
     k < LENGTH f.cf_params /\ EL k f.cf_params = SOME (b,z) /\
     0 < z ==> FLOOKUP (DRESTRICT sm keep) (b,z) = FLOOKUP sm (b,z)) ==>
  fmp_saved_rel_with_marks C' (DRESTRICT sm keep) fmp0 raw0 stk ts
Proof
  qid_spec_tac `ts` >> Induct_on `stk` >>
  Cases_on `ts` >> simp[fmp_saved_rel_with_marks_def] >>
  rpt strip_tac >> rename1 `fmp_saved_rel_with_marks _ _ _ _ (_ :: _) (saved :: _)` >>
  PairCases_on `saved` >> gvs[fmp_saved_rel_with_marks_def] >>
  conj_tac
  >- (irule marked_frame_restrict >> metis_tac[]) >>
  first_x_assum irule >> metis_tac[MEM]
QED

Triviality source_restore_locked_floor:
  fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\ raw0 <= w2n a /\
  (!fn' infos ctx runner.
     lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
     fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn ==>
     fmp_stage_entry_phase infos ctx fn s.vs_current_bb (SUC s.vs_inst_idx) =
     fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx) ==>
  fmp_locked_floor C' fmp0 raw0 fn
    (s with <|vs_fmp := a; vs_inst_idx := SUC s.vs_inst_idx|>) lo stk ts floor
Proof
  strip_tac >> Cases_on `stk` >> Cases_on `ts` >>
  fs[fmp_locked_floor_def, fmp_entry_snapshot_def]
  >- (gvs[] >> qexistsl_tac [`infos`, `ctx`, `runner`] >> simp[] >>
      first_x_assum drule_all >> disch_then SUBST1_TAC >>
      Cases_on `fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx` >>
      fs[fmp_frontier_rel_def])
  >- (rename1 `fmp_entry_snapshot _ _ _ [] (saved::_) = _` >>
      PairCases_on `saved` >> fs[fmp_entry_snapshot_def]) >>
  rename1 `fmp_entry_snapshot _ _ _ (_::_) (saved::_) = _` >>
  PairCases_on `saved` >> fs[fmp_entry_snapshot_def] >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >> simp[]
QED

Triviality source_restore_frame:
  wf_function fn /\ fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\
  active_inst fn inst s /\ inst.inst_opcode = SETFMP /\
  raw0 <= fmp_frame_base raw0 stk /\
  EVERY (\h. !b z. h = SOME (b,z) /\ 0 < z ==>
            b + z <= fmp_frame_base raw0 stk) PG /\
  (!fn' infos ctx runner rl rp.
     lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
     fmp_stage_lowered infos ctx runner fn fn' /\
     fmp_stage_root infos ctx fn = SOME (rl,rp) /\ fn_is_context_entry ctx fn ==>
     entry_fn_no_params fn) /\
  (!infos env states bb.
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
     fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states ==>
     ?st. df_at NONE states s.vs_current_bb
            (fmp_erased_index bb.bb_instructions s.vs_inst_idx) = SOME st /\
          fmp_source_site_cuts (strip_dalloca_restores fn) env
            (fmp_frame_base raw0 stk)
            (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
              s.vs_current_bb
              (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) G s st.frs_stack) /\
  step_inst k C inst s = OK s1 /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_frame_rel_with_marks sm fmp0 raw0 (fmp_frame_base raw0 stk)
    elo lo F fn fn' PG G tn.t_var s t /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp ==>
  ?r a. inst.inst_operands = [Var r.fr_mark] /\ inst.inst_outputs = [] /\
    lookup_var r.fr_mark s = SOME a /\ raw0 <= w2n a /\
    fmp_frame_rel_with_marks
      (DRESTRICT sm {key | FST key + SND key <= w2n a /\
                           sm ' key <> (r.fr_lo,r.fr_site)})
      fmp0 raw0 (fmp_frame_base raw0 stk) elo lo F fn fn' PG G tn.t_var
      (s with <|vs_fmp := a; vs_inst_idx := SUC s.vs_inst_idx|>) t /\
    (!b z. 0 < z /\ b+z <= fmp_frame_base raw0 stk ==>
       FLOOKUP (DRESTRICT sm {key | FST key + SND key <= w2n a /\
                                    sm ' key <> (r.fr_lo,r.fr_site)}) (b,z) =
       FLOOKUP sm (b,z))
Proof
  strip_tac >>
  `MEM inst (fn_insts fn)` by
    (irule contextActiveInstPropsTheory.active_inst_mem_fn_insts >>
     qexists_tac `s` >> first_assum ACCEPT_TAC) >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (qpat_assum `active_inst fn inst s`
       (strip_assume_tac o REWRITE_RULE [contextCodegenRelTheory.active_inst_def]) >>
     qexists `bb` >> simp[] >>
     metis_tac[venomExecProofsTheory.wf_lookup_block]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `fmp_frame_rel_with_marks _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_frame_rel_with_marks_def, LET_THM]) >>
  drule_all source_restore_real_root >> strip_tac >>
  `?rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp)` by
    fs[optionTheory.IS_SOME_EXISTS, pairTheory.EXISTS_PROD] >>
  `fn_is_context_entry ctx fn ==> entry_fn_no_params fn` by
    (strip_tac >>
     qpat_assum `!fn' infos ctx runner rl rp. _ ==> entry_fn_no_params fn`
       (qspecl_then [`fn'`, `infos`, `ctx`, `runner`, `rl`, `rp`] mp_tac) >>
     simp[]) >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = SETFMP` by simp[] >>
  drule_all source_restore_certified_at >> strip_tac >>
  drule fmp_certified_restore_point >> strip_tac >>
  `fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
   fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states` by simp[] >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by
    fs[fmp_stage_lowered_def] >>
  drule_all fmp_source_restore_head >> strip_tac >>
  drule_all fmp_stage_source_restore_index >> strip_tac >>
  qpat_x_assum `case fmp_stage_roots infos ctx fn of [] => _ | _ => _` mp_tac >>
  Cases_on `fmp_stage_roots infos ctx fn` >> fs[] >> strip_tac >>
  `st' = st` by gvs[] >>
  pop_assum SUBST_ALL_TAC >>
  `~fmp_stage_before_root infos ctx fn t.vs_current_bb s.vs_inst_idx` by
    (strip_tac >> gvs[]) >>
  qpat_x_assum `if fmp_stage_before_root infos ctx fn _ _ then _ else _` mp_tac >>
  simp[] >> strip_tac >>
  `?r rest. regions = r::rest /\ r.fr_mark = m` by
    (Cases_on `regions` >> fs[]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `live = live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)` >>
  `fmp_mark_dead (fn_insts (strip_dalloca_restores fn)) env live m` by
    gvs[Abbr `live`] >>
  `fmp_dalloca_query (fn_insts (strip_dalloca_restores fn)) env m = SOME r.fr_site` by
    fs[fmp_ledger_ok_def, fmpStageDallocaFrontierTheory.fmp_dalloca_query_strip] >>
  `~fmp_allocation_live env (fn_insts (strip_dalloca_restores fn)) live r.fr_site` by
    fs[fmpReclaimDefsTheory.fmp_mark_dead_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by simp[] >>
  qpat_x_assum `!infos states. fmp_reclaim_states infos _ = SOME states ==> ?st. _`
    (qspecl_then [`infos`, `states`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `fmp_source_site_cuts (strip_dalloca_restores fn) env
      (fmp_frame_base raw0 stk) live G s (m::ms)` by
    gvs[Abbr `live`] >>
  `?a. lookup_var m s = SOME a /\ fmp_frame_base raw0 stk <= w2n a /\
     !v b z. MEM v live /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==> b+z <= w2n a` by
    (drule_all fmp_source_cuts_dead_head >> simp[]) >>
  pop_assum strip_assume_tac >>
  `inst.inst_operands = [Var m] /\ inst.inst_outputs = []` by gvs[] >>
  qexistsl_tac [`r`, `a`] >> simp[] >>
  drule_all fmp_source_restore_effect >> strip_tac >>
  `raw0 <= w2n a` by decide_tac >>
  simp[] >>
  `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < fmp_frame_base raw0 stk ==>
       c+z <= elo` by
    (rpt strip_tac >>
     qpat_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> (_ <=> _) /\ _`
       (drule_then mp_tac) >> simp[]) >>
  reverse conj_asm2_tac >-
    (rpt strip_tac >>
     mp_tac (Q.INST [`elo` |-> `elo`, `eb` |-> `fmp_frame_base raw0 stk`]
       source_restore_below_frame) >>
     fs[] >> impl_tac >- gvs[] >> simp[]) >>
  qabbrev_tac `keep = {key | FST key + SND key <= w2n a /\
                            sm ' key <> (r.fr_lo,r.fr_site)}` >>
  `fmp_env_rel sm fn live G tn.t_var s t` by
    gvs[Abbr `live`] >>
  `fmp_frame_covers sm env (fmp_frame_base raw0 stk) lo (DRESTRICT G (set live))` by
    gvs[Abbr `live`] >>
  `fmp_env_rel (DRESTRICT sm keep) fn live G tn.t_var s t` by
    (irule fmp_env_rel_transport >> qexists `sm` >> simp[] >>
     map_every qx_gen_tac [`live_var`, `x`, `b`, `z`] >> strip_tac >>
     mp_tac (Q.INST [
       `v` |-> `live_var`, `fn` |-> `strip_dalloca_restores fn`,
       `sm'` |-> `DRESTRICT sm keep`, `raw` |-> `s.vs_fmp`,
       `eb` |-> `fmp_frame_base raw0 stk`]
       fmp_source_restore_retains_live) >>
     fs[Abbr `keep`] >> impl_tac
     >- (conj_tac >- gvs[Abbr `live`] >> rpt strip_tac >> res_tac >> gvs[]) >>
     simp[]) >>
  `fmp_params_rel (DRESTRICT sm keep) PG s t` by
    (irule fmp_params_rel_transport >> qexists `sm` >> simp[] >>
     rpt strip_tac >>
     qpat_assum `EVERY _ PG` (mp_tac o SRULE [EVERY_MEM]) >>
     disch_then (qspec_then `EL k' PG` mp_tac) >>
     simp[EL_MEM] >> metis_tac[]) >>
  `s1 = (s with vs_fmp := a)` by
    (qpat_assum `!tn PG G. s1 = _ /\ _`
       (qspecl_then [`tn`, `PG`, `G`] mp_tac) >> simp[]) >>
  `!seed base. fmp_ledger_source_marks seed base s (r::rest) ==>
       fmp_frontier_rel seed base r.fr_lo a /\
       fmp_ledger_source_marks seed base
         (s with <|vs_fmp := a; vs_inst_idx := SUC s.vs_inst_idx|>) (r::rest)` by
    (map_every qx_gen_tac [`floor_value`, `raw_start`] >> strip_tac >>
     mp_tac (Q.INST [`seed` |-> `floor_value`, `raw_base` |-> `raw_start`, `i` |-> `inst`, `rs` |-> `rest`,
       `fuel` |-> `k`, `t` |-> `s1`] fmp_source_restore_mark) >>
     fs[]) >>
  `!b z. FLOOKUP (DRESTRICT sm keep) (b,z) <> SOME (r.fr_lo,r.fr_site)` by
    (simp[Abbr `keep`, FLOOKUP_DRESTRICT, FLOOKUP_DEF] >>
     rpt gen_tac >> BasicProvers.EVERY_CASE_TAC >> gvs[]) >>
  `!seed base. fmp_ledger_source_marks seed base s (r::rest) ==>
       fmp_stage_frontier infos fn (strip_dalloca_restores fn) env live
         (DRESTRICT sm keep) seed base lo (r::rest) a` by
    (rpt strip_tac >>
     simp[fmp_stage_frontier_def] >> disj2_tac >>
     qexistsl_tac [`block'`, `s.vs_inst_idx`] >>
     fs[venomInstTheory.get_instruction_def, oEL_THM]) >>
  simp[fmp_frame_rel_with_marks_def] >> qexistsl_tac [`infos`, `ctx`, `runner`] >>
  gvs[lookup_var_def, fmp_frame_covers_drestrict, fmp_ledger_link_drestrict,
      fmp_env_rel_def, fmp_params_rel_def, Abbr `live`] >>
  conj_tac >-
    (simp[FLOOKUP_DRESTRICT, AllCaseEqs()] >> rpt strip_tac >> res_tac >> simp[]) >>
  qexists `r::rest` >> simp[fmp_ledger_link_drestrict] >>
  Cases_on `fn_is_context_entry ctx fn` >> fs[]
  >- (qexists `seed` >> simp[] >> res_tac >> simp[]) >>
  res_tac >> simp[]
QED

Theorem fmp_stage_source_restore_stutter_at:
  wf_function fn /\ fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\
  active_inst fn inst s /\ inst.inst_opcode = SETFMP /\
  raw0 <= fmp_frame_base raw0 stk /\
  EVERY (\h. !b z. h = SOME (b,z) /\ 0 < z ==>
            b + z <= fmp_frame_base raw0 stk) PG /\
  (!fn' infos ctx runner rl rp.
     lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
     fmp_stage_lowered infos ctx runner fn fn' /\
     fmp_stage_root infos ctx fn = SOME (rl,rp) /\ fn_is_context_entry ctx fn ==>
     entry_fn_no_params fn) /\
  (!infos env states bb.
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
     fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states ==>
     ?st. df_at NONE states s.vs_current_bb
            (fmp_erased_index bb.bb_instructions s.vs_inst_idx) = SOME st /\
          fmp_source_site_cuts (strip_dalloca_restores fn) env
            (fmp_frame_base raw0 stk)
            (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
              s.vs_current_bb
              (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) G s st.frs_stack) /\
  (!f. MEM f stk ==>
     (!v b z. FLOOKUP f.cf_prov v = SOME (b,z) /\ 0 < z /\
        MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores f.cf_fn))
          f.cf_state.vs_current_bb
          (fmp_erased_index
            (case lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks of
               SOME bb => bb.bb_instructions | NONE => []) f.cf_state.vs_inst_idx)) ==>
        b + z <= fmp_frame_base raw0 stk) /\
     (!b z. MEM (SOME (b,z)) f.cf_params /\ 0 < z ==>
        b + z <= fmp_frame_base raw0 stk)) /\
  step_inst k C inst s = OK s1 /\
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts ==>
  ?r. inst.inst_operands = [Var r.fr_mark] /\
    fmp_stage_rel_with_marks D C'
      (DRESTRICT sm {key | FST key + SND key <= w2n s1.vs_fmp /\
                           sm ' key <> (r.fr_lo,r.fr_site)})
      fmp0 raw0 eom F stk PG
      (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo t ts
Proof
  strip_tac >>
  qpat_x_assum `fmp_stage_rel_with_marks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_with_marks_def]) >>
  drule_all source_restore_frame >> strip_tac >>
  drule_all fmp_source_restore_effect >>
  disch_then (qspecl_then [`tn`, `PG`, `G`] strip_assume_tac) >>
  qexists `r` >> simp[] >>
  qabbrev_tac `keep = {key | FST key + SND key <= w2n a /\
                            sm ' key <> (r.fr_lo,r.fr_site)}` >>
  `fmp_saved_rel_with_marks C' (DRESTRICT sm keep) fmp0 raw0 stk ts` by
    (irule fmp_saved_rel_with_marks_drestrict >> simp[] >>
     conj_tac
     >- (rpt strip_tac >>
         qpat_assum `!b z. _ ==> FLOOKUP (DRESTRICT sm keep) _ = _` irule >>
         simp[] >>
         qpat_assum `!f. MEM f stk ==> _` (drule_then strip_assume_tac) >>
         res_tac >> fs[]) >>
     rpt strip_tac >>
     qpat_assum `!b z. _ ==> FLOOKUP (DRESTRICT sm keep) _ = _` irule >>
     simp[] >>
     qpat_assum `!f. MEM f stk ==> _` (drule_then strip_assume_tac) >>
     first_x_assum irule >> metis_tac[EL_MEM]) >>
  `fmp_locked_floor C' fmp0 raw0 fn
      (s with <|vs_fmp := a; vs_inst_idx := SUC s.vs_inst_idx|>) lo stk ts floor` by
    (irule source_restore_locked_floor >> simp[] >> rpt strip_tac >>
     `MEM inst (fn_insts fn)` by
       (irule contextActiveInstPropsTheory.active_inst_mem_fn_insts >>
        qexists_tac `s` >> first_assum ACCEPT_TAC) >>
     drule_all source_restore_real_root >> strip_tac >>
     `?rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp)` by
       fs[optionTheory.IS_SOME_EXISTS, pairTheory.EXISTS_PROD] >>
     `fn_is_context_entry ctx fn ==> entry_fn_no_params fn` by
       (strip_tac >> qpat_assum `!fn' infos ctx runner rl rp. _ ==> entry_fn_no_params fn`
          (qspecl_then [`fn'`, `infos`, `ctx`, `runner`, `rl`, `rp`] mp_tac) >>
        simp[]) >>
     qpat_assum `active_inst _ inst s`
       (strip_assume_tac o REWRITE_RULE [contextCodegenRelTheory.active_inst_def]) >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
       metis_tac[venomExecProofsTheory.wf_lookup_block] >>
     `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = SETFMP` by simp[] >>
     drule_all fmp_stage_source_restore_index >> simp[]) >>
  `!seed. fmp_sites_ok sm seed raw0 lo s.vs_fmp ==>
      fmp_sites_ok (DRESTRICT sm keep) seed raw0 lo a` by
    (simp[Abbr `keep`] >> metis_tac[fmp_source_restore_cut_map]) >>
  `fmp_sites_ok (DRESTRICT sm keep) fmp0 raw0 lo a` by res_tac >>
  gvs[fmp_stage_rel_with_marks_def, ld_shared_agree_def] >>
  qexists `floor` >> simp[] >> conj_tac
  >- (Cases_on `floor` >> fs[]) >>
  irule ld_memory_agree_mono >> goal_assum (drule_at Any) >>
  irule fmp_memory_agree_drestrict >> simp[]
QED

Theorem fmp_stage_source_restore_stutter:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = SETFMP /\
  step_inst k C inst s = OK s1 /\
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts ==>
  ?r. inst.inst_operands = [Var r.fr_mark] /\
    fmp_stage_rel_with_marks D C'
      (DRESTRICT sm {key | FST key + SND key <= w2n s1.vs_fmp /\
                           sm ' key <> (r.fr_lo,r.fr_site)})
      fmp0 raw0 eom F stk PG
      (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo t ts
Proof
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_stage_frame_sites >> strip_tac >>
  qpat_x_assum `raw0 = w2n fmp` SUBST_ALL_TAC >>
  irule fmp_stage_source_restore_stutter_at >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
  >- (drule fmp_saved_source_bounds >> disch_then drule >> simp[])
  >- (rpt strip_tac >> drule_all fmp_source_frame_cut_witness >> simp[])
  >- (rpt strip_tac >> drule_all fmp_stage_witness_pin >> fs[o1_fn_shape_def])
  >- fs[o1_fn_shape_def]
  >> qexistsl_tac [`C`, `k`] >> first_assum ACCEPT_TAC
QED
