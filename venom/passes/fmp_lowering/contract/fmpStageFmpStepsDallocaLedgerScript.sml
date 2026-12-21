Theory fmpStageFmpStepsDallocaLedger
Ancestors
  venomPassDispatcher livenessDefs
  fmpRestoreErasePlan fmpRestoreEraseShape fmpStageReclaimSound fmpStageRel
  fmpLowerReclaimPlan fmpLowerSequenceExec fmpLedgerProps fmpAliasProps
  fmpReclaimDefs fmpAnalysisDefs venomState finite_map words list
  allocaRemapSSA dfHelperDefs fmpAliasDefs fmpStageDallocaLiveCover
  frameHistoryCfg simplifyCfgPhiSemantics venomWfProps livenessProofs
  o1PassContract venomWf venomInst fmpRestoreEraseProps

Theorem fmp_dalloca_analysis_suc:
  fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
  inst = EL idx bb.bb_instructions /\
  inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
  df_at NONE states bb.bb_label idx = SOME st ==>
  ?st'. df_at NONE states bb.bb_label (SUC idx) = SOME st' /\
    st'.frs_stack = out :: SND (fmp_pop_at infos fn
      (liveness_analyze fn) env (bb.bb_label,idx) inst st)
Proof
  strip_tac >> drule_all fmp_reclaim_states_df_at_suc >>
  simp[fmp_transfer_def, fmp_reclaim_step_def] >>
  pairarg_tac >> gvs[] >> strip_tac >>
  `~fmp_clears_marks infos (EL idx bb.bb_instructions)` by
    metis_tac[fmp_dalloca_not_clear] >>
  drule_all fmp_apply_effect_dalloca_stack >> simp[]
QED

Theorem fmp_dalloca_ledger_push:
  fmp_ledger_ok insts env t lo regions /\
  lo + z < dimword (:256) /\
  fmp_dalloca_query insts env out = SOME site /\
  ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
  EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions))
    [plus31;mask;aligned;runner;out] /\
  t1 = (update_var runner (n2w (lo+z))
        (update_var out (n2w lo)
         (update_var aligned a (update_var mask m (update_var plus31 p t)))))
        with vs_inst_idx := idx ==>
  fmp_ledger_ok insts env t1 (lo+z)
    (<| fr_mark := out; fr_site := site; fr_lo := lo; fr_hi := lo+z |> :: regions)
Proof
  strip_tac >> gvs[] >>
  simp[Once fmp_ledger_ok_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  irule fmp_ledger_frame >> qexists_tac `t` >> simp[] >>
  gvs[EVERY_MEM, MEM_MAP, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >> rpt IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Theorem fmp_dalloca_ledger_link:
  fmp_ledger_link sm eb lo rs /\
  (!b n c id. FLOOKUP sm (b,n) = SOME (c,id) ==> 0 < n /\ c+n <= lo) /\
  eb <= b /\ (rs <> [] ==> (LAST rs).fr_lo <= lo) /\
  sm1 = (if z = 0 then sm else sm |+ ((b,z),(lo,site))) ==>
  fmp_ledger_link sm1 eb (lo+z)
    (<|fr_mark := out; fr_site := site; fr_lo := lo; fr_hi := lo+z|> :: rs)
Proof
  strip_tac >>
  `!b n c id. FLOOKUP sm (b,n) = SOME (c,id) ==> c < lo` by
    (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  Cases_on `rs = []`
  >- (gvs[fmp_ledger_link_def] >> rpt strip_tac >>
      Cases_on `z = 0` >> gvs[FLOOKUP_UPDATE, AllCaseEqs()] >>
      metis_tac[arithmeticTheory.NOT_LESS]) >>
  gvs[fmp_ledger_link_def, LAST_CONS_cond] >> rpt strip_tac >>
  Cases_on `z = 0` >> gvs[FLOOKUP_UPDATE, AllCaseEqs()] >>
  simp[RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  metis_tac[arithmeticTheory.NOT_LESS]
QED

Theorem dalloca_base_transfer_exact[local]:
  ssa_form fn /\ MEM inst (fn_insts fn) /\ MEM j (fn_insts fn) /\
  inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
  (fmp_bases env out = [] \/ fmp_bases env out = [inst.inst_id]) ==>
  fmp_bases (fmp_base_transfer j env) out = [] \/
  fmp_bases (fmp_base_transfer j env) out = [inst.inst_id]
Proof
  strip_tac >>
  (Cases_on `fmp_base_output j` >> simp[fmp_base_transfer_def] >>
   rename1 `fmp_base_output j = SOME v` >>
   Cases_on `v = out`
   >- (`j = inst` by
         (drule fmp_base_output_member >> strip_tac >>
          irule ssa_unique_output >> conj_tac
          >- (qexists_tac `fn` >> simp[]) >>
          qexists_tac `out` >> gvs[]) >>
       gvs[fmp_generated_bases_def, fmp_accumulate_bases_def,
           fmp_bases_def, FLOOKUP_UPDATE, list_union_def]) >>
   gvs[fmp_accumulate_bases_def, fmp_bases_def, FLOOKUP_UPDATE])
QED

Theorem dalloca_base_sweep_exact[local]:
  !xs env.
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  EVERY (\j. MEM j (fn_insts fn)) xs /\
  inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
  (fmp_bases env out = [] \/ fmp_bases env out = [inst.inst_id]) ==>
  fmp_bases (fmp_base_sweep xs env) out = [] \/
  fmp_bases (fmp_base_sweep xs env) out = [inst.inst_id]
Proof
  Induct >> simp[fmp_base_sweep_def] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  irule dalloca_base_transfer_exact >> metis_tac[]
QED

Theorem dalloca_base_iter_exact[local]:
  !fuel env.
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  EVERY (\i. MEM i (fn_insts fn)) xs /\
  inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
  (fmp_bases env out = [] \/ fmp_bases env out = [inst.inst_id]) ==>
  fmp_bases (fmp_base_iter fuel xs env) out = [] \/
  fmp_bases (fmp_base_iter fuel xs env) out = [inst.inst_id]
Proof
  Induct >> simp[fmp_base_iter_def] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[] >> first_x_assum irule >> simp[] >>
  irule dalloca_base_sweep_exact >> simp[] >> qexists_tac `fn` >> simp[]
QED

Theorem dalloca_output_query_from_subset[local]:
  ssa_form fn /\ MEM inst xs /\ EVERY (\i. MEM i (fn_insts fn)) xs /\
  inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
  fmp_base_analyze xs = SOME env ==>
  fmp_dalloca_query (fn_insts fn) env out = SOME inst.inst_id
Proof
  strip_tac >>
  `MEM inst (fn_insts fn)` by
    (qpat_assum `EVERY _ xs`
       (qspec_then `inst` mp_tac o SIMP_RULE (srw_ss()) [EVERY_MEM]) >> simp[]) >>
  `MEM inst.inst_id (fmp_bases env out)` by
    (irule fmp_base_analyze_propagates >>
     qexistsl [`inst`, `xs`] >>
     simp[fmp_base_output_def, fmp_single_output_def,
          fmp_generated_bases_def]) >>
  `fmp_bases env out = [] \/ fmp_bases env out = [inst.inst_id]` by
    (qpat_x_assum `fmp_base_analyze _ = _` mp_tac >>
     simp[fmp_base_analyze_def] >> strip_tac >>
     gvs[] >> irule dalloca_base_iter_exact >>
     simp[fmp_bases_def] >> metis_tac[]) >>
  gvs[fmp_dalloca_query_exact, EXISTS_MEM] >> metis_tac[]
QED

Theorem fmp_dalloca_output_query:
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
  fmp_base_analyze (fn_insts fn) = SOME env ==>
  fmp_dalloca_query (fn_insts fn) env out = SOME inst.inst_id
Proof
  strip_tac >> irule dalloca_output_query_from_subset >> simp[] >>
  qexists_tac `fn_insts fn` >> simp[EVERY_MEM]
QED

Theorem dalloca_erased_dfs[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ wf_function fn ==>
  MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    gvs[fmp_stage_ctx_def, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  drule_all frame_reachable_cfg_histories >> strip_tac >>
  drule frame_history_cfg_invariant >> simp[] >> strip_tac >>
  irule fn_reachable_in_cfg_dfs_pre >> simp[fmp_strip_wf_function] >>
  `fn_reachable fn s.vs_current_bb` suffices_by
    simp[fn_reachable_def, fmp_strip_cfg] >>
  gvs[frame_history_cfg_def] >>
  irule scfg_path_member_reachable >> qexists_tac `history_visits h` >>
  simp[] >> metis_tac[rich_listTheory.MEM_LAST_NOT_NIL]
QED

Theorem fmp_dalloca_ledger_step_at:
  MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
  (!v b n. MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
      s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) /\
      FLOOKUP G v = SOME (b,n) /\ 0 < n ==> b+n <= w2n s.vs_fmp) /\
  wf_function fn /\ ssa_form fn /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  inst = EL s.vs_inst_idx bb.bb_instructions /\
  inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
  step_inst k C inst s = OK s1 /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  df_at NONE states s.vs_current_bb
    (fmp_erased_index bb.bb_instructions s.vs_inst_idx) = SOME st /\
  MAP (\r. r.fr_mark) regions = SND (fmp_pop_at infos (strip_dalloca_restores fn)
    (liveness_analyze (strip_dalloca_restores fn)) env
    (s.vs_current_bb,fmp_erased_index bb.bb_instructions s.vs_inst_idx)
    inst st) /\
  fmp_ledger_ok (fn_insts fn) env t lo regions /\
  EVERY (\r. elo <= r.fr_lo) regions /\ elo <= lo /\
  fmp_ledger_link sm eb lo regions /\ fmp_frame_covers sm env eb lo
    (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
      s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)))) /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ eb <= w2n s.vs_fmp /\
  ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
  EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions))
    [plus31;mask;aligned;runner;out] /\
  w2n s1.vs_fmp = w2n s.vs_fmp + z /\ lo+z < dimword (:256) /\
  t1 = (update_var runner (n2w (lo+z))
    (update_var out (n2w lo)
     (update_var aligned a (update_var mask m (update_var plus31 p t)))))
    with vs_inst_idx := j /\
  sm1 = (if z=0 then sm else sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))) ==>
  ?st'. df_at NONE states s.vs_current_bb
    (fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx)) = SOME st' /\
    st'.frs_stack = out :: MAP (\r. r.fr_mark) regions /\
    fmp_ledger_ok (fn_insts fn) env t1 (lo+z)
      (<|fr_mark := out; fr_site := inst.inst_id; fr_lo := lo; fr_hi := lo+z|>
       :: regions) /\
    EVERY (\r. elo <= r.fr_lo)
      (<|fr_mark := out; fr_site := inst.inst_id; fr_lo := lo; fr_hi := lo+z|>
       :: regions) /\
    fmp_ledger_link sm1 eb (lo+z)
      (<|fr_mark := out; fr_site := inst.inst_id; fr_lo := lo; fr_hi := lo+z|>
       :: regions) /\
    fmp_frame_covers sm1 env eb (lo+z)
      (DRESTRICT (step_prov PG G inst s1)
         (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb (fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx)))))
Proof
  strip_tac >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block] >>
  qabbrev_tac `erased = strip_dalloca_restores fn` >>
  qabbrev_tac `eblk = bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  qabbrev_tac `ei = fmp_erased_index bb.bb_instructions s.vs_inst_idx` >>
  `lookup_block s.vs_current_bb erased.fn_blocks = SOME eblk` by
    simp[Abbr `erased`, Abbr `eblk`, fmp_strip_lookup_block] >>
  `MEM eblk erased.fn_blocks /\ eblk.bb_label = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) erased.fn_blocks)` by
    fs[GSYM fn_labels_def, Abbr `erased`] >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = DALLOCA` by
    metis_tac[] >>
  `ei < LENGTH eblk.bb_instructions /\ inst = EL ei eblk.bb_instructions` by
    (drule fmp_erased_index_insts >> simp[Abbr `ei`, Abbr `eblk`] >>
     metis_tac[]) >>
  `fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx) = SUC ei` by
    (qpat_assum `s.vs_inst_idx < LENGTH bb.bb_instructions`
       (mp_tac o MATCH_MP fmp_erased_index_suc) >>
     simp[Abbr `ei`, arithmeticTheory.ADD1]) >>
  `df_at NONE states eblk.bb_label ei = SOME st` by simp[] >>
  drule_all fmp_dalloca_analysis_suc >> simp[] >> strip_tac >>
  qexists_tac `st'` >> simp[] >>
  `MEM inst (fn_insts erased)` by
    (simp[fn_insts_def] >> irule fmp_fn_insts_blocks_intro >>
     qexists_tac `eblk` >> simp[EL_MEM]) >>
  `EVERY (\i. MEM i (fn_insts fn)) (fn_insts erased)` by
    simp[Abbr `erased`, strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER] >>
  drule_all dalloca_output_query_from_subset >> strip_tac >>
  conj_tac >- (drule_all fmp_dalloca_ledger_push >> simp[]) >>
  `!b n c id. FLOOKUP sm (b,n) = SOME (c,id) ==> 0 < n /\ c+n <= lo` by
    (fs[fmp_sites_ok_def] >> metis_tac[]) >>
  conj_tac
  >- (`regions <> [] ==> (LAST regions).fr_lo <= lo` by
        (strip_tac >> drule fmp_ledger_bounds >> simp[EVERY_MEM] >>
         disch_then (qspec_then `LAST regions` mp_tac) >>
         simp[rich_listTheory.MEM_LAST_NOT_NIL] >> decide_tac) >>
      drule_all fmp_dalloca_ledger_link >> simp[]) >>
  `!v. MEM v (live_vars_at (liveness_analyze erased) s.vs_current_bb (SUC ei)) /\
      v <> out ==> MEM v (live_vars_at (liveness_analyze erased) s.vs_current_bb ei)` by
    (rpt strip_tac >>
     `wf_function erased` by simp[Abbr `erased`, fmp_strip_wf_function] >>
     qpat_assum `wf_function erased`
       (mp_tac o GEN_ALL o MATCH_MP (SPEC_ALL live_vars_at_propagate)) >>
     simp[inst_defs_def] >>
     disch_then irule >> gvs[]) >>
  `MEM inst.inst_id (fmp_bases env out)` by fs[fmp_dalloca_query_exact] >>
  drule_all fmp_dalloca_live_cover >>
  drule_all fmp_dalloca_step_prov_eq >> metis_tac[]
QED

Theorem fmp_dalloca_ledger_step:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  wf_function fn /\ ssa_form fn /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  inst = EL s.vs_inst_idx bb.bb_instructions /\
  inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
  step_inst k C inst s = OK s1 /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  df_at NONE states s.vs_current_bb
    (fmp_erased_index bb.bb_instructions s.vs_inst_idx) = SOME st /\
  MAP (\r. r.fr_mark) regions = SND (fmp_pop_at infos (strip_dalloca_restores fn)
    (liveness_analyze (strip_dalloca_restores fn)) env
    (s.vs_current_bb,fmp_erased_index bb.bb_instructions s.vs_inst_idx)
    inst st) /\
  fmp_ledger_ok (fn_insts fn) env t lo regions /\
  EVERY (\r. elo <= r.fr_lo) regions /\ elo <= lo /\
  fmp_ledger_link sm eb lo regions /\ fmp_frame_covers sm env eb lo
    (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
      s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)))) /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ eb <= w2n s.vs_fmp /\
  ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
  EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions))
    [plus31;mask;aligned;runner;out] /\
  w2n s1.vs_fmp = w2n s.vs_fmp + z /\ lo+z < dimword (:256) /\
  t1 = (update_var runner (n2w (lo+z))
    (update_var out (n2w lo)
     (update_var aligned a (update_var mask m (update_var plus31 p t)))))
    with vs_inst_idx := j /\
  sm1 = (if z=0 then sm else sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))) ==>
  ?st'. df_at NONE states s.vs_current_bb
    (fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx)) = SOME st' /\
    st'.frs_stack = out :: MAP (\r. r.fr_mark) regions /\
    fmp_ledger_ok (fn_insts fn) env t1 (lo+z)
      (<|fr_mark := out; fr_site := inst.inst_id; fr_lo := lo; fr_hi := lo+z|>
       :: regions) /\
    EVERY (\r. elo <= r.fr_lo)
      (<|fr_mark := out; fr_site := inst.inst_id; fr_lo := lo; fr_hi := lo+z|>
       :: regions) /\
    fmp_ledger_link sm1 eb (lo+z)
      (<|fr_mark := out; fr_site := inst.inst_id; fr_lo := lo; fr_hi := lo+z|>
       :: regions) /\
    fmp_frame_covers sm1 env eb (lo+z)
      (DRESTRICT (step_prov PG G inst s1)
         (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb (fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx)))))
Proof
  strip_tac >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block] >>
  drule_all dalloca_erased_dfs >> strip_tac >>
  drule_all fmp_stage_frame_sites >> simp[] >> strip_tac >>
  `!v b n. MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
      s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) /\
      FLOOKUP G v = SOME (b,n) /\ 0 < n ==> b+n <= w2n s.vs_fmp` by
    (rpt strip_tac >> qpat_x_assum `!v b z. _` drule_all >> simp[]) >>
  drule_all fmp_dalloca_ledger_step_at >> simp[]
QED
