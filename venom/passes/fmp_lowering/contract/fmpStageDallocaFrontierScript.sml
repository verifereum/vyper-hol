Theory fmpStageDallocaFrontier
Ancestors
  fmpStageRel fmpStepAnalysis fmpStepStructural fmpRestoreEraseProps
  fmpReclaimDefs fmpReclaimProps fmpRestoreCheck dfAnalyzeDefs dfAnalyzeProofs
  worklistDefs fmpLedgerProps venomWf venomInst
  finite_map rich_list option list pair

Theorem fmp_reclaim_guard_join[local]:
  OPTION_ALL (\a. a.frs_can_reclaim /\ a.frs_captures = []) x /\
  OPTION_ALL (\a. a.frs_can_reclaim /\ a.frs_captures = []) y ==>
  OPTION_ALL (\a. a.frs_can_reclaim /\ a.frs_captures = [])
    (fmp_reclaim_option_join x y)
Proof
  Cases_on `x` >> Cases_on `y` >>
  simp[OPTION_ALL_def, fmp_reclaim_option_join_def, fmp_reclaim_join_def,
       dfHelperDefsTheory.list_union_def]
QED

Theorem fmp_reclaim_guard_transfer[local]:
  pre_fmp_opcode i.inst_opcode /\ inst_wf i /\
  OPTION_ALL (\a. a.frs_can_reclaim /\ a.frs_captures = []) x ==>
  OPTION_ALL (\a. a.frs_can_reclaim /\ a.frs_captures = [])
    (fmp_transfer infos fn live env p i x)
Proof
  Cases_on `x` >> simp[OPTION_ALL_def, fmp_transfer_def, fmp_reclaim_step_def] >>
  strip_tac >> rename1 `x.frs_can_reclaim` >>
  Cases_on `fmp_pop_at infos fn live env p i x` >> simp[fmp_apply_effect_def] >>
  Cases_on `fmp_clears_marks infos i` >- simp[OPTION_ALL_def, fmp_empty_reclaim_state_def] >>
  Cases_on `i.inst_opcode = DALLOCA`
  >- (`LENGTH i.inst_outputs = 1` by fs[inst_wf_def] >>
      `?m. i.inst_outputs = [m]` by (Cases_on `i.inst_outputs` >> fs[LENGTH_NIL]) >>
      simp[fmpAliasDefsTheory.fmp_single_output_def, OPTION_ALL_def]) >>
  fs[pre_fmp_opcode_def, fmp_getfmp_outputs_def, OPTION_ALL_def,
     dfHelperDefsTheory.list_union_def]
QED

(* In well-formed pre-FMP code, no instruction creates a capture or
   disables reclamation. This invariant is independent of the mark stack. *)
Theorem fmp_guard_fold_forward:
  !is n acc m.
    P acc /\ FEVERY (P o SND) m /\
    (!p i a. MEM i is /\ P a ==> P (transfer p i a)) ==>
    P (FST (fmp_fold_forward transfer lbl is n acc m)) /\
    FEVERY (P o SND) (SND (fmp_fold_forward transfer lbl is n acc m))
Proof
  Induct >> simp[fmp_fold_forward_def] >> rpt gen_tac >> strip_tac
  >- metis_tac[FEVERY_STRENGTHEN_THM, combinTheory.o_THM, SND] >>
  first_x_assum irule >> simp[] >>
  metis_tac[FEVERY_STRENGTHEN_THM, combinTheory.o_THM, SND]
QED

Theorem fmp_guard_fold_at:
  FEVERY (P o SND) st.ds_boundary /\ P NONE /\ P seed /\
  (!a b. P a /\ P b ==> P (fmp_reclaim_option_join a b)) /\
  (!p i a. MEM i (fn_insts fn) /\ P a ==> P (transfer p i a)) ==>
  P (FST (fmp_fold_at transfer (SOME (entry,seed)) cfg fn.fn_blocks st lbl)) /\
  FEVERY (P o SND)
    (SND (fmp_fold_at transfer (SOME (entry,seed)) cfg fn.fn_blocks st lbl))
Proof
  strip_tac >> simp[fmp_fold_at_def] >> irule fmp_guard_fold_forward >>
  conj_tac
  >- (simp[fmp_joined_def] >> irule df_joined_val_P >>
      fs[FEVERY_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
  simp[FEVERY_STRENGTHEN_THM] >> Cases_on `lookup_block lbl fn.fn_blocks` >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> simp[] >>
  simp[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
  metis_tac[venomExecProofsTheory.lookup_block_MEM]
QED

Theorem fmp_guard_worklist[local]:
  P NONE /\ P seed /\
  (!a b. P a /\ P b ==> P (fmp_reclaim_option_join a b)) /\
  (!p i a. MEM i (fn_insts fn) /\ P a ==> P (transfer p i a)) ==>
  FEVERY (P o SND)
    (SND (wl_iterate_fuel fuel changed
      (fmp_process_block transfer (SOME (entry,seed)) cfg fn.fn_blocks)
      deps wl (init_df_state NONE labels))).ds_boundary /\
  FEVERY (P o SND)
    (SND (wl_iterate_fuel fuel changed
      (fmp_process_block transfer (SOME (entry,seed)) cfg fn.fn_blocks)
      deps wl (init_df_state NONE labels))).ds_inst
Proof
  strip_tac >> simp[] >>
  qmatch_goalsub_abbrev_tac `SND (wl_iterate_fuel fuel changed process deps wl init)` >>
  qabbrev_tac `Inv = \s : fmp_reclaim_state option df_state.
    FEVERY (P o SND) s.ds_boundary /\ FEVERY (P o SND) s.ds_inst` >>
  `Inv (SND (wl_iterate_fuel fuel changed process deps wl init))`
    suffices_by simp[Abbr `Inv`] >>
  irule fmp_worklist_valid >> simp[Abbr `Inv`, Abbr `process`, Abbr `init`] >> conj_tac
  >- (simp[init_df_state_def, FEVERY_DEF] >>
      rpt strip_tac >> metis_tac[GSYM FLOOKUP_DEF, foldl_fempty_val]) >>
  rpt gen_tac >> strip_tac >> simp[fmp_process_block_def] >> IF_CASES_TAC >> simp[] >>
  irule (CONJUNCT2 FEVERY_STRENGTHEN_THM) >> simp[] >>
  first_assum irule >> conj_tac
  >- (simp[df_boundary_def] >> CASE_TAC >> simp[] >>
      fs[FEVERY_ALL_FLOOKUP] >> metis_tac[]) >>
  irule (DISCH_ALL (CONJUNCT1 (UNDISCH fmp_guard_fold_at))) >> asm_rewrite_tac[]
QED

Theorem fmp_guard_populate:
  P NONE /\ P seed /\
  (!a b. P a /\ P b ==> P (fmp_reclaim_option_join a b)) /\
  (!p i a. MEM i (fn_insts fn) /\ P a ==> P (transfer p i a)) /\
  FEVERY (P o SND) st.ds_boundary /\ FEVERY (P o SND) st.ds_inst ==>
  FEVERY (P o SND)
    (fmp_populate transfer (SOME (entry,seed)) cfg fn.fn_blocks st).ds_inst
Proof
  strip_tac >> simp[fmp_populate_def] >>
  `!xs acc. FEVERY (P o SND) acc.ds_inst ==>
    FEVERY (P o SND) (FOLDL (\a l. a with ds_inst := FUNION
      (SND (fmp_fold_at transfer (SOME (entry,seed)) cfg fn.fn_blocks st l))
      a.ds_inst) acc xs).ds_inst` suffices_by simp[] >>
  Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >> simp[] >>
  irule fevery_funion >> simp[] >> metis_tac[fmp_guard_fold_at]
QED

Theorem fmp_guard_analyze[local]:
  EVERY (\i. pre_fmp_opcode i.inst_opcode /\ inst_wf i) (fn_insts fn) /\
  fmp_reclaim_analyze_fuel fuel infos fn live env = SOME states ==>
  FEVERY (OPTION_ALL (\a. a.frs_can_reclaim /\ a.frs_captures = []) o SND)
    states.ds_inst
Proof
  Cases_on `entry_block fn` >> simp[fmp_reclaim_analyze_fuel_def] >>
  strip_tac >> gvs[EVERY_MEM] >>
  qmatch_goalsub_abbrev_tac `FEVERY (Good o SND) _` >>
  `Good NONE /\ Good (SOME fmp_empty_reclaim_state) /\
   (!a b. Good a /\ Good b ==> Good (fmp_reclaim_option_join a b)) /\
   (!p i a. MEM i (fn_insts fn) /\ Good a ==>
            Good (fmp_transfer infos fn live env p i a))` by
    (simp[Abbr `Good`, OPTION_ALL_def, fmp_empty_reclaim_state_def,
          fmp_reclaim_guard_join] >> metis_tac[fmp_reclaim_guard_transfer]) >>
  drule_all fmp_guard_worklist >> strip_tac >>
  irule fmp_guard_populate >> simp[] >> gvs[]
QED

Theorem fmp_reclaim_enabled:
  EVERY (\i. pre_fmp_opcode i.inst_opcode /\ inst_wf i) (fn_insts fn) /\
  fmp_reclaim_states infos fn = SOME states /\ df_at NONE states lbl k = SOME st ==>
  st.frs_can_reclaim /\ st.frs_captures = []
Proof
  strip_tac >>
  `?env. fmp_reclaim_analyze_fuel (fmp_reclaim_fuel fn) infos fn
    (liveness_analyze fn) env = SOME states` by
    (fs[fmp_reclaim_states_def, AllCaseEqs()] >> metis_tac[]) >>
  drule_all fmp_guard_analyze >>
  gvs[FEVERY_ALL_FLOOKUP, df_at_def, AllCaseEqs()] >>
  disch_then (drule_then mp_tac) >> simp[OPTION_ALL_def]
QED

Theorem fmp_dalloca_query_strip:
  fmp_dalloca_query (fn_insts (strip_dalloca_restores fn)) env v =
  fmp_dalloca_query (fn_insts fn) env v
Proof
  simp[fmpAliasDefsTheory.fmp_dalloca_query_def, strip_dalloca_restores_insts] >>
  Cases_on `fmp_bases env v` >> simp[] >> rename1 `h::xs` >>
  Cases_on `xs` >> simp[EXISTS_MEM, MEM_FILTER, COND_CONG] >>
  `!i : instruction. i.inst_opcode = DALLOCA ==> i.inst_opcode <> SETFMP` by simp[] >>
  `(?i. (i.inst_opcode <> SETFMP /\ MEM i (fn_insts fn)) /\
         i.inst_id = h /\ i.inst_opcode = DALLOCA) <=>
   (?i. MEM i (fn_insts fn) /\ i.inst_id = h /\ i.inst_opcode = DALLOCA)` by metis_tac[] >>
  simp[]
QED

(* The kept suffix has no dead head after reclaiming. *)
Theorem fmp_postpop_frontier:
  pre_fmp_syntax_ok fn /\ fn_inst_wf fn /\ fmp_is_reclaim_point infos inst /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  df_at NONE states lbl k = SOME st /\
  MAP (\r. r.fr_mark) regions = SND (fmp_pop_at infos (strip_dalloca_restores fn)
    (liveness_analyze (strip_dalloca_restores fn)) env (lbl,k) inst st) /\
  fmp_ledger_ok (fn_insts fn) env t lo regions /\
  fmp_stage_frontier infos fn (strip_dalloca_restores fn) env
    (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl k)
    sm seed raw_base lo regions raw_fmp ==>
  fmp_frontier_rel seed raw_base lo raw_fmp
Proof
  strip_tac >> fs[fmp_stage_frontier_def] >>
  gvs[] >>
  `EVERY (\i. pre_fmp_opcode i.inst_opcode /\ inst_wf i)
    (fn_insts (strip_dalloca_restores fn))` by
    (fs[fn_inst_wf_fn_insts] >> simp[strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER] >>
     metis_tac[pre_fmp_syntax_ok_opcode, EVERY_MEM]) >>
  drule_all fmp_reclaim_enabled >> strip_tac >>
  fs[fmp_pop_at_def, ASSUME ``fmp_is_reclaim_point infos inst``] >>
  qmatch_asmsub_abbrev_tac `_ = SND (fmp_pop_prefix is_dead _)` >>
  `~is_dead r.fr_mark` by metis_tac[fmp_pop_prefix_maximal, NOT_CONS_NIL, HD] >>
  gvs[Abbr `is_dead`, fmp_mark_dead_def, fmp_dalloca_query_strip, fmp_ledger_ok_def]
QED
