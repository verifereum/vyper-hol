Theory fmpStageRetpcMarks
Ancestors
  fmpStageFmpStepsRetpcControl fmpStageFmpStepsRetpcFrame fmpStageFmpStepsRetpcState
  fmpStageFmpStepsLive fmpStageFocus contextActiveInstProps lowerDloadSafetyRetpcEffects o1LowerDloadShared
  fmpStageFmpStepsRetpcPreservation fmpStageReclaimFresh fmpRestoreEraseEntry
  fmpRestoreEraseShape fmpSourceErasedPoint fmpStageOpBase fmpStageRel
  fmpReclaimDefs fmpLowerReclaimPlan fmpStageReclaimSound fmpStepLayout fmpRestoreErase fmpLowerDefs
  o1PassContract unitShapeDefs venomInst venomState words finite_map option list rich_list

Theorem fmp_focus_retpc_step:
  wf_function fn /\ all_reachable fn /\
  ~fn_is_context_entry ctx fn /\ fn.fn_fmp_signature = NONE /\
  lookup_function fn.fn_name X'.ctx_functions = SOME fn' /\
  active_inst fn inst s /\ inst.inst_opcode = RETPC_PARAM /\
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo F fn fn' PG G tn s t fl /\
  step_inst k X inst s = r /\ terminates r ==>
  ?s1 n t1.
    r = OK s1 /\ 1 <= n /\ n <= 2 /\
    (!fuel. fmp_target_run fuel X' fn.fn_name t n t1) /\
    s1.vs_gas_readings = s.vs_gas_readings /\ t1.vs_gas_readings = t.vs_gas_readings /\
    s1.vs_fmp = s.vs_fmp /\
    fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo F fn fn' PG
      (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 fl
Proof
  strip_tac >>
  drule_all fmp_retpc_source_step >> strip_tac >>
  qpat_assum `fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo F fn fn' PG G tn s t fl`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  qpat_assum `fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo F fn fn' PG G tn.t_var s t`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_at_def, LET_THM]) >>
  `fmp_stage_root infos ctx fn <> NONE ==> ~fn_is_context_entry ctx fn` by simp[] >>
  drule_all fmp_retpc_frame_layout >>
  disch_then (qx_choosel_then [`users`, `suffix`, `p`] (map_every assume_tac o CONJUNCTS)) >>
  `p = pc /\ idx = n2w (LENGTH users)` by
    (qpat_x_assum `inst.inst_outputs = [pc]` mp_tac >>
     qpat_x_assum `inst.inst_operands = [Lit idx]` mp_tac >> simp[]) >>
  `?entry rest. fn.fn_blocks = entry::rest /\
      s.vs_current_bb = entry.bb_label /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME entry` by
    (Cases_on `fn.fn_blocks` >- fs[split_fmp_entry_def] >>
     qexistsl [`h`, `t'`] >> fs[lookup_block_def, FIND_thm]) >>
  `fmp_stage_root_at infos ctx fn s.vs_current_bb = fmp_stage_root infos ctx fn` by
    (qpat_assum `_ = NONE \/ _` strip_assume_tac >>
     gvs[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def]) >>
  `t.vs_inst_idx = LENGTH users` by
    (mp_tac (Q.INST [`root` |-> `fmp_stage_root infos ctx fn`, `n` |-> `LENGTH users`]
       fmp_retpc_prefix_tidx) >> simp[] >>
     qpat_assum `_ = NONE \/ _` strip_assume_tac >> simp[]) >>
  `fmp_stage_root infos ctx fn <> NONE ==>
    fmp_frontier_rel elo eb lo s.vs_fmp /\ LENGTH users < LENGTH t.vs_params /\
    EL (LENGTH users) t.vs_params = n2w lo` by
    (strip_tac >> qpat_assum `_ = NONE \/ _` strip_assume_tac >> fs[] >>
     qpat_x_assum `case fmp_stage_roots _ _ _ of [] => _ | _ => _` mp_tac >>
     simp[fmp_stage_roots_def, fmp_stage_before_root_def, fmp_stage_root_at_def,
          alistTheory.ALOOKUP_def] >> metis_tac[]) >>
  `retpc_var fn pc` by
    (simp[retpc_var_def] >> irule copy_phi_var_seed >> qexists `inst` >>
     simp[] >> metis_tac[active_inst_mem_fn_insts]) >>
  `pc <> runner` by
    (CCONTR_TAC >> gvs[] >>
     drule fmp_stage_runner_fresh >> simp[irSupplyTheory.fn_ir_vars_member] >>
     drule active_inst_mem_fn_insts >> simp[fn_insts_blocks_MEM, fn_insts_def] >>
     strip_tac >> qexistsl [`bb`, `inst`] >> simp[]) >>
  `fmp_stage_root infos ctx fn <> NONE ==>
     LENGTH users < LENGTH t.vs_params /\ EL (LENGTH users) t.vs_params = n2w lo` by metis_tac[] >>
  mp_tac (Q.INST [`C'` |-> `X'`, `fn` |-> `fn`, `fn'` |-> `fn'`,
    `infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`,
    `s` |-> `s`, `t` |-> `t`, `inst` |-> `inst`, `lo` |-> `lo`,
    `users` |-> `users`, `suffix` |-> `suffix`, `pc` |-> `pc`] fmp_retpc_target_run) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
       s.vs_current_bb entry.bb_instructions (SUC s.vs_inst_idx) =
       t.vs_inst_idx + (if fmp_stage_root infos ctx fn = NONE then 1 else 2)` by
    (mp_tac (Q.INST [`root` |-> `fmp_stage_root infos ctx fn`,
       `infos` |-> `infos`, `ctx` |-> `ctx`, `entry` |-> `entry`,
       `users` |-> `users`, `suffix` |-> `suffix`, `inst` |-> `inst`,
       `rest` |-> `rest`] fmp_retpc_successor_tidx) >> simp[] >> metis_tac[]) >>
  `fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo F fn fn' PG
     (step_prov PG G inst (update_var pc s.vs_return_pc_token s))
     (step_taint inst s (update_var pc s.vs_return_pc_token s) tn).t_var
     (update_var pc s.vs_return_pc_token s with vs_inst_idx := SUC s.vs_inst_idx) t1` by
    (irule fmp_retpc_frame_preserves_at >>
     rpt (goal_assum (drule_at Any)) >> simp[] >>
     qexists_tac `t` >>
     Cases_on `fmp_stage_root infos ctx fn` >>
     gvs[fmp_stage_roots_def, fmp_stage_before_root_def] >> metis_tac[]) >>
  qexistsl [`update_var pc s.vs_return_pc_token s`, `n`, `t1`] >>
  simp[fmp_focus_rel_at_def] >>
  Cases_on `fmp_stage_root infos ctx fn = NONE` >>
  fs[ld_retpc_taint, update_var_def, ld_shared_agree_def]
QED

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
         fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
         fmp_reclaim_states ii (strip_dalloca_restores fn) = SOME states /\
         df_at NONE states s.vs_current_bb
           (fmp_erased_index entry.bb_instructions s.vs_inst_idx) = SOME st /\
         fmp_frame_covers sm env (fmp_frame_base raw0 stk) lo
           (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
             s.vs_current_bb (fmp_erased_index entry.bb_instructions s.vs_inst_idx)))) /\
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
