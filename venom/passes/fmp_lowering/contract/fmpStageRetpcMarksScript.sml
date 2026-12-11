Theory fmpStageRetpcMarks
Ancestors
  fmpStageRelWithMarks fmpStageFmpStepsRetpcControl fmpStageFmpStepsRetpcFrame
  fmpStageFmpStepsRetpcPreservation fmpStageReclaimFresh fmpRestoreEraseEntry
  fmpRestoreEraseShape fmpSourceErasedPoint fmpStageOpBase fmpStageRel
  fmpReclaimDefs fmpLowerReclaimPlan fmpStageReclaimSound fmpStepLayout fmpRestoreErase fmpLowerDefs
  o1PassContract unitShapeDefs venomInst venomState words finite_map option list rich_list

Theorem fmp_retpc_layout_empty_stack[local]:
  wf_function fn /\ inst.inst_opcode = RETPC_PARAM /\
  split_fmp_entry fn = SOME (FmpEntryLayout users (SOME inst) tail) /\
  lookup_block (HD fn.fn_blocks).bb_label fn.fn_blocks = SOME bb /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  df_at NONE states (HD fn.fn_blocks).bb_label
    (fmp_erased_index bb.bb_instructions (SUC (LENGTH users))) = SOME st ==>
  st.frs_stack = []
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode = PARAM) users` by metis_tac[split_fmp_entry_users] >>
  drule split_fmp_entry_reconstruct >> simp[] >> strip_tac >>
  `lookup_block entry.bb_label fn.fn_blocks = SOME entry` by
    simp[lookup_block_def, FIND_thm] >>
  `bb = entry` by metis_tac[optionTheory.SOME_11, HD] >>
  qpat_x_assum `bb = entry` SUBST_ALL_TAC >>
  qabbrev_tac `prefix = users ++ [inst]` >>
  `entry.bb_instructions = prefix ++ tail /\ LENGTH prefix = SUC (LENGTH users)` by
    simp[Abbr `prefix`, arithmeticTheory.ADD1] >>
  `FILTER (\i. i.inst_opcode <> SETFMP) prefix = prefix /\
   EVERY (\i. i.inst_opcode <> DALLOCA) prefix` by
    (simp[Abbr `prefix`, FILTER_EQ_ID, EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `TAKE (SUC (LENGTH users)) entry.bb_instructions = prefix` by
    metis_tac[TAKE_LENGTH_APPEND] >>
  `fmp_erased_index entry.bb_instructions (SUC (LENGTH users)) = LENGTH prefix` by
    simp[fmp_erased_index_def] >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  qabbrev_tac `ebb = entry with bb_instructions :=
    prefix ++ FILTER (\i. i.inst_opcode <> SETFMP) tail` >>
  `ebb.bb_label = entry.bb_label /\ entry_block efn = SOME ebb /\ MEM ebb efn.fn_blocks` by
    simp[Abbr `efn`, Abbr `ebb`, strip_dalloca_restores_def, entry_block_def, FILTER_APPEND] >>
  `wf_function efn` by simp[Abbr `efn`, fmp_strip_wf_function] >>
  drule_all reclaim_fresh_entry >> strip_tac >>
  `LENGTH prefix <= LENGTH ebb.bb_instructions /\
   !j. j < LENGTH prefix ==> (EL j ebb.bb_instructions).inst_opcode <> DALLOCA` by
    (simp[Abbr `ebb`, EL_APPEND1] >> fs[EVERY_EL]) >>
  mp_tac (Q.SPECL [`LENGTH (prefix:instruction list)`, `s`]
    (Q.INST [`fn` |-> `efn`, `bb` |-> `ebb`] fmp_reclaim_stack_at_dalloca_free_prefix)) >>
  fs[] >> metis_tac[optionTheory.SOME_11]
QED

Theorem fmp_retpc_frame_marks[local]:
  wf_function fn /\ inst.inst_opcode = RETPC_PARAM /\
  split_fmp_entry fn = SOME (FmpEntryLayout users (SOME inst) tail) /\
  s.vs_current_bb = (HD fn.fn_blocks).bb_label /\ s.vs_inst_idx = SUC (LENGTH users) /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG G tv s t ==>
  fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo F fn fn' PG G tv s t
Proof
  strip_tac >>
  `?bb. lookup_block (HD fn.fn_blocks).bb_label fn.fn_blocks = SOME bb` by
    (Cases_on `fn.fn_blocks` >> fs[split_fmp_entry_def, lookup_block_def, FIND_thm]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_frame_rel_def, LET_THM]) >>
  PURE_REWRITE_TAC [fmp_frame_rel_with_marks_def, LET_THM] >>
  qexistsl [`infos`, `ctx`, `runner`] >>
  qpat_assum `s.vs_current_bb = (HD fn.fn_blocks).bb_label` (fn hl =>
    qpat_assum `s.vs_inst_idx = SUC (LENGTH users)` (fn hi =>
      PURE_REWRITE_TAC [hl, hi] >> RULE_ASSUM_TAC (PURE_REWRITE_RULE [hl, hi]))) >>
  Cases_on `fmp_stage_roots infos ctx fn` >> fs[]
  >- (rpt strip_tac >> res_tac >> simp[]) >>
  conj_tac >- (rpt strip_tac >> res_tac >> simp[]) >>
  qpat_assum `(HD fn.fn_blocks).bb_label = t.vs_current_bb` (fn hl =>
    PURE_REWRITE_TAC [GSYM hl] >> RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM hl])) >>
  qpat_assum `lookup_block (HD fn.fn_blocks).bb_label fn.fn_blocks = SOME bb` (fn th =>
    RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [th]) >> assume_tac th) >>
  qexists `st` >> simp[] >>
  Cases_on `fmp_stage_before_root infos ctx fn (HD fn.fn_blocks).bb_label
    (SUC (LENGTH users))` >> fs[] >>
  `st.frs_stack = []` by
    (irule fmp_retpc_layout_empty_stack >>
     qexistsl [`bb`, `env`, `fn`, `infos`, `inst`, `states`, `tail`, `users`] >> simp[]) >>
  `regions = []` by fs[] >>
  qexists `[]` >> fs[] >>
  Cases_on `fn_is_context_entry ctx fn` >> fs[] >> metis_tac[fmp_ledger_source_marks_nil]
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

Theorem fmp_stage_retpc_step_with_marks:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = RETPC_PARAM /\
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?s1 n t1.
    r = OK s1 /\ 1 <= n /\ n <= 2 /\
    (!k'. fmp_target_run k' C' fn.fn_name t n t1) /\
    fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom F stk PG
      (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo t1 ts
Proof
  strip_tac >>
  drule fmp_stage_rel_with_marks_imp >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  qpat_assum `fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  drule_all fmp_retpc_layout >>
  disch_then (qx_choosel_then [`users`, `suffix`, `out`]
    (map_every assume_tac o CONJUNCTS)) >>
  `wf_function fn` by fs[o1_fn_shape_def, make_ssa_input_ok_def] >>
  drule_all fmp_stage_retpc_step >> strip_tac >>
  drule_all fmp_retpc_source_step >> strip_tac >>
  `s1 = update_var pc s.vs_return_pc_token s` by fs[] >>
  qexistsl [`s1`, `n`, `t1`] >> simp[] >>
  qpat_x_assum `fmp_stage_rel_with_marks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_stage_rel_with_marks_def]) >>
  qpat_x_assum
    `fmp_stage_rel _ _ _ _ _ _ _ _ _ (step_prov _ _ _ _) _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_stage_rel_def]) >>
  qpat_x_assum `?fn'. lookup_function _ _ = SOME fn' /\ fmp_frame_rel _ _ _ _ _ _ _ _ fn' _ _ _ _ _`
    strip_assume_tac >>
  gvs[] >> simp[fmp_stage_rel_with_marks_def] >>
  (conj_tac >-
    (irule fmp_retpc_frame_marks >>
     fs[update_var_def] >>
     qexistsl [`inst`, `suffix`, `fn_user_param_insts fn`] >> simp[])) >>
  rename1 `fmp_locked_floor _ _ _ _ (update_var _ _ _ with vs_inst_idx := _) _ _ _ limit` >>
  qexists `limit` >> simp[]
QED
