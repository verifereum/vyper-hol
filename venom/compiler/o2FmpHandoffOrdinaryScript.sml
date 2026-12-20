Theory o2FmpHandoffOrdinary
Ancestors
  o2FmpHandoffFrame o2FmpFrameInvariant o2FmpSourceSites o2FmpCallEntry o2FmpBlockExit
  o2FmpLoweringHandoffDefs o2FmpSplice o2PassContract o1PassContract o2UnitShapeDefs fmpStageFocus fmpStageRel o1LowerDloadShared
  fmpStageFmpStepsDallocaExec fmpStageDallocaInput fmpStageReclaimSound fmpStageBlockSim
  fmpStageFmpStepsCallAbi fmpStageFmpStepsInvokePosition fmpEntryRootPhase
  fmpStageRunnerFacts fmpStageOpBase lowerDloadPtrLiveFrames o1LowerDloadStackFunctions
  fmpLowerSequenceExec words fmpStageFmpStepsRetpcControl fmpRestoreEraseEntry fmpLowerDefs
  fmpStageFmpStepsRestoreIdle fmpStageFmpStepsRestoreControl fmpRestoreCheck
  ctxLookupAgreeHelpers
  fmpWfDefs fmpAnalysisDefs contextCodegenRel contextActiveInstProps dftGasToListReachBoundary
  makeSsaCurrentLiveTransport cfgDefs analysisSimDefs venomWf
  contextCodegenRelProps venomExecProps[qualified] venomInstProofs venomExecProofs
  venomExecSemantics venomState venomInst analysisSimDefs runInstsProps instIdxIndep
  ptrDiscipline ptrStaticDiscipline ptrSafeRun decodeStopReach decodeAbortDefs frameContinuationReplay
  gasOracleReplay gasCount codegenRel passSimulationDefs venomStepProps[qualified]
  finite_map option list rich_list arithmetic

Theorem fmp_handoff_dalloca_floor:
  wf_function g /\ all_reachable g /\ g.fn_fmp_signature = NONE /\
  ctx.ctx_entry = X.ctx_entry /\
  fmp_stage_lowered infos ctx runner g g' /\ active_inst g i s /\
  i.inst_opcode = DALLOCA /\
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
    sm stk fl elo lo s ==>
  ?n. fl = SOME n /\ fmp0 <= n /\ n <= lo
Proof
  strip_tac >>
  `MEM i (fn_insts g)` by metis_tac[active_inst_mem_fn_insts] >>
  drule_all fmp_dalloca_lowered_needs >> strip_tac >>
  drule_all fmp_stage_root_exists >> strip_tac >>
  `fn_is_context_entry ctx g = fn_is_context_entry X g` by
    simp[fn_is_context_entry_def] >>
  Cases_on `fn_is_context_entry X g`
  >- (`?bb. lookup_block s.vs_current_bb g.fn_blocks = SOME bb /\
           get_instruction bb s.vs_inst_idx = SOME i` by
        metis_tac[active_inst_lookup_distinct, wf_function_def] >>
      drule lookup_block_label >> strip_tac >>
      drule lookup_block_MEM >> strip_tac >>
      `MEM s.vs_current_bb (cfg_analyze g).cfg_dfs_pre` by
        (irule current_all_labels_dfs_pre >>
         simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
      `MEM bb (fmp_entry_touch_blocks infos g)` by
        (fs[get_instruction_def] >>
         simp[fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
         qexists_tac `i` >> simp[fmp_opcode_needs_fmp_def] >> metis_tac[EL_MEM]) >>
      `fmp_stage_entry_phase infos ctx g s.vs_current_bb s.vs_inst_idx =
        FmpAfterUse` by
        (fs[get_instruction_def] >>
         `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
           [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
         drule_all fmp_stage_entry_touch_locked >> simp[]) >>
      fs[fmp_stretch_frame_inv_def]) >>
  `~fn_is_context_entry ctx g` by fs[] >>
  drule_all fmp_call_lowered_signature_root >> strip_tac >>
  `fmp_sig_flag (\sig. sig.fms_has_fmp_param) g'` by simp[fmp_sig_flag_def] >>
  Cases_on `fl` >> fs[fmp_stretch_frame_inv_def, fmp_stretch_floor_def]
QED

Theorem source_frame_sites_stack_gas:
  stack_gas_variant stk stk' ==>
  (source_frame_sites raw0 stk PG G g s <=>
   source_frame_sites raw0 stk' PG G g s)
Proof
  strip_tac >>
  `fmp_frame_base raw0 stk' = fmp_frame_base raw0 stk` by
    metis_tac[fmp_stack_gas_variant_base] >>
  `EVERY (\f. w2n f.cf_state.vs_fmp <= w2n s.vs_fmp) stk =
   EVERY (\f. w2n f.cf_state.vs_fmp <= w2n s.vs_fmp) stk'` by
    (`MAP (\f. f.cf_state.vs_fmp) stk = MAP (\f. f.cf_state.vs_fmp) stk'` by
       (simp[MAP_EQ_LIST_REL] >>
        qpat_x_assum `stack_gas_variant _ _` mp_tac >>
        simp[stack_gas_variant_def] >> strip_tac >>
        conj_tac >- metis_tac[LIST_REL_LENGTH] >>
        irule LIST_REL_mono >> goal_assum (drule_at Any) >> rpt strip_tac >>
        BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
        qpat_assum `_ = _ with cf_state := _`
          (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >> simp[]) >>
     pop_assum (mp_tac o Q.AP_TERM `EVERY (\w. w2n w <= w2n s.vs_fmp)`) >>
     simp[EVERY_MAP]) >>
  simp[source_frame_sites_def]
QED

Theorem fmp_handoff_next_active:
  wf_function g /\ lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\ ~is_terminator i.inst_opcode /\
  step_inst k X i s = OK u ==>
  ?j. active_inst g j (u with vs_inst_idx := SUC s.vs_inst_idx) /\
      get_instruction b (SUC s.vs_inst_idx) = SOME j
Proof
  strip_tac >>
  drule_all step_preserves_control_flow >> strip_tac >>
  drule lookup_block_MEM >> strip_tac >>
  `bb_well_formed b` by fs[wf_function_def, EVERY_MEM] >>
  `SUC s.vs_inst_idx < LENGTH b.bb_instructions` by
    (irule venomExecPropsTheory.non_terminator_not_last >>
     fs[get_instruction_def, AllCaseEqs()]) >>
  qexists_tac `EL (SUC s.vs_inst_idx) b.bb_instructions` >>
  simp[get_instruction_def] >>
  irule lookup_instruction_active >> simp[get_instruction_def] >>
  qexists_tac `b` >> simp[get_instruction_def]
QED

Theorem fmp_handoff_prefix_single:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b /\
  get_instruction b t.vs_inst_idx = SOME i /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst k fr.hfr_target i t = OK u ==>
  fmp_handoff_prefix fr b t 1 (u with vs_inst_idx := SUC t.vs_inst_idx)
    (if i.inst_opcode = GAS then 1 else 0)
Proof
  strip_tac >>
  `t.vs_inst_idx < LENGTH b.bb_instructions /\
    EL t.vs_inst_idx b.bb_instructions = i` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `TAKE 1 (DROP t.vs_inst_idx b.bb_instructions) = [i]` by
    simp[LIST_EQ_REWRITE, LENGTH_TAKE, LENGTH_DROP, EL_TAKE, EL_DROP] >>
  `!fuel. step_inst fuel fr.hfr_target i t = OK u` by
    metis_tac[step_inst_non_invoke] >>
  Cases_on `i.inst_opcode = GAS` >>
  simp[fmp_handoff_prefix_def, fmp_target_run_def, run_insts_singleton, ADD1]
QED

Theorem fmp_handoff_step_reach:
  fmp_handoff_reach fr p i G tn s /\
  active_inst fr.hfr_fn i s /\ active_inst fr.hfr_fn j
    (u with vs_inst_idx := SUC s.vs_inst_idx) /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  step_inst 0 fr.hfr_source i s = OK u /\
  pre = gas_prefix (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings ==>
  fmp_handoff_reach fr (p ++ pre) j
    (step_prov fr.hfr_params G i u) (step_taint i s u tn)
    (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  `gas_count_step 0 fr.hfr_source i s = if i.inst_opcode = GAS then 1 else 0` by
    simp[Once gas_count_step_def] >>
  `!zs. step_inst 0 fr.hfr_source i (s with vs_gas_readings := pre ++ zs) =
         OK (u with vs_gas_readings := zs)` by
    (mp_tac (Q.INST [`N` |-> `0`, `C` |-> `fr.hfr_source`, `c` |->
      `gas_count_step 0 fr.hfr_source i s`] step_inst_ok_replay) >>
     simp[terminates_def] >> metis_tac[]) >>
  PURE_REWRITE_TAC [fmp_handoff_reach_def, GSYM APPEND_ASSOC] >> qx_gen_tac `zs` >>
  qpat_x_assum `fmp_handoff_reach _ _ _ _ _ _`
    (qspec_then `pre ++ zs` strip_assume_tac o REWRITE_RULE [fmp_handoff_reach_def]) >>
  `active_inst fr.hfr_fn i (s with vs_gas_readings := pre ++ zs) /\
   active_inst fr.hfr_fn j
    ((u with vs_gas_readings := zs) with vs_inst_idx := SUC s.vs_inst_idx)` by
    (fs[active_inst_def] >> metis_tac[]) >>
  qpat_x_assum `!zs. step_inst _ _ _ _ = _` (qspec_then `zs` assume_tac) >>
  qexists_tac `ss` >> simp[] >>
  mp_tac (Q.SPECL [`F`, `fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ (pre ++ zs))`,
    `fr.hfr_source`, `ss`, `fr.hfr_params`, `G`, `tn`, `fr.hfr_fn`, `i`, `j`,
    `s with vs_gas_readings := pre ++ zs`, `u with vs_gas_readings := zs`, `0`]
    frame_reachable_next) >>
  simp[step_taint_def, mem_taint_def, new_site_bytes_def, step_writes_def,
       written_taint_def, out_taint_def, store_taint_def, imm_taint_def,
       source_memory_write_ranges_def, fixed_source_write_range_def,
       sized_source_write_range_def, step_prov_def, out_prov_def, lookup_var_def,
       venom_state_fupdfupds_comp] >>
  metis_tac[]
QED

Theorem fmp_handoff_step_guarded:
  fmp_handoff_frame_pre fr F D p sm lo fl G tn i s t /\
  ~decode_stop G tn fr.hfr_fn s /\
  lookup_block s.vs_current_bb fr.hfr_fn.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\
  active_inst fr.hfr_fn j (u with vs_inst_idx := SUC s.vs_inst_idx) /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  step_inst 0 fr.hfr_source i s = OK u /\
  p1 = p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings ==>
  ?ss. stack_gas_variant fr.hfr_stack ss /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      (fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p1 ++ u.vs_gas_readings))
      fr.hfr_source ss fr.hfr_params (step_prov fr.hfr_params G i u)
      (step_taint i s u tn) fr.hfr_fn j (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  qpat_x_assum `fmp_handoff_frame_pre _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  Cases_on `i.inst_opcode = GAS`
  >- (`fmp_handoff_reach fr p1 j (step_prov fr.hfr_params G i u)
        (step_taint i s u tn) (u with vs_inst_idx := SUC s.vs_inst_idx)` by
       (mp_tac (Q.INST [`p` |-> `p`, `pre` |-> `gas_prefix 1 s.vs_gas_readings`]
          fmp_handoff_step_reach) >> fs[]) >>
      qpat_x_assum `fmp_handoff_reach _ _ j _ _ _`
        (qspec_then `u.vs_gas_readings` (qx_choose_then `post_stk` strip_assume_tac) o
         REWRITE_RULE [fmp_handoff_reach_def]) >>
      qexists_tac `post_stk` >>
      fs[venom_state_fupdfupds_comp] >>
      irule frame_reachable_after_nonwindow_while_not_decode_stop >>
      conj_tac
      >- (qexists_tac `b` >> fs[get_instruction_def, AllCaseEqs()] >>
          metis_tac[read_window_opcode_facts]) >>
      gvs[APPEND_ASSOC]) >>
  `u.vs_gas_readings = s.vs_gas_readings` by
    (mp_tac (Q.SPECL [`0`, `fr.hfr_source`, `i`, `s`] (CONJUNCT1 gas_count_suffix)) >>
     simp[Once gas_count_step_def, gas_count_suffix_def]) >>
  qpat_x_assum `?ss. stack_gas_variant _ ss /\ frame_reachable_while F _ _ _ ss _ _ _ _ _ _`
    (qx_choose_then `pre_stk` strip_assume_tac) >>
  qexists_tac `pre_stk` >>
  fs[] >>
  mp_tac (Q.SPECL [`F`, `\G tn fn (i:instruction) s. ~decode_stop G tn fn s`,
    `fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ t.vs_gas_readings)`,
    `fr.hfr_source`, `pre_stk`, `fr.hfr_params`, `G`, `tn`, `fr.hfr_fn`,
    `i`, `j`, `s`, `u`, `0`] frame_reachable_while_next) >>
  simp[]
QED

Theorem fmp_handoff_frame_sync:
  fmp_handoff_frame fr restored D sm lo fl G tn s t ==>
  s.vs_current_bb = t.vs_current_bb /\
  s.vs_gas_readings = t.vs_gas_readings
Proof
  rw[fmp_handoff_frame_def, LET_THM] >>
  fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def, LET_THM, ld_shared_agree_def]
QED

Theorem fmp_handoff_ordinary_post:
  wf_function fr.hfr_fn /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u /\
  fmp_handoff_prefix fr b' t n v (if i.inst_opcode = GAS then 1 else 0) /\
  DRESTRICT sm1 {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack}
    = DRESTRICT sm {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} /\
  fmp_handoff_frame fr F D sm1 lo1 fl
    (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
    (u with vs_inst_idx := SUC s.vs_inst_idx) v ==>
  ?j. fmp_handoff_point fr D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0)
                  t.vs_gas_readings)
        sm1 lo1 fl (step_prov fr.hfr_params G i u)
        (step_taint i (fmp_handoff_align s t) u tn)
        j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  strip_tac >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  `a.vs_current_bb = s.vs_current_bb /\ a.vs_inst_idx = s.vs_inst_idx /\
   a.vs_gas_readings = t.vs_gas_readings` by simp[Abbr `a`, fmp_handoff_align_def] >>
  qpat_x_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  `~decode_stop G tn fr.hfr_fn a` by simp[Abbr `a`, fmp_handoff_align_def, decode_stop_gas_readings] >>
  `lookup_block a.vs_current_bb fr.hfr_fn.fn_blocks = SOME b /\
   get_instruction b a.vs_inst_idx = SOME i` by simp[] >>
  drule_all fmp_handoff_next_active >> simp[] >>
  disch_then (qx_choose_then `j` strip_assume_tac) >>
  `u.vs_current_bb = s.vs_current_bb` by
    (drule_all step_preserves_control_flow >> simp[]) >>
  qexists_tac `j` >>
  `v.vs_gas_readings = u.vs_gas_readings /\ v.vs_current_bb = u.vs_current_bb` by
    (drule fmp_handoff_frame_sync >> simp[]) >>
  qpat_assum `fmp_handoff_frame_pre _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
  `t.vs_current_bb = s.vs_current_bb` by
    (qpat_assum `fmp_handoff_frame _ _ _ sm _ _ _ _ _ _` (mp_tac o MATCH_MP fmp_handoff_frame_sync) >>
     simp[fmp_handoff_align_def]) >>
  `fmp_handoff_align (u with vs_inst_idx := SUC s.vs_inst_idx) v =
    (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    simp[fmp_handoff_align_def, venom_state_fupdfupds_comp] >>
  `?ss. stack_gas_variant fr.hfr_stack ss /\
         frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
           (fmp_src_root fr.hfr_root fr.hfr_raw_fmp
             ((p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings) ++
               u.vs_gas_readings)) fr.hfr_source ss fr.hfr_params
           (step_prov fr.hfr_params G i u) (step_taint i a u tn) fr.hfr_fn j
           (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (mp_tac (Q.INST [`s` |-> `a`, `p1` |->
       `p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings`]
       fmp_handoff_step_guarded) >> simp[] >> metis_tac[]) >>
  drule_all venomStepPropsTheory.step_inst_ok_halted >> strip_tac >>
  `~u.vs_halted` by fs[Abbr `a`] >>
  simp[fmp_handoff_point_def, fmp_handoff_frame_pre_def] >>
  rpt conj_tac
  >- (mp_tac (Q.INST [`s` |-> `a`, `pre` |->
       `gas_prefix (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings`]
       fmp_handoff_step_reach) >> simp[Abbr `a`, fmp_handoff_align_def])
  >- (qexists_tac `ss` >> simp[])
  >- fs[]
  >- (qpat_assum `fmp_handoff_prefix _ _ _ _ _ _`
        (qspec_then `0` assume_tac o CONJUNCT1 o REWRITE_RULE [fmp_handoff_prefix_def]) >>
      mp_tac (Q.INST [`k` |-> `0`, `C'` |-> `fr.hfr_target`, `name` |-> `fr.hfr_fn'.fn_name`,
        `fn'` |-> `fr.hfr_fn'`, `bb'` |-> `b'`, `u` |-> `v`] fmp_payload_alias_run) >>
      simp[] >> metis_tac[])
  >> mp_tac (Q.INST [`fn` |-> `fr.hfr_fn`, `bb` |-> `b`] fmp_forward_position_next) >>
  fs[]
QED

Theorem fmp_handoff_kept_post_sites:
  wf_function fr.hfr_fn' /\ MEM fr.hfr_fn fr.hfr_source.ctx_functions /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  ~is_terminator i.inst_opcode /\ ~MEM i.inst_opcode [INVOKE; DALLOCA; SETFMP] /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u /\
  active_inst fr.hfr_fn' i t /\ step_inst 0 fr.hfr_target i t = OK v /\
  (?(seed:num).
    (fn_is_context_entry fr.hfr_source fr.hfr_fn ==> fl = NONE \/ fl = SOME seed) /\
    fmp_stretch_frame_inv fr.hfr_infos fr.hfr_context fr.hfr_runner seed
      fr.hfr_source fr.hfr_fn fr.hfr_fn' (w2n fr.hfr_root.vs_initial_fmp)
      (w2n fr.hfr_raw_fmp) fr.hfr_eom sm fr.hfr_stack fl fr.hfr_entry_lo lo
      (fmp_handoff_align s t) /\
    fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
      (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
      (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack)
      fr.hfr_entry_lo lo F fr.hfr_fn fr.hfr_fn' fr.hfr_params
      (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      (u with vs_inst_idx := SUC s.vs_inst_idx) (v with vs_inst_idx := SUC t.vs_inst_idx) fl) /\
  source_frame_sites (w2n fr.hfr_raw_fmp) fr.hfr_stack fr.hfr_params
    (step_prov fr.hfr_params G i u) fr.hfr_fn (u with vs_inst_idx := SUC s.vs_inst_idx)
  ==>
  get_instruction b' t.vs_inst_idx = SOME i /\
  ?v1 j.
    fmp_handoff_prefix fr b' t 1 v1 (if i.inst_opcode = GAS then 1 else 0) /\
    fmp_handoff_point fr D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0)
                       t.vs_gas_readings)
      sm lo fl (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v1
Proof
  strip_tac >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qpat_assum `fmp_handoff_frame_pre _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
  qpat_assum `fmp_handoff_root fr D` (assume_tac o REWRITE_RULE [fmp_handoff_root_def]) >>
  drule_all fmp_stretch_root_wf >> strip_tac >>
  `wf_function fr.hfr_fn` by fs[EVERY_MEM] >>
  `get_instruction b' t.vs_inst_idx = SOME i` by
    (qpat_x_assum `active_inst fr.hfr_fn' i t` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
     `bb = b'` by metis_tac[wf_lookup_block, optionTheory.SOME_11] >>
     gvs[get_instruction_def]) >>
  `fmp_handoff_prefix fr b' t 1 (v with vs_inst_idx := SUC t.vs_inst_idx)
       (if i.inst_opcode = GAS then 1 else 0)` by
    (irule fmp_handoff_prefix_single >> fs[] >> qexists_tac `0` >> simp[]) >>
  `fmp_handoff_frame fr F D sm lo fl (step_prov fr.hfr_params G i u)
    (step_taint i (fmp_handoff_align s t) u tn) (u with vs_inst_idx := SUC s.vs_inst_idx)
    (v with vs_inst_idx := SUC t.vs_inst_idx)` by
    (simp[fmp_handoff_frame_def, LET_THM] >>
     qexists_tac `seed` >> simp[] >>
     `fmp_stage_lowered fr.hfr_infos fr.hfr_context fr.hfr_runner fr.hfr_fn fr.hfr_fn'` by
       fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
     drule_all fmp_stretch_frame_inv_ordinary >>
     simp[fmp_handoff_align_def]) >>
  simp[] >> qexists_tac `v with vs_inst_idx := SUC t.vs_inst_idx` >>
  mp_tac (Q.INST [`sm1` |-> `sm`, `lo1` |-> `lo`, `n` |-> `1`,
    `v` |-> `v with vs_inst_idx := SUC t.vs_inst_idx`] fmp_handoff_ordinary_post) >>
  fs[]
QED

Theorem fmp_handoff_kept_post_layout:
  wf_function fr.hfr_fn' /\ MEM fr.hfr_fn fr.hfr_source.ctx_functions /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  ~is_terminator i.inst_opcode /\ ~MEM i.inst_opcode [INVOKE; DALLOCA; SETFMP] /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u /\
  active_inst fr.hfr_fn' i t /\ step_inst 0 fr.hfr_target i t = OK v /\
  (?(seed:num).
    (fn_is_context_entry fr.hfr_source fr.hfr_fn ==> fl = NONE \/ fl = SOME seed) /\
    fmp_stretch_frame_inv fr.hfr_infos fr.hfr_context fr.hfr_runner seed
      fr.hfr_source fr.hfr_fn fr.hfr_fn' (w2n fr.hfr_root.vs_initial_fmp)
      (w2n fr.hfr_raw_fmp) fr.hfr_eom sm fr.hfr_stack fl fr.hfr_entry_lo lo
      (fmp_handoff_align s t) /\
    fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
      (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
      (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack)
      fr.hfr_entry_lo lo F fr.hfr_fn fr.hfr_fn' fr.hfr_params
      (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      (u with vs_inst_idx := SUC s.vs_inst_idx) (v with vs_inst_idx := SUC t.vs_inst_idx) fl) /\
  source_frame_sites (w2n fr.hfr_raw_fmp) fr.hfr_stack fr.hfr_params
    (step_prov fr.hfr_params G i u) fr.hfr_fn (u with vs_inst_idx := SUC s.vs_inst_idx)
  ==>
  get_instruction b' t.vs_inst_idx = SOME i /\
  ?v1 sm1 lo1 j.
    fmp_handoff_prefix fr b' t 1 v1 (if i.inst_opcode = GAS then 1 else 0) /\
    fmp_handoff_point fr D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0)
                       t.vs_gas_readings)
      sm1 lo1 fl (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v1
Proof
  strip_tac >> mp_tac fmp_handoff_kept_post_sites >> simp[] >>
  (impl_tac >- (qexists_tac `seed` >> simp[])) >> metis_tac[]
QED

Theorem fmp_handoff_kept_post:
  wf_function fr.hfr_fn' /\ MEM fr.hfr_fn fr.hfr_source.ctx_functions /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  ~is_terminator i.inst_opcode /\ ~MEM i.inst_opcode [INVOKE; DALLOCA; SETFMP] /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u /\
  active_inst fr.hfr_fn' i t /\ step_inst 0 fr.hfr_target i t = OK v /\
  (?(seed:num).
    (fn_is_context_entry fr.hfr_source fr.hfr_fn ==> fl = NONE \/ fl = SOME seed) /\
    fmp_stretch_frame_inv fr.hfr_infos fr.hfr_context fr.hfr_runner seed
      fr.hfr_source fr.hfr_fn fr.hfr_fn' (w2n fr.hfr_root.vs_initial_fmp)
      (w2n fr.hfr_raw_fmp) fr.hfr_eom sm fr.hfr_stack fl fr.hfr_entry_lo lo
      (fmp_handoff_align s t) /\
    fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
      (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
      (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack)
      fr.hfr_entry_lo lo F fr.hfr_fn fr.hfr_fn' fr.hfr_params
      (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      (u with vs_inst_idx := SUC s.vs_inst_idx) (v with vs_inst_idx := SUC t.vs_inst_idx) fl) /\
  source_frame_sites (w2n fr.hfr_raw_fmp) fr.hfr_stack fr.hfr_params
    (step_prov fr.hfr_params G i u) fr.hfr_fn (u with vs_inst_idx := SUC s.vs_inst_idx)
  ==>
  ?n v1 sm1 lo1 j.
    fmp_handoff_prefix fr b' t n v1 (if i.inst_opcode = GAS then 1 else 0) /\
    fmp_handoff_point fr D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0)
                       t.vs_gas_readings)
      sm1 lo1 fl (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v1
Proof
  strip_tac >> mp_tac fmp_handoff_kept_post_layout >> simp[] >>
  impl_tac >- (qexists_tac `seed` >> simp[]) >> metis_tac[]
QED

Theorem fmp_handoff_reach_stack:
  fmp_handoff_reach fr p i G tn s /\ stack_gas_variant fr.hfr_stack stk ==>
  !zs. ?ss. stack_gas_variant stk ss /\
    frame_reachable F (fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ zs))
      fr.hfr_source ss fr.hfr_params G tn fr.hfr_fn i
      (s with vs_gas_readings := zs)
Proof
  simp[fmp_handoff_reach_def] >> strip_tac >>
  drule fmp_stack_gas_variant_equiv >> metis_tac[]
QED

Theorem fmp_handoff_focus_stack:
  stack_gas_variant fr.hfr_stack stk /\
  fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
    (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
    (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack)
    fr.hfr_entry_lo lo restored fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn s t fl ==>
  fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
    (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
    (fmp_frame_base (w2n fr.hfr_raw_fmp) stk)
    fr.hfr_entry_lo lo restored fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn s t fl
Proof
  strip_tac >> drule fmp_stack_gas_variant_base >> simp[]
QED

Theorem fmp_handoff_scalar_ordinary_sites:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  MEM i.inst_opcode [ADD; SUB; MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD;
    SLT; SGT; ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET] /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  get_instruction b' t.vs_inst_idx = SOME i /\
  ?v j.
    fmp_handoff_prefix fr b' t 1 v 0 /\
    fmp_handoff_point fr D p sm lo fl (step_prov fr.hfr_params G i u)
      (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  strip_tac >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qpat_assum `fmp_handoff_frame_pre _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
  qpat_assum `fmp_handoff_root fr D` (assume_tac o REWRITE_RULE [fmp_handoff_root_def]) >>
  qpat_assum `fmp_handoff_frame _ _ _ _ _ _ _ _ _ _`
    (qx_choose_then `seed` strip_assume_tac o SRULE [fmp_handoff_frame_def, LET_THM]) >>
  qpat_x_assum `?ss. stack_gas_variant _ ss /\ frame_reachable_while F _ _ _ ss _ _ _ _ _ _`
    (qx_choose_then `stk` strip_assume_tac) >>
  drule_all fmp_handoff_reach_stack >> strip_tac >>
  drule_all fmp_handoff_focus_stack >> strip_tac >>
  drule source_frame_sites_stack_gas >> strip_tac >>
  `source_frame_sites (w2n fr.hfr_raw_fmp) stk fr.hfr_params G fr.hfr_fn
      (fmp_handoff_align s t)` by metis_tac[] >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  `~decode_stop G tn fr.hfr_fn (fmp_handoff_align s t)` by
    simp[fmp_handoff_align_def, decode_stop_gas_readings] >>
  `terminates (OK u) /\ i.inst_opcode <> GAS /\ ~is_terminator i.inst_opcode /\
   ~MEM i.inst_opcode [INVOKE; DALLOCA; SETFMP]` by
    (fs[MEM, terminates_def, is_terminator_def] >> metis_tac[]) >>
  `?v. active_inst fr.hfr_fn' i t /\ step_inst 0 fr.hfr_target i t = OK v /\
    fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
      (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
      (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack)
      fr.hfr_entry_lo lo F fr.hfr_fn fr.hfr_fn' fr.hfr_params
      (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      (u with vs_inst_idx := SUC s.vs_inst_idx) (v with vs_inst_idx := SUC t.vs_inst_idx) fl /\
    source_frame_sites (w2n fr.hfr_raw_fmp) fr.hfr_stack fr.hfr_params
      (step_prov fr.hfr_params G i u) fr.hfr_fn (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (Cases_on `MEM i.inst_opcode [ADD; SUB]`
     >- (drule_all fmp_stretch_affine_step >>
         disch_then (qx_choosel_then [`s1`, `t1`] strip_assume_tac) >>
         qexists_tac `t1` >> drule fmp_stack_gas_variant_base >> strip_tac >>
         fs[fmp_handoff_align_def]) >>
     `MEM i.inst_opcode [MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD;
       SLT; SGT; ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET]` by
       (fs[MEM] >> metis_tac[]) >>
     drule_all fmp_stretch_clean_scalar_step >>
     disch_then (qx_choosel_then [`s1`, `t1`] strip_assume_tac) >>
     qexists_tac `t1` >> drule fmp_stack_gas_variant_base >> strip_tac >>
     fs[fmp_handoff_align_def]) >>
  mp_tac fmp_handoff_kept_post_sites >> simp[] >>
  impl_tac >- (qexists_tac `seed` >> simp[]) >>
  simp[]
QED

Theorem fmp_handoff_scalar_ordinary_layout:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  MEM i.inst_opcode [ADD; SUB; MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD;
    SLT; SGT; ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET] /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  get_instruction b' t.vs_inst_idx = SOME i /\
  ?v sm1 lo1 j.
    fmp_handoff_prefix fr b' t 1 v 0 /\
    fmp_handoff_point fr D p sm1 lo1 fl (step_prov fr.hfr_params G i u)
      (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  strip_tac >> mp_tac fmp_handoff_scalar_ordinary_sites >> simp[] >> metis_tac[]
QED

Theorem fmp_handoff_scalar_ordinary:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  MEM i.inst_opcode [ADD; SUB; MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD;
    SLT; SGT; ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET] /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  ?n v sm1 lo1 j.
    fmp_handoff_prefix fr b' t n v 0 /\
    fmp_handoff_point fr D p sm1 lo1 fl (step_prov fr.hfr_params G i u)
      (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  strip_tac >> drule_all fmp_handoff_scalar_ordinary_layout >> metis_tac[]
QED

Theorem fmp_stretch_reachable_entry_stack:
  fmp_stretch_root D X X' vs' fmp eom /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn g i s ==>
  (stk = [] <=> fn_is_context_entry X g)
Proof
  strip_tac >>
  `?names. callee_first names X.ctx_functions` by
    fs[fmp_stretch_root_def, fmp_stage_input_def] >>
  drule frame_reachable_entry_frame >> strip_tac >>
  Cases_on `stk`
  >- (gvs[fn_is_context_entry_def] >> metis_tac[lookup_function_selected_name]) >>
  simp[fn_is_context_entry_def] >> strip_tac >> gvs[] >>
  drule fmp_frame_reachable_entry_last >> disch_then drule >> strip_tac >>
  drule dload_frame_live_order >> disch_then drule >> strip_tac >>
  qpat_x_assum `!i j. _` (qspecl_then [`0`, `SUC (LENGTH t)`] mp_tac) >>
  `EL (LENGTH t) (h.cf_fn :: MAP (\f. f.cf_fn) t) =
   LAST (h.cf_fn :: MAP (\f. f.cf_fn) t)` by simp[LAST_EL] >>
  fs[LAST_DEF] >> metis_tac[ld_list_precedes_irrefl]
QED

Theorem fmp_stretch_running_floor:
  fmp_stretch_root D X X' vs' fmp eom /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn g i s /\
  stack_gas_variant stk0 stk /\
  fmp_stretch_frame_inv infos ctx runner seed X g g' (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom sm stk0 fl elo lo s /\
  (fn_is_context_entry X g ==> elo = w2n vs'.vs_initial_fmp) ==>
  elo < dimword (:256) /\
  (stk = [] ==> !z. fl = SOME z ==>
     z <= w2n fmp /\ ?ending. FLOOKUP g.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl)
Proof
  strip_tac >>
  drule_all fmp_stretch_reachable_entry_stack >> strip_tac >>
  fs[fmp_stretch_frame_inv_def] >>
  Cases_on `stk` >> fs[w2n_lt] >>
  conj_tac
  >- (qpat_x_assum `fmp_frontier_rel _ _ _ _` (mp_tac o MATCH_MP fmp_frontier_rel_le) >>
      metis_tac[w2n_lt, LESS_EQ_LESS_TRANS]) >>
  Cases_on `stk0` >- fs[stack_gas_variant_def] >>
  drule fmp_stack_gas_variant_floor >> disch_then (fn th => simp[GSYM th])
QED

Theorem fmp_handoff_target_run_slice:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b ==>
  (fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name t n u <=>
   t.vs_inst_idx + n <= LENGTH b.bb_instructions /\
   ?u0. run_insts k fr.hfr_target (TAKE n (DROP t.vs_inst_idx b.bb_instructions)) t = OK u0 /\
     u = u0 with vs_inst_idx := t.vs_inst_idx + n)
Proof
  strip_tac >> simp[fmp_target_run_def] >> metis_tac[]
QED

Theorem fmp_handoff_prefix_append:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b /\
  lookup_block u.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b /\
  fmp_handoff_prefix fr b t n u c /\ fmp_handoff_prefix fr b u m v d ==>
  fmp_handoff_prefix fr b t (n + m) v (c + d)
Proof
  strip_tac >>
  qpat_assum `lookup_function _ _ = SOME _` (fn fn_lookup =>
    map_every (fn st =>
      qpat_assum `lookup_block (^st:venom_state).vs_current_bb _ = SOME b`
        (fn block_lookup => assume_tac
          (GEN_ALL (MATCH_MP fmp_handoff_target_run_slice (CONJ fn_lookup block_lookup)))))
      [``t:venom_state``, ``u:venom_state``]) >>
  fs[fmp_handoff_prefix_def, FORALL_AND_THM] >>
  rpt (qpat_x_assum `_ <= LENGTH _ /\ _` (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!k. ?x. run_insts _ _ (TAKE n _) t = _ /\ _`
    (qspec_then `0` (qx_choose_then `uz` strip_assume_tac)) >>
  `u.vs_inst_idx = t.vs_inst_idx + n` by simp[] >>
  `TAKE (n + m) (DROP t.vs_inst_idx b.bb_instructions) =
    TAKE n (DROP t.vs_inst_idx b.bb_instructions) ++ TAKE m (DROP u.vs_inst_idx b.bb_instructions)` by
    (PURE_ONCE_REWRITE_TAC [TAKE_SUM] >> simp[DROP_DROP_T, ADD_COMM]) >>
  `TAKE (m + n) (DROP t.vs_inst_idx b.bb_instructions) =
    TAKE n (DROP t.vs_inst_idx b.bb_instructions) ++ TAKE m (DROP u.vs_inst_idx b.bb_instructions)` by
    metis_tac[ADD_COMM] >>
  fs[EVERY_APPEND, FILTER_APPEND, LENGTH_APPEND] >>
  qx_gen_tac `k` >>
  qpat_x_assum `!k. ?x. run_insts _ _ (TAKE n _) t = _ /\ _`
    (qspec_then `k` (qx_choose_then `u0` strip_assume_tac)) >>
  qpat_x_assum `!k. ?x. run_insts _ _ (TAKE m _) _ = _ /\ _`
    (qspec_then `k` (qx_choose_then `v0` strip_assume_tac)) >>
  mp_tac (Q.SPECL [`k`, `fr.hfr_target`, `TAKE m (DROP (n + t.vs_inst_idx) b.bb_instructions)`,
      `u0`, `n + t.vs_inst_idx`] run_insts_idx_indep) >>
  `run_insts k fr.hfr_target (TAKE m (DROP (n + t.vs_inst_idx) b.bb_instructions))
      (u0 with vs_inst_idx := n + t.vs_inst_idx) = OK v0` by metis_tac[] >>
  simp[run_insts_append] >>
  Cases_on `run_insts k fr.hfr_target (TAKE m (DROP (n + t.vs_inst_idx) b.bb_instructions)) u0` >>
  simp[exec_result_map_def, venom_state_fupdfupds_comp] >>
  metis_tac[ADD_ASSOC, ADD_COMM]
QED

Theorem fmp_handoff_retpc_prefix_code:
  fr.hfr_fn.fn_fmp_signature = NONE /\
  ~fn_is_context_entry fr.hfr_context fr.hfr_fn /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  active_inst fr.hfr_fn i s /\ i.inst_opcode = RETPC_PARAM /\
  fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
    (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
    (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack)
    fr.hfr_entry_lo lo F fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn s t fl /\
  fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
    (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
    (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack)
    fr.hfr_entry_lo lo F fr.hfr_fn fr.hfr_fn' fr.hfr_params G1 tn1
    (u with vs_inst_idx := SUC s.vs_inst_idx) v fl /\
  u.vs_current_bb = s.vs_current_bb /\
  (!k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name t n v) ==>
  fmp_handoff_prefix fr b' t n v 0 /\
  (TAKE n (DROP t.vs_inst_idx b'.bb_instructions) = [i] \/
   ?id m. TAKE n (DROP t.vs_inst_idx b'.bb_instructions) =
     [mk_inst id FMP_PARAM [Lit (n2w m)] [fr.hfr_runner]; set_param_index (SUC m) i])
Proof
  strip_tac >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G tn s t fl`
    (strip_assume_tac o SRULE [fmp_focus_rel_at_def]) >>
  qpat_x_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t`
    (strip_assume_tac o SRULE [fmp_frame_rel_at_def, LET_THM]) >>
  `fmp_stage_root fr.hfr_infos fr.hfr_context fr.hfr_fn <> NONE ==>
    ~fn_is_context_entry fr.hfr_context fr.hfr_fn` by simp[] >>
  drule_all fmp_retpc_frame_layout >> strip_tac >>
  `?entry rest. fr.hfr_fn.fn_blocks = entry::rest /\
     s.vs_current_bb = entry.bb_label /\
     lookup_block s.vs_current_bb fr.hfr_fn.fn_blocks = SOME entry` by
    (Cases_on `fr.hfr_fn.fn_blocks` >- fs[split_fmp_entry_def] >>
     qexistsl_tac [`h`, `t'`] >> fs[lookup_block_def, FIND_thm]) >>
  `fmp_stage_root_at fr.hfr_infos fr.hfr_context fr.hfr_fn s.vs_current_bb =
    fmp_stage_root fr.hfr_infos fr.hfr_context fr.hfr_fn` by
    gvs[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
  `t.vs_inst_idx = LENGTH users` by
    (mp_tac (Q.INST [`root` |-> `fmp_stage_root fr.hfr_infos fr.hfr_context fr.hfr_fn`,
        `n` |-> `LENGTH users`, `fn` |-> `fr.hfr_fn`,
        `infos` |-> `fr.hfr_infos`, `ctx` |-> `fr.hfr_context`, `inst` |-> `i`]
        fmp_retpc_prefix_tidx) >>
     fs[]) >>
  `v.vs_inst_idx = LENGTH users +
      (if fmp_stage_root fr.hfr_infos fr.hfr_context fr.hfr_fn = NONE then 1 else 2)` by
    (qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1 tn1 _ v fl` mp_tac >>
     simp[fmp_focus_rel_at_def, fmp_frame_rel_at_def, LET_THM] >>
     mp_tac (Q.INST [`root` |-> `fmp_stage_root fr.hfr_infos fr.hfr_context fr.hfr_fn`,
        `fn` |-> `fr.hfr_fn`, `infos` |-> `fr.hfr_infos`, `ctx` |-> `fr.hfr_context`,
        `inst` |-> `i`] fmp_retpc_successor_tidx) >>
     fs[lookup_block_def, FIND_thm, fmp_stage_roots_def, fmp_stage_root_at_def,
        alistTheory.ALOOKUP_def] >> rpt strip_tac >> fs[]) >>
  `n = if fmp_stage_root fr.hfr_infos fr.hfr_context fr.hfr_fn = NONE then 1 else 2` by
    (qpat_assum `!k. fmp_target_run _ _ _ _ _ _`
       (qspec_then `0` (strip_assume_tac o SRULE [fmp_target_run_def])) >>
     qpat_x_assum `v = _ with vs_inst_idx := _` SUBST_ALL_TAC >> fs[] >>
     qpat_x_assum `n + _ = _` mp_tac >> simp[]) >>
  mp_tac (Q.INST [`fn` |-> `fr.hfr_fn`, `fn'` |-> `fr.hfr_fn'`,
    `ctx` |-> `fr.hfr_context`, `infos` |-> `fr.hfr_infos`, `runner` |-> `fr.hfr_runner`,
    `inst` |-> `i`, `lbl` |-> `s.vs_current_bb`] fmp_retpc_target_prefix) >>
  (impl_tac >- fs[] >>
   disch_then (qx_choosel_then [`entry'`, `rest'`, `tail`] strip_assume_tac)) >>
  `fn_entry_label fr.hfr_fn = SOME s.vs_current_bb` by
    (fs[fn_entry_label_def, entry_block_def] >> metis_tac[]) >>
  `b' = entry'` by
    (qpat_x_assum `lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b'` mp_tac >>
     simp[lookup_block_def, FIND_thm] >>
     fs[fn_entry_label_def, entry_block_def]) >>
  Cases_on `fmp_stage_root fr.hfr_infos fr.hfr_context fr.hfr_fn = NONE` >>
  gvs[fmp_handoff_prefix_def, Excl "TAKE1_DROP", Excl "APPEND_ASSOC"] >>
  qpat_assum `b'.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th]) >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >>
  fs[DROP_LENGTH_APPEND, EL_APPEND_EQN, is_terminator_def, set_param_index_def,
     mk_inst_def] >>
  qexists_tac `LENGTH (fn_user_param_insts fr.hfr_fn)` >> simp[]
QED

Theorem fmp_handoff_retpc_prefix_layout:
  fr.hfr_fn.fn_fmp_signature = NONE /\
  ~fn_is_context_entry fr.hfr_context fr.hfr_fn /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  active_inst fr.hfr_fn i s /\ i.inst_opcode = RETPC_PARAM /\
  fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
    (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
    (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack)
    fr.hfr_entry_lo lo F fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn s t fl /\
  fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
    (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
    (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack)
    fr.hfr_entry_lo lo F fr.hfr_fn fr.hfr_fn' fr.hfr_params G1 tn1
    (u with vs_inst_idx := SUC s.vs_inst_idx) v fl /\
  u.vs_current_bb = s.vs_current_bb /\
  (!k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name t n v) ==>
  fmp_handoff_prefix fr b' t n v 0 /\
  (MAP (\i. i.inst_opcode) (TAKE n (DROP t.vs_inst_idx b'.bb_instructions)) = [RETPC_PARAM] \/
   MAP (\i. i.inst_opcode) (TAKE n (DROP t.vs_inst_idx b'.bb_instructions)) = [FMP_PARAM; RETPC_PARAM])
Proof
  strip_tac >> drule_all fmp_handoff_retpc_prefix_code >>
  strip_tac >> simp[mk_inst_def, set_param_index_def]
QED

Theorem fmp_handoff_retpc_prefix:
  fr.hfr_fn.fn_fmp_signature = NONE /\
  ~fn_is_context_entry fr.hfr_context fr.hfr_fn /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  active_inst fr.hfr_fn i s /\ i.inst_opcode = RETPC_PARAM /\
  fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
    (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
    (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack)
    fr.hfr_entry_lo lo F fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn s t fl /\
  fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
    (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
    (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack)
    fr.hfr_entry_lo lo F fr.hfr_fn fr.hfr_fn' fr.hfr_params G1 tn1
    (u with vs_inst_idx := SUC s.vs_inst_idx) v fl /\
  u.vs_current_bb = s.vs_current_bb /\
  (!k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name t n v) ==>
  fmp_handoff_prefix fr b' t n v 0
Proof
  strip_tac >> drule_all fmp_handoff_retpc_prefix_layout >> simp[]
QED

Theorem fmp_handoff_retpc_step_code:
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' ==>
  !D p sm lo fl G tn i s t b' k r.
    fmp_handoff_frame_pre fr F D p sm lo fl G tn i s t /\
    lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
    i.inst_opcode = RETPC_PARAM /\ ~decode_stop G tn fr.hfr_fn s /\
    ~in_revert_forward fr.hfr_fn s /\
    step_inst k fr.hfr_source i s = r /\ terminates r ==>
    ?u n v. r = OK u /\ 1 <= n /\ n <= 2 /\
      (fmp_handoff_prefix fr b' t n v 0 /\
       (TAKE n (DROP t.vs_inst_idx b'.bb_instructions) = [i] \/
        ?id m. TAKE n (DROP t.vs_inst_idx b'.bb_instructions) =
          [mk_inst id FMP_PARAM [Lit (n2w m)] [fr.hfr_runner]; set_param_index (SUC m) i])) /\
      fmp_handoff_frame fr F D sm lo fl
        (step_prov fr.hfr_params G i u) (step_taint i s u tn)
        (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `fmp_handoff_frame_pre _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
  qpat_assum `fmp_handoff_frame _ _ _ _ _ _ _ _ _ _`
    (qx_choose_then `seed` strip_assume_tac o SRULE [fmp_handoff_frame_def, LET_THM]) >>
  qpat_assum `fmp_handoff_root _ _` (assume_tac o REWRITE_RULE [fmp_handoff_root_def]) >>
  qpat_x_assum `?ss. stack_gas_variant _ ss /\ frame_reachable_while F _ _ _ ss _ _ _ _ _ _`
    (qx_choose_then `stk` strip_assume_tac) >>
  drule_all fmp_handoff_reach_stack >> strip_tac >>
  drule_all fmp_handoff_focus_stack >> strip_tac >>
  drule source_frame_sites_stack_gas >> strip_tac >>
  `source_frame_sites (w2n fr.hfr_raw_fmp) stk fr.hfr_params G fr.hfr_fn s` by
    metis_tac[] >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `~fn_is_context_entry fr.hfr_context fr.hfr_fn` by
    (`MEM i (fn_insts fr.hfr_fn)` by metis_tac[active_inst_mem_fn_insts] >>
     fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >>
     gvs[o1_fn_shape_at_def, fn_shape_ok_at_def, fn_is_context_entry_def,
         entry_fn_no_params_def, EVERY_MEM] >> metis_tac[is_param_opcode_def]) >>
  mp_tac (Q.INST [`D` |-> `D`, `X` |-> `fr.hfr_source`, `X'` |-> `fr.hfr_target`,
    `vs'` |-> `fr.hfr_root`, `fmp` |-> `fr.hfr_raw_fmp`, `eom` |-> `fr.hfr_eom`,
    `ctx` |-> `fr.hfr_context`, `infos` |-> `fr.hfr_infos`, `runner` |-> `fr.hfr_runner`,
    `PG` |-> `fr.hfr_params`, `elo` |-> `fr.hfr_entry_lo`, `fn` |-> `fr.hfr_fn`,
    `fn'` |-> `fr.hfr_fn'`, `inst` |-> `i`, `gs` |-> `p ++ t.vs_gas_readings`,
    `r` |-> `step_inst k fr.hfr_source i s`] fmp_stretch_retpc_step) >> simp[] >>
  disch_then (qx_choosel_then [`u`, `n`, `v`] strip_assume_tac) >>
  qexistsl_tac [`u`, `n`, `v`] >> simp[] >>
  `fr.hfr_fn.fn_name = fr.hfr_fn'.fn_name` by metis_tac[lookup_function_selected_name] >>
  `i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
    ~MEM i.inst_opcode [INVOKE; DALLOCA; SETFMP]` by simp[is_terminator_def] >>
  `step_inst k fr.hfr_source i s = OK u` by simp[] >>
  `u.vs_current_bb = s.vs_current_bb` by
    (drule_all step_preserves_control_flow >> simp[]) >>
  `fmp_frame_base (w2n fr.hfr_raw_fmp) stk =
    fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack` by metis_tac[fmp_stack_gas_variant_base] >>
  conj_tac
  >- (irule (SRULE [] fmp_handoff_retpc_prefix_code) >> fs[] >>
      qexistsl_tac [`D`, `G`, `step_prov fr.hfr_params G i u`, `fl`,
        `lo`, `s`, `seed`, `sm`, `tn`, `step_taint i s u tn`, `u`] >>
      fs[]) >>
  simp[fmp_handoff_frame_def, LET_THM] >> qexists_tac `seed` >> fs[] >>
  `fmp_stage_lowered fr.hfr_infos fr.hfr_context fr.hfr_runner fr.hfr_fn fr.hfr_fn'` by
    fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
  irule (Q.INST [`sm_entry` |->
    `DRESTRICT sm {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack}`,
    `k` |-> `k`, `i` |-> `i`, `X'` |-> `fr.hfr_target`,
    `vs'` |-> `fr.hfr_root`, `fmp` |-> `fr.hfr_raw_fmp`, `D` |-> `D`]
    (DISCH_ALL (CONJUNCT1 (UNDISCH fmp_stretch_frame_inv_ordinary)))) >>
  fs[] >> conj_tac
  >- (qexistsl_tac [`i`, `k`] >> simp[]) >>
  qexistsl_tac [`D`, `fr`] >> simp[]
QED

Theorem fmp_handoff_retpc_step_layout:
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' ==>
  !D p sm lo fl G tn i s t b' k r.
    fmp_handoff_frame_pre fr F D p sm lo fl G tn i s t /\
    lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
    i.inst_opcode = RETPC_PARAM /\ ~decode_stop G tn fr.hfr_fn s /\
    ~in_revert_forward fr.hfr_fn s /\
    step_inst k fr.hfr_source i s = r /\ terminates r ==>
    ?u n v. r = OK u /\ 1 <= n /\ n <= 2 /\
      (fmp_handoff_prefix fr b' t n v 0 /\
       (MAP (\i. i.inst_opcode) (TAKE n (DROP t.vs_inst_idx b'.bb_instructions)) = [RETPC_PARAM] \/
        MAP (\i. i.inst_opcode) (TAKE n (DROP t.vs_inst_idx b'.bb_instructions)) = [FMP_PARAM; RETPC_PARAM])) /\
      fmp_handoff_frame fr F D sm lo fl
        (step_prov fr.hfr_params G i u) (step_taint i s u tn)
        (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`fr` |-> `fr`] fmp_handoff_retpc_step_code) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `s`,
    `t`, `b'`, `k`, `r`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`u`, `n`, `v`] strip_assume_tac) >>
  qexistsl_tac [`u`, `n`, `v`] >> simp[mk_inst_def, set_param_index_def]
QED

Theorem fmp_handoff_retpc_step_proved:
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' ==>
  fmp_handoff_retpc_step fr
Proof
  strip_tac >> mp_tac fmp_handoff_retpc_step_layout >>
  simp[fmp_handoff_retpc_step_def] >> metis_tac[]
QED

val compare_ops = ``[LT; GT; EQ]``;
val shift_ops = ``[SHL; SHR; SAR]``;
val read_ops = ``[GAS; CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; CHAINID;
  COINBASE; TIMESTAMP; NUMBER; PREVRANDAO; GASLIMIT; BASEFEE; BLOBBASEFEE;
  CALLDATASIZE; CODESIZE; RETURNDATASIZE; SELFBALANCE; BLOCKHASH; BLOBHASH;
  BALANCE; EXTCODESIZE; EXTCODEHASH; CALLDATALOAD; DLOAD]``;
val copy_ops = ``[PARAM; ASSIGN; NOP; ASSERT; ASSERT_UNREACHABLE]``;
val mem_read_ops = ``[MLOAD; ILOAD; SHA3]``;
val mem_write_ops = ``[MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY;
  RETURNDATACOPY; DLOADBYTES; EXTCODECOPY]``;
val shared_ops = ``[CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
  SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG]``;

fun finish_kept_step th =
  mp_tac (Q.INST [`X` |-> `fr.hfr_source`, `X'` |-> `fr.hfr_target`,
    `vs'` |-> `fr.hfr_root`, `fmp` |-> `fr.hfr_raw_fmp`, `eom` |-> `fr.hfr_eom`,
    `ctx` |-> `fr.hfr_context`, `infos` |-> `fr.hfr_infos`, `runner` |-> `fr.hfr_runner`,
    `PG` |-> `fr.hfr_params`, `elo` |-> `fr.hfr_entry_lo`, `fn` |-> `fr.hfr_fn`,
    `fn'` |-> `fr.hfr_fn'`, `inst` |-> `i`, `s` |-> `a`,
    `gs` |-> `p ++ t.vs_gas_readings`, `r` |-> `OK u`, `k` |-> `0`] th) >>
  (impl_tac >- simp[Excl "MEM"]) >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  drule fmp_stack_gas_variant_base >> strip_tac >>
  qpat_assum `step_inst 0 fr.hfr_target i t = OK _`
    (exists_tac o rand o rhs o concl) >> gvs[];

Theorem fmp_handoff_kept_ordinary_sites:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  MEM i.inst_opcode (^compare_ops ++ ^shift_ops ++ ^read_ops ++ ^copy_ops ++
    ^mem_read_ops ++ ^mem_write_ops ++ ^shared_ops) /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  get_instruction b' t.vs_inst_idx = SOME i /\
  ?v j.
    fmp_handoff_prefix fr b' t 1 v (if i.inst_opcode = GAS then 1 else 0) /\
    fmp_handoff_point fr D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0)
                       t.vs_gas_readings)
      sm lo fl (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  strip_tac >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qpat_assum `fmp_handoff_frame_pre _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  qpat_assum `fmp_handoff_root fr D` (assume_tac o REWRITE_RULE [fmp_handoff_root_def]) >>
  qpat_assum `fmp_handoff_frame _ _ _ _ _ _ _ _ _ _`
    (qx_choose_then `seed` strip_assume_tac o SRULE [fmp_handoff_frame_def, LET_THM]) >>
  qpat_x_assum `?ss. stack_gas_variant _ ss /\ frame_reachable_while F _ _ _ ss _ _ _ _ _ _`
    (qx_choose_then `stk` strip_assume_tac) >>
  drule_all fmp_handoff_reach_stack >> strip_tac >>
  drule_all fmp_handoff_focus_stack >> strip_tac >>
  drule source_frame_sites_stack_gas >> strip_tac >>
  `source_frame_sites (w2n fr.hfr_raw_fmp) stk fr.hfr_params G fr.hfr_fn a` by metis_tac[] >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  `~decode_stop G tn fr.hfr_fn a /\ ~in_revert_forward fr.hfr_fn a /\
    a.vs_inst_idx = s.vs_inst_idx` by
    fs[Abbr `a`, fmp_handoff_align_def, decode_stop_gas_readings, in_revert_forward_def] >>
  `terminates (OK u) /\ ~MEM i.inst_opcode [INVOKE; DALLOCA; SETFMP]` by
    (fs[MEM, terminates_def] >> metis_tac[]) >>
  `fr.hfr_entry_lo < dimword (:256) /\
   (stk = [] ==> !z. fl = SOME z ==>
     z <= w2n fr.hfr_raw_fmp /\
     ?ending. FLOOKUP fr.hfr_fn.fn_bb_eom a.vs_current_bb = SOME ending /\ ending <= z) /\
   (stk <> [] ==> fmp_stretch_floor sm (w2n fr.hfr_raw_fmp) lo fr.hfr_eom stk a.vs_fmp fl)` by
    (drule_all fmp_stretch_running_floor >> simp[]) >>
  `stk = [] ==> !z. fl = SOME z ==>
    ?ending. FLOOKUP fr.hfr_fn.fn_bb_eom a.vs_current_bb = SOME ending /\ ending <= z` by
    metis_tac[] >>
  `?v. active_inst fr.hfr_fn' i t /\ step_inst 0 fr.hfr_target i t = OK v /\
    fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
      (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
      (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack)
      fr.hfr_entry_lo lo F fr.hfr_fn fr.hfr_fn' fr.hfr_params
      (step_prov fr.hfr_params G i u) (step_taint i a u tn)
      (u with vs_inst_idx := SUC s.vs_inst_idx) (v with vs_inst_idx := SUC t.vs_inst_idx) fl /\
    source_frame_sites (w2n fr.hfr_raw_fmp) fr.hfr_stack fr.hfr_params
      (step_prov fr.hfr_params G i u) fr.hfr_fn (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (qpat_x_assum `MEM _ (_ ++ _)` (strip_assume_tac o REWRITE_RULE [MEM_APPEND]) >>
     ALL_TAC
     >- finish_kept_step fmp_stretch_compare_step
     >- finish_kept_step fmp_stretch_shift_step
     >- finish_kept_step fmp_stretch_read_step
     >- finish_kept_step fmp_stretch_copy_step
     >- finish_kept_step fmp_stretch_memory_read_step
     >- finish_kept_step fmp_stretch_memory_step
     >> finish_kept_step fmp_stretch_shared_step) >>
  mp_tac fmp_handoff_kept_post_sites >> simp[] >>
  impl_tac >- (qexists_tac `seed` >> simp[]) >>
  simp[]
QED

Theorem fmp_handoff_kept_ordinary_layout:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  MEM i.inst_opcode (^compare_ops ++ ^shift_ops ++ ^read_ops ++ ^copy_ops ++
    ^mem_read_ops ++ ^mem_write_ops ++ ^shared_ops) /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  get_instruction b' t.vs_inst_idx = SOME i /\
  ?v sm1 lo1 j.
    fmp_handoff_prefix fr b' t 1 v (if i.inst_opcode = GAS then 1 else 0) /\
    fmp_handoff_point fr D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0)
                       t.vs_gas_readings)
      sm1 lo1 fl (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  strip_tac >> mp_tac fmp_handoff_kept_ordinary_sites >> simp[] >> metis_tac[]
QED

Theorem fmp_handoff_kept_ordinary:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  MEM i.inst_opcode (^compare_ops ++ ^shift_ops ++ ^read_ops ++ ^copy_ops ++
    ^mem_read_ops ++ ^mem_write_ops ++ ^shared_ops) /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  ?n v sm1 lo1 j.
    fmp_handoff_prefix fr b' t n v (if i.inst_opcode = GAS then 1 else 0) /\
    fmp_handoff_point fr D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0)
                       t.vs_gas_readings)
      sm1 lo1 fl (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  strip_tac >> drule_all fmp_handoff_kept_ordinary_layout >> metis_tac[]
QED

Theorem fmp_handoff_pre_reachable:
  fmp_handoff_frame_pre fr restored D p sm lo fl G tn i s t ==>
  fmp_stretch_root D fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom /\
  MEM fr.hfr_fn fr.hfr_source.ctx_functions /\
  active_inst fr.hfr_fn i s /\ ~s.vs_halted /\ s.vs_gas_readings = t.vs_gas_readings /\
  ?seed stk.
    stack_gas_variant fr.hfr_stack stk /\
    frame_reachable F (fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ t.vs_gas_readings))
      fr.hfr_source stk fr.hfr_params G tn fr.hfr_fn i s /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      (fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ t.vs_gas_readings))
      fr.hfr_source stk fr.hfr_params G tn fr.hfr_fn i s /\
    (!zs. ?ss. stack_gas_variant stk ss /\
      frame_reachable F (fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ zs))
        fr.hfr_source ss fr.hfr_params G tn fr.hfr_fn i (s with vs_gas_readings := zs)) /\
    (fn_is_context_entry fr.hfr_source fr.hfr_fn ==> fl = NONE \/ fl = SOME seed) /\
    fmp_stretch_frame_inv fr.hfr_infos fr.hfr_context fr.hfr_runner seed fr.hfr_source
      fr.hfr_fn fr.hfr_fn' (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
      sm fr.hfr_stack fl fr.hfr_entry_lo lo s /\
    fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
      (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
      (fmp_frame_base (w2n fr.hfr_raw_fmp) stk) fr.hfr_entry_lo lo restored fr.hfr_fn
      fr.hfr_fn' fr.hfr_params G tn s t fl /\
    source_frame_sites (w2n fr.hfr_raw_fmp) stk fr.hfr_params G fr.hfr_fn s
Proof
  rw[fmp_handoff_frame_pre_def, fmp_handoff_root_def] >>
  qpat_x_assum `fmp_handoff_frame _ _ _ _ _ _ _ _ _ _`
    (qx_choose_then `seed` strip_assume_tac o SRULE [fmp_handoff_frame_def, LET_THM]) >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  drule_all fmp_handoff_reach_stack >> strip_tac >>
  drule_all fmp_handoff_focus_stack >> strip_tac >>
  drule source_frame_sites_stack_gas >> strip_tac >>
  simp[] >> qexistsl_tac [`seed`, `ss`] >> simp[] >> metis_tac[]
QED

Theorem fmp_handoff_ret_step_proved:
  fmp_handoff_ret_step fr
Proof
  rw[fmp_handoff_ret_step_def] >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_stretch_ret >> strip_tac >>
  qexists_tac `i` >> simp[]
QED

Theorem fmp_handoff_restore_prefix_sites:
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  fmp_handoff_frame_pre fr F D p sm lo fl G tn i s t ==>
  ?n t1 sm1 cut.
    fmp_handoff_prefix fr b' t n t1 0 /\ n <= 1 /\ sm1 SUBMAP sm /\
    t1.vs_gas_readings = t.vs_gas_readings /\ t1.vs_current_bb = t.vs_current_bb /\
    t1.vs_requests = t.vs_requests /\
    DRESTRICT sm1 {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
    DRESTRICT sm {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} /\
    fmp_handoff_frame_pre fr T D p sm1 cut fl G tn i s t1 /\
    ((n = 0 /\ t1 = t) \/
     (n = 1 /\ ?id v. TAKE 1 (DROP t.vs_inst_idx b'.bb_instructions) =
        [mk_inst id ASSIGN [Var v] [fr.hfr_runner]]))
Proof
  strip_tac >>
  drule fmp_handoff_pre_reachable >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?seed stk. _` (qx_choosel_then [`seed`, `stk`] strip_assume_tac) >>
  `fr.hfr_fn.fn_name = fr.hfr_fn'.fn_name` by metis_tac[lookup_function_selected_name] >>
  `fn_is_context_entry fr.hfr_context fr.hfr_fn = fn_is_context_entry fr.hfr_source fr.hfr_fn` by
    simp[fn_is_context_entry_def] >>
  drule fmp_stack_gas_variant_base >> strip_tac >>
  drule source_frame_sites_stack_gas >> strip_tac >>
  `source_frame_sites (w2n fr.hfr_raw_fmp) fr.hfr_stack fr.hfr_params G fr.hfr_fn s` by
    metis_tac[] >>
  `(~fn_is_context_entry fr.hfr_context fr.hfr_fn ==>
      fmp_frontier_rel (case fl of NONE => w2n fr.hfr_root.vs_initial_fmp | SOME n => n)
        (w2n fr.hfr_raw_fmp) fr.hfr_entry_lo
        (case fr.hfr_stack of [] => fr.hfr_raw_fmp | h::_ => h.cf_state.vs_fmp) /\
      fmp_stretch_floor sm (w2n fr.hfr_raw_fmp) lo fr.hfr_eom fr.hfr_stack s.vs_fmp fl) /\
    (fn_is_context_entry fr.hfr_context fr.hfr_fn ==> fl = NONE \/ fl = SOME seed) /\
    (!n. fl = SOME n ==> n <= lo)` by
    (Cases_on `fr.hfr_stack` >> Cases_on `fl` >>
     gvs[fmp_stretch_frame_inv_def, fmp_stretch_floor_def, fmp_frame_base_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`X` |-> `fr.hfr_source`, `X'` |-> `fr.hfr_target`,
    `vs'` |-> `fr.hfr_root`, `fmp` |-> `fr.hfr_raw_fmp`, `ctx` |-> `fr.hfr_context`,
    `infos` |-> `fr.hfr_infos`, `runner` |-> `fr.hfr_runner`, `eom` |-> `fr.hfr_eom`,
    `elo` |-> `fr.hfr_entry_lo`, `PG` |-> `fr.hfr_params`, `stk` |-> `fr.hfr_stack`,
    `fn` |-> `fr.hfr_fn`, `fn'` |-> `fr.hfr_fn'`, `inst` |-> `i`] fmp_stretch_target_restore) >>
  impl_tac >- fs[] >>
  disch_then (qx_choosel_then [`n`, `t1`, `cut`, `sm1`]
    (map_every assume_tac o CONJUNCTS)) >>
  `t1.vs_current_bb = t.vs_current_bb` by
    fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
  `!k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name t n t1` by metis_tac[] >>
  `fmp_handoff_prefix fr b' t n t1 0 /\ n <= 1` by
    (qpat_x_assum `(n = 0 /\ _) \/ (n = 1 /\ _)` strip_assume_tac >>
     gvs[fmp_handoff_prefix_def, TAKE1_DROP, is_terminator_def, mk_inst_def]) >>
  `t1.vs_requests = t.vs_requests` by
    (qpat_x_assum `(n = 0 /\ _) \/ (n = 1 /\ _)` strip_assume_tac >>
     gvs[update_var_def]) >>
  `fmp_handoff_frame fr T D sm1 cut fl G tn s t1` by
    (simp[fmp_handoff_frame_def, LET_THM] >>
     qexists_tac `seed` >> fs[] >>
     Cases_on `fl` >> gvs[fmp_stretch_frame_inv_def, fmp_focus_rel_at_def] >>
     metis_tac[]) >>
  `n = 0 /\ t1 = t \/
     (n = 1 /\ ?id v. TAKE 1 (DROP t.vs_inst_idx b'.bb_instructions) =
        [mk_inst id ASSIGN [Var v] [fr.hfr_runner]])` by
    (qpat_x_assum `(n = 0 /\ _) \/ (n = 1 /\ _)` strip_assume_tac >> gvs[TAKE1_DROP] >>
     qexistsl_tac [`id`, `target`] >> simp[]) >>
  `sm1 SUBMAP sm` by
    (qpat_assum `(n = 0 /\ _) \/ (n = 1 /\ _)` strip_assume_tac >>
     gvs[DRESTRICT_SUBMAP]) >>
  qexistsl_tac [`n`, `t1`, `sm1`, `cut`] >> fs[] >>
  qpat_assum `fmp_handoff_frame_pre _ F _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
  gvs[fmp_handoff_frame_pre_def, DRESTRICT_SUBMAP] >> metis_tac[]
QED

Theorem fmp_handoff_restore_prefix_layout:
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  fmp_handoff_frame_pre fr F D p sm lo fl G tn i s t ==>
  ?n t1 sm1 cut.
    fmp_handoff_prefix fr b' t n t1 0 /\ n <= 1 /\
    t1.vs_gas_readings = t.vs_gas_readings /\ t1.vs_current_bb = t.vs_current_bb /\
    t1.vs_requests = t.vs_requests /\
    DRESTRICT sm1 {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
    DRESTRICT sm {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} /\
    fmp_handoff_frame_pre fr T D p sm1 cut fl G tn i s t1 /\
    ((n = 0 /\ t1 = t) \/
     (n = 1 /\ ?id v. TAKE 1 (DROP t.vs_inst_idx b'.bb_instructions) =
        [mk_inst id ASSIGN [Var v] [fr.hfr_runner]]))
Proof
  strip_tac >> drule_all fmp_handoff_restore_prefix_sites >> metis_tac[]
QED

Theorem fmp_handoff_restore_prefix_requests:
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  fmp_handoff_frame_pre fr F D p sm lo fl G tn i s t ==>
  ?n t1 sm1 cut.
    fmp_handoff_prefix fr b' t n t1 0 /\ n <= 1 /\
    t1.vs_gas_readings = t.vs_gas_readings /\ t1.vs_current_bb = t.vs_current_bb /\
    t1.vs_requests = t.vs_requests /\
    DRESTRICT sm1 {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
    DRESTRICT sm {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} /\
    fmp_handoff_frame_pre fr T D p sm1 cut fl G tn i s t1
Proof
  strip_tac >> drule_all fmp_handoff_restore_prefix_layout >> metis_tac[]
QED

Theorem fmp_handoff_restore_prefix:
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  fmp_handoff_frame_pre fr F D p sm lo fl G tn i s t ==>
  ?n t1 sm1 cut.
    fmp_handoff_prefix fr b' t n t1 0 /\ n <= 1 /\
    t1.vs_gas_readings = t.vs_gas_readings /\ t1.vs_current_bb = t.vs_current_bb /\
    DRESTRICT sm1 {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
    DRESTRICT sm {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} /\
    fmp_handoff_frame_pre fr T D p sm1 cut fl G tn i s t1
Proof
  strip_tac >> drule_all fmp_handoff_restore_prefix_requests >> metis_tac[]
QED

Theorem fmp_handoff_dalloca_site_transfer:
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode = DALLOCA /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  ?n t1 sm0 cut v sm1 lo1 j xs z.
    fmp_handoff_prefix fr b' t (n + 4) v 0 /\
    fmp_handoff_point fr D p sm1 lo1 fl (step_prov fr.hfr_params G i u)
      (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v /\
    fmp_handoff_prefix fr b' t n t1 0 /\ sm0 SUBMAP sm /\
    ((n = 0 /\ t1 = t) \/
     (n = 1 /\ ?id v. TAKE 1 (DROP t.vs_inst_idx b'.bb_instructions) =
        [mk_inst id ASSIGN [Var v] [fr.hfr_runner]])) /\
    t1.vs_current_bb = t.vs_current_bb /\ t1.vs_gas_readings = t.vs_gas_readings /\
    fmp_handoff_frame_pre fr T D p sm0 cut fl G tn i (fmp_handoff_align s t) t1 /\
    fmp_handoff_prefix fr b' t1 4 v 0 /\
    w2n u.vs_fmp = w2n s.vs_fmp + z /\
    cut + z < dimword (:256) /\
    lookup_var fr.hfr_runner t1 = SOME (n2w cut) /\
    xs = TAKE 4 (DROP t1.vs_inst_idx b'.bb_instructions) /\
    sm1 = (if z = 0 then sm0 else sm0 |+ ((w2n s.vs_fmp,z),(cut,i.inst_id))) /\
    (?ai ni mi bi size_op sz plus31 mask aligned out.
      i.inst_operands = [size_op] /\ i.inst_outputs = [out] /\
      eval_operand size_op t1 = SOME sz /\ z = venomLayout$ceil32 (w2n sz) /\
      ALL_DISTINCT [plus31;mask;aligned;fr.hfr_runner;out] /\
      EVERY (\v. ~MEM v (fn_ir_vars fr.hfr_fn)) [plus31;mask;aligned;fr.hfr_runner] /\
      xs = [mk_inst ai ADD [size_op; Lit 31w] [plus31];
            mk_inst ni NOT [Lit 31w] [mask];
            mk_inst mi AND [Var plus31; Var mask] [aligned];
            mk_inst bi BUMP [Var fr.hfr_runner; Var aligned] [out; fr.hfr_runner]])
Proof
  strip_tac >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  drule_all fmp_handoff_restore_prefix_sites >>
  disch_then (qx_choosel_then [`n`, `t1`, `sm0`, `cut`]
    (map_every assume_tac o CONJUNCTS)) >>
  drule fmp_handoff_pre_reachable >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?seed stk. _` (qx_choosel_then [`seed`, `stk`] strip_assume_tac) >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `fmp_stage_lowered fr.hfr_infos fr.hfr_context fr.hfr_runner fr.hfr_fn fr.hfr_fn'` by
    fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
  `lookup_var fr.hfr_runner t1 = SOME (n2w cut)` by
    (qpat_assum `fmp_focus_rel_at _ _ _ _ _ sm0 _ _ _ _ _ cut T _ _ _ _ _ _ t1 fl`
        (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
     `MEM i (fn_insts fr.hfr_fn)` by metis_tac[active_inst_mem_fn_insts] >>
     drule_all fmp_dalloca_lowered_needs >> strip_tac >>
     drule_all fmp_stage_root_exists >> strip_tac >>
     rename1 `fmp_stage_root fr.hfr_infos fr.hfr_context fr.hfr_fn = SOME (rl,rp)` >>
     `b.bb_label = s.vs_current_bb /\ MEM b fr.hfr_fn.fn_blocks` by
       metis_tac[lookup_block_label, lookup_block_MEM] >>
     `s.vs_inst_idx < LENGTH b.bb_instructions /\ EL s.vs_inst_idx b.bb_instructions = i` by
       fs[get_instruction_def, AllCaseEqs()] >>
     `(EL s.vs_inst_idx b.bb_instructions).inst_opcode = DALLOCA` by simp[] >>
     `~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp)` by
       metis_tac[fmp_dalloca_not_before_root] >>
     `fmp_stage_roots fr.hfr_infos fr.hfr_context fr.hfr_fn <> [] /\
      ~fmp_stage_before_root fr.hfr_infos fr.hfr_context fr.hfr_fn s.vs_current_bb s.vs_inst_idx` by
       (Cases_on `fn_is_context_entry fr.hfr_context fr.hfr_fn`
        >- (`MEM s.vs_current_bb (cfg_analyze fr.hfr_fn).cfg_dfs_pre` by
             (irule current_all_labels_dfs_pre >>
              simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
            `MEM b (fmp_entry_touch_blocks fr.hfr_infos fr.hfr_fn)` by
             (simp[fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
              qexists_tac `i` >> simp[fmp_opcode_needs_fmp_def] >> metis_tac[EL_MEM]) >>
            `~MEM (EL s.vs_inst_idx b.bb_instructions).inst_opcode
              [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
            drule_all fmp_stage_entry_touch_locked >> simp[fmp_stage_before_root_def]) >>
        fs[fmp_stage_before_root_def, fmp_stage_root_at_def, fmp_stage_roots_def] >>
        Cases_on `s.vs_current_bb = rl` >> gvs[]) >>
     qpat_assum `fmp_frame_rel_at _ _ _ _ sm0 _ _ _ _ cut T _ _ _ _ _ a t1`
       (mp_tac o PURE_REWRITE_RULE [fmp_frame_rel_at_def, LET_THM]) >>
     Cases_on `fmp_stage_roots fr.hfr_infos fr.hfr_context fr.hfr_fn` >>
     gvs[Abbr `a`, fmp_handoff_align_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  drule_all fmp_handoff_dalloca_floor >>
  disch_then (qx_choose_then `floor` strip_assume_tac) >>
  `terminates (OK u)` by simp[terminates_def] >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by simp[is_terminator_def] >>
  `a.vs_inst_idx = s.vs_inst_idx` by simp[Abbr `a`, fmp_handoff_align_def] >>
  `fr.hfr_fn.fn_name = fr.hfr_fn'.fn_name` by metis_tac[lookup_function_selected_name] >>
  mp_tac (Q.INST [`X` |-> `fr.hfr_source`, `X'` |-> `fr.hfr_target`,
    `vs'` |-> `fr.hfr_root`, `fmp` |-> `fr.hfr_raw_fmp`, `ctx` |-> `fr.hfr_context`,
    `infos` |-> `fr.hfr_infos`, `runner` |-> `fr.hfr_runner`, `eom` |-> `fr.hfr_eom`,
    `elo` |-> `fr.hfr_entry_lo`, `PG` |-> `fr.hfr_params`, `s` |-> `a`,
    `fn` |-> `fr.hfr_fn`, `fn'` |-> `fr.hfr_fn'`, `inst` |-> `i`, `lo` |-> `cut`,
    `sm` |-> `sm0`, `t` |-> `t1`, `floor_seed` |-> `floor`,
    `k` |-> `0`, `r` |-> `OK u`] fmp_stretch_dalloca_step) >>
  impl_tac >- fs[] >>
  disch_then (qx_choosel_then [`u1`, `v`, `sm1`, `z`, `out`, `size_op`, `sz`,
    `plus31`, `mask`, `aligned`, `dst`, `ai`, `ni`, `mi`, `bi`, `tail`] strip_assume_tac) >>
  `!k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name t1 4 v` by metis_tac[] >>
  `fmp_handoff_prefix fr b' t1 4 v 0` by
    gvs[fmp_handoff_prefix_def, TAKE_APPEND, mk_inst_def, is_terminator_def] >>
  `fmp_handoff_prefix fr b' t (n + 4) v 0` by
    (mp_tac (Q.INST [`u` |-> `t1`, `c` |-> `0`, `d` |-> `0`,
      `m` |-> `4`, `b` |-> `b'`] fmp_handoff_prefix_append) >> gvs[]) >>
  drule fmp_stack_gas_variant_base >> strip_tac >>
  drule source_frame_sites_stack_gas >> strip_tac >>
  `DRESTRICT sm1 {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
    DRESTRICT sm0 {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack}` by fs[] >>
  `fmp_stretch_frame_inv fr.hfr_infos fr.hfr_context fr.hfr_runner seed fr.hfr_source
    fr.hfr_fn fr.hfr_fn' (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
    sm1 fr.hfr_stack fl fr.hfr_entry_lo (cut + z) (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (`DRESTRICT sm0 {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
       fr.hfr_entry_sites` by fs[] >>
     mp_tac (Q.INST [`X` |-> `fr.hfr_source`, `X'` |-> `fr.hfr_target`,
       `vs'` |-> `fr.hfr_root`, `fmp` |-> `fr.hfr_raw_fmp`, `ctx` |-> `fr.hfr_context`,
       `infos` |-> `fr.hfr_infos`, `runner` |-> `fr.hfr_runner`, `eom` |-> `fr.hfr_eom`,
       `elo` |-> `fr.hfr_entry_lo`, `PG` |-> `fr.hfr_params`, `s` |-> `a`,
       `fmp0` |-> `w2n fr.hfr_root.vs_initial_fmp`, `raw0` |-> `w2n fr.hfr_raw_fmp`,
       `g` |-> `fr.hfr_fn`, `g'` |-> `fr.hfr_fn'`, `i` |-> `i`, `lo` |-> `cut`,
       `sm` |-> `sm0`, `t1` |-> `v`, `floor_seed` |-> `floor`,
       `k` |-> `0`, `stk` |-> `fr.hfr_stack`, `sm_entry` |-> `fr.hfr_entry_sites`]
       fmp_stretch_frame_inv_dalloca) >> gvs[]) >>
  `fmp_handoff_frame fr F D sm1 (cut + z) fl (step_prov fr.hfr_params G i u)
    (step_taint i a u tn) (u with vs_inst_idx := SUC s.vs_inst_idx) v` by
    (simp[fmp_handoff_frame_def, LET_THM] >> qexists_tac `seed` >> fs[] >> metis_tac[]) >>
  `?j. fmp_handoff_point fr D p sm1 (cut + z) fl (step_prov fr.hfr_params G i u)
        (step_taint i a u tn) j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v` by
    (mp_tac (Q.INST [`n` |-> `n + 4`, `lo1` |-> `cut + z`] fmp_handoff_ordinary_post) >>
     gvs[Abbr `a`, gas_prefix_def]) >>
  `TAKE 4 (DROP t1.vs_inst_idx b'.bb_instructions) =
    [mk_inst ai ADD [size_op; Lit 31w] [plus31];
     mk_inst ni NOT [Lit 31w] [mask];
     mk_inst mi AND [Var plus31; Var mask] [aligned];
     mk_inst bi BUMP [Var fr.hfr_runner; Var aligned] [out; fr.hfr_runner]]` by
    (`dst = b'` by metis_tac[SOME_11] >>
     qpat_x_assum `dst = b'` SUBST_ALL_TAC >>
     qpat_x_assum `DROP t1.vs_inst_idx b'.bb_instructions = _` SUBST1_TAC >>
     simp[TAKE_APPEND]) >>
  `a.vs_fmp = s.vs_fmp` by simp[Abbr `a`, fmp_handoff_align_def] >>
  qexistsl_tac [`n`, `t1`, `sm0`, `cut`, `v`, `sm1`, `cut + z`, `j`,
    `TAKE 4 (DROP t1.vs_inst_idx b'.bb_instructions)`, `z`] >>
  unabbrev_all_tac >> simp[] >>
  conj_tac >- (fs[fmp_handoff_align_def] >> decide_tac) >>
  qexistsl_tac [`ai`, `ni`, `mi`, `bi`, `plus31`, `mask`, `aligned`] >>
  fs[]
QED

Theorem fmp_handoff_dalloca_site_layout:
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode = DALLOCA /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  ?n t1 sm0 cut v sm1 lo1 j xs z.
    fmp_handoff_prefix fr b' t (n + 4) v 0 /\
    fmp_handoff_point fr D p sm1 lo1 fl (step_prov fr.hfr_params G i u)
      (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v /\
    fmp_handoff_prefix fr b' t n t1 0 /\
    ((n = 0 /\ t1 = t) \/
     (n = 1 /\ ?id v. TAKE 1 (DROP t.vs_inst_idx b'.bb_instructions) =
        [mk_inst id ASSIGN [Var v] [fr.hfr_runner]])) /\
    t1.vs_current_bb = t.vs_current_bb /\ t1.vs_gas_readings = t.vs_gas_readings /\
    fmp_handoff_frame_pre fr T D p sm0 cut fl G tn i (fmp_handoff_align s t) t1 /\
    fmp_handoff_prefix fr b' t1 4 v 0 /\
    w2n u.vs_fmp = w2n s.vs_fmp + z /\
    cut + z < dimword (:256) /\
    lookup_var fr.hfr_runner t1 = SOME (n2w cut) /\
    xs = TAKE 4 (DROP t1.vs_inst_idx b'.bb_instructions) /\
    sm1 = (if z = 0 then sm0 else sm0 |+ ((w2n s.vs_fmp,z),(cut,i.inst_id))) /\
    (?ai ni mi bi size_op sz plus31 mask aligned out.
      i.inst_operands = [size_op] /\ i.inst_outputs = [out] /\
      eval_operand size_op t1 = SOME sz /\ z = venomLayout$ceil32 (w2n sz) /\
      ALL_DISTINCT [plus31;mask;aligned;fr.hfr_runner;out] /\
      EVERY (\v. ~MEM v (fn_ir_vars fr.hfr_fn)) [plus31;mask;aligned;fr.hfr_runner] /\
      xs = [mk_inst ai ADD [size_op; Lit 31w] [plus31];
            mk_inst ni NOT [Lit 31w] [mask];
            mk_inst mi AND [Var plus31; Var mask] [aligned];
            mk_inst bi BUMP [Var fr.hfr_runner; Var aligned] [out; fr.hfr_runner]])
Proof
  strip_tac >> drule_all fmp_handoff_dalloca_site_transfer >>
  disch_then (qx_choosel_then [`n`, `t1`, `sm0`, `cut`, `v`, `sm1`, `lo1`, `j`, `xs`, `z`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`n`, `t1`, `sm0`, `cut`, `v`, `sm1`, `lo1`, `j`, `xs`, `z`] >> simp[]
QED

Theorem fmp_handoff_dalloca_layout:
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode = DALLOCA /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  ?n t1 sm0 cut v sm1 lo1 j xs z.
    fmp_handoff_prefix fr b' t (n + 4) v 0 /\
    fmp_handoff_point fr D p sm1 lo1 fl (step_prov fr.hfr_params G i u)
      (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v /\
    fmp_handoff_prefix fr b' t n t1 0 /\
    ((n = 0 /\ t1 = t) \/
     (n = 1 /\ ?id v. TAKE 1 (DROP t.vs_inst_idx b'.bb_instructions) =
        [mk_inst id ASSIGN [Var v] [fr.hfr_runner]])) /\
    t1.vs_current_bb = t.vs_current_bb /\ t1.vs_gas_readings = t.vs_gas_readings /\
    fmp_handoff_frame_pre fr T D p sm0 cut fl G tn i (fmp_handoff_align s t) t1 /\
    fmp_handoff_prefix fr b' t1 4 v 0 /\
    xs = TAKE 4 (DROP t1.vs_inst_idx b'.bb_instructions) /\
    sm1 = (if z = 0 then sm0 else sm0 |+ ((w2n s.vs_fmp,z),(cut,i.inst_id))) /\
    (?ai ni mi bi size_op sz plus31 mask aligned out.
      i.inst_operands = [size_op] /\ i.inst_outputs = [out] /\
      eval_operand size_op t1 = SOME sz /\ z = venomLayout$ceil32 (w2n sz) /\
      xs = [mk_inst ai ADD [size_op; Lit 31w] [plus31];
            mk_inst ni NOT [Lit 31w] [mask];
            mk_inst mi AND [Var plus31; Var mask] [aligned];
            mk_inst bi BUMP [Var fr.hfr_runner; Var aligned] [out; fr.hfr_runner]])
Proof
  strip_tac >> drule_all fmp_handoff_dalloca_site_layout >>
  disch_then (qx_choosel_then [`n`, `t1`, `sm0`, `cut`, `v`, `sm1`, `lo1`, `j`, `xs`, `z`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`n`, `t1`, `sm0`, `cut`, `v`, `sm1`, `lo1`, `j`, `xs`, `z`] >>
  simp[] >> metis_tac[]
QED

Theorem fmp_handoff_dalloca_ordinary:
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode = DALLOCA /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  ?n v sm1 lo1 j.
    fmp_handoff_prefix fr b' t n v 0 /\
    fmp_handoff_point fr D p sm1 lo1 fl (step_prov fr.hfr_params G i u)
      (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  strip_tac >> drule_all fmp_handoff_dalloca_layout >>
  disch_then (qx_choosel_then [`n`, `t1`, `sm0`, `cut`, `v`, `sm1`, `lo1`, `j`, `xs`, `z`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`n + 4`, `v`, `sm1`, `lo1`, `j`] >> simp[]
QED

Theorem fmp_handoff_source_restore_ordinary_sites:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode = SETFMP /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  ?sm1 j. sm1 SUBMAP sm /\ i.inst_outputs = [] /\
    u.vs_current_bb = s.vs_current_bb /\ fmp_handoff_prefix fr b' t 0 t 0 /\
    fmp_handoff_point fr D p sm1 lo fl (step_prov fr.hfr_params G i u)
      (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) t
Proof
  strip_tac >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `a.vs_inst_idx = s.vs_inst_idx /\ a.vs_current_bb = s.vs_current_bb` by
    simp[Abbr `a`, fmp_handoff_align_def] >>
  `i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode` by simp[is_terminator_def] >>
  drule_all fmp_stretch_source_restore_sites >> strip_tac >>
  `fmp_frame_base (w2n fr.hfr_raw_fmp) stk =
    fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack` by metis_tac[fmp_stack_gas_variant_base] >>
  drule source_frame_sites_stack_gas >> strip_tac >>
  `fmp_stage_lowered fr.hfr_infos fr.hfr_context fr.hfr_runner fr.hfr_fn fr.hfr_fn' /\
    a.vs_current_bb = t.vs_current_bb /\
    t.vs_inst_idx =
      fmp_stage_tidx (fmp_stage_plan fr.hfr_infos fr.hfr_context fr.hfr_fn)
        (fmp_stage_root_at fr.hfr_infos fr.hfr_context fr.hfr_fn a.vs_current_bb)
        a.vs_current_bb b.bb_instructions a.vs_inst_idx` by
    (qpat_assum `fmp_focus_rel_at _ _ _ _ _ sm _ _ _ _ _ _ F _ _ _ _ _ a t fl` mp_tac >>
     gvs[fmp_focus_rel_at_def, fmp_frame_rel_at_def, LET_THM]) >>
  `lookup_block a.vs_current_bb fr.hfr_fn.fn_blocks = SOME b /\
    a.vs_inst_idx < LENGTH b.bb_instructions` by fs[get_instruction_def] >>
  `t.vs_inst_idx <= LENGTH b'.bb_instructions` by
    (mp_tac (Q.INST [`idx` |-> `a.vs_inst_idx`, `lbl` |-> `a.vs_current_bb`,
      `fn` |-> `fr.hfr_fn`, `fn'` |-> `fr.hfr_fn'`, `bb` |-> `b`,
      `infos` |-> `fr.hfr_infos`, `ctx` |-> `fr.hfr_context`, `runner` |-> `fr.hfr_runner`]
      fmp_restore_idle_bound) >>
     gvs[]) >>
  `fmp_handoff_prefix fr b' t 0 t 0` by
    (simp[fmp_handoff_prefix_def] >>
     irule fmp_restore_target_run_zero >> qexistsl_tac [`b'`, `fr.hfr_fn'`] >> simp[]) >>
  `(!n. fmp_sites_ok sm n (w2n fr.hfr_raw_fmp) lo a.vs_fmp ==>
      fmp_sites_ok sm1 n (w2n fr.hfr_raw_fmp) lo u.vs_fmp) /\
    (sm = FEMPTY ==> sm1 = FEMPTY)` by
    (simp[] >> metis_tac[fmp_source_restore_cut_sites]) >>
  `fmp_handoff_frame fr F D sm1 lo fl (step_prov fr.hfr_params G i u)
    (step_taint i a u tn) (u with vs_inst_idx := SUC s.vs_inst_idx) t` by
    (simp[fmp_handoff_frame_def, LET_THM] >> qexists_tac `seed` >> fs[] >>
     `fmp_stretch_frame_inv fr.hfr_infos fr.hfr_context fr.hfr_runner seed fr.hfr_source
       fr.hfr_fn fr.hfr_fn' (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
       sm1 fr.hfr_stack fl fr.hfr_entry_lo lo (u with vs_inst_idx := SUC a.vs_inst_idx)` by
       (drule_all fmp_stretch_frame_inv_source_restore_cut >> simp[]) >>
     metis_tac[]) >>
  `sm1 SUBMAP sm` by simp[DRESTRICT_SUBMAP] >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  qexists_tac `sm1` >> simp[] >>
  mp_tac (Q.INST [`n` |-> `0`, `v` |-> `t`, `lo1` |-> `lo`]
    fmp_handoff_ordinary_post) >>
  fs[Abbr `a`, gas_prefix_def]
QED

Theorem fmp_handoff_source_restore_ordinary:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode = SETFMP /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  ?sm1 j. fmp_handoff_prefix fr b' t 0 t 0 /\
    fmp_handoff_point fr D p sm1 lo fl (step_prov fr.hfr_params G i u)
      (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) t
Proof
  strip_tac >> drule_all fmp_handoff_source_restore_ordinary_sites >> metis_tac[]
QED

val scalar_ops = ``[ADD; SUB; MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD;
  SLT; SGT; ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET]``;
val kept_ops = ``^compare_ops ++ ^shift_ops ++ ^read_ops ++ ^copy_ops ++
  ^mem_read_ops ++ ^mem_write_ops ++ ^shared_ops``;

Triviality fmp_handoff_ordinary_opcode:
  (pre_fmp_opcode opc \/ opc = SETFMP) /\ ~is_terminator opc /\
  ~MEM opc [INVOKE; ALLOCA; MEMTOP; PHI] ==>
  opc = DALLOCA \/ opc = SETFMP \/ opc = RETPC_PARAM \/
  MEM opc ^scalar_ops \/ MEM opc ^kept_ops
Proof
  Cases_on `opc` >> EVAL_TAC
QED

Theorem fmp_handoff_source_ordinary_opcode:
  MEM i (fn_insts g) /\ pre_fmp_syntax_ok g /\ fn_static_ptr_ok P g /\
  EVERY (\j. j.inst_opcode <> ALLOCA) (fn_insts g) /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode ==>
  i.inst_opcode = DALLOCA \/ i.inst_opcode = SETFMP \/ i.inst_opcode = RETPC_PARAM \/
  MEM i.inst_opcode ^scalar_ops \/ MEM i.inst_opcode ^kept_ops
Proof
  strip_tac >>
  irule fmp_handoff_ordinary_opcode >> simp[MEM] >>
  qpat_assum `pre_fmp_syntax_ok g`
    (mp_tac o Q.SPEC `i` o SRULE [pre_fmp_syntax_ok_def, LET_THM, EVERY_MEM]) >>
  qpat_assum `fn_static_ptr_ok P g`
    (mp_tac o Q.SPEC `i` o CONJUNCT1 o REWRITE_RULE [fn_static_ptr_ok_def]) >>
  qpat_assum `EVERY _ (fn_insts g)` (mp_tac o Q.SPEC `i` o SRULE [EVERY_MEM]) >>
  simp[] >> strip_tac >> strip_tac >> gvs[]
QED

Theorem fmp_handoff_ordinary_proved:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) ==>
  fmp_handoff_ordinary fr
Proof
  strip_tac >> rw[fmp_handoff_ordinary_def] >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `fr.hfr_fn.fn_name = fr.hfr_fn'.fn_name` by metis_tac[lookup_function_selected_name] >>
  `MEM i (fn_insts fr.hfr_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `i.inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
  `step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u` by simp[Abbr `a`] >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by metis_tac[] >>
  drule_all fmp_handoff_source_ordinary_opcode >>
  disch_then strip_assume_tac
  >- (drule_all fmp_handoff_dalloca_ordinary >> simp[Abbr `a`, gas_prefix_def])
  >- (drule_all fmp_handoff_source_restore_ordinary >> simp[Abbr `a`, gas_prefix_def] >> metis_tac[])
  >- (drule_all fmp_handoff_retpc_step_proved >>
      simp[fmp_handoff_retpc_step_def] >>
      disch_then (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`,
        `a`, `t`, `b'`, `0`] mp_tac) >>
      `~decode_stop G tn fr.hfr_fn a /\ ~in_revert_forward fr.hfr_fn a` by
        fs[Abbr `a`, fmp_handoff_align_def, decode_stop_gas_readings, in_revert_forward_def] >>
      simp[terminates_def] >>
      disch_then (qx_choosel_then [`n`, `v`] strip_assume_tac) >>
      qexistsl_tac [`n`, `v`, `sm`, `lo`] >>
      `a.vs_inst_idx = s.vs_inst_idx` by simp[Abbr `a`, fmp_handoff_align_def] >>
      mp_tac (Q.INST [`sm1` |-> `sm`, `lo1` |-> `lo`] fmp_handoff_ordinary_post) >>
      gvs[Abbr `a`, gas_prefix_def])
  >- (drule_all fmp_handoff_scalar_ordinary >> fs[Abbr `a`, MEM, gas_prefix_def] >> metis_tac[]) >>
  drule_all fmp_handoff_kept_ordinary >> simp[Abbr `a`]
QED
