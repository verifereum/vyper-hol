Theory fmpStageBlockSimEntryAssembly
Ancestors
  fmpSourceRestoreCertificate[qualified] fmpRestoreErase[qualified]
  fmpStageRel fmpStageRelWithMarks fmpStageBlockSimEntryPhis fmpStageBlockSimEntryLedger
  fmpStageBlockSimEntryShape words
  contextCodegenRel venomExecProofs fmpEntryRootPhase fmpStageFmpStepsLive
  fmpLowerSequenceExec fmpStepSupply
  fmpStageOpBase fmpStageControl fmpStepLayout
  fmpStageRunnerFacts lowerDloadPtrLiveFrames ctxLookupAgreeHelpers o1LowerDloadStackFunctions
  fmpStageReclaimSound fmpStageDallocaFrontier[qualified] fmpLowerDefs fmpLowerReclaimPlan
  o1FrameLockstep livenessProofs venomWfProps
  livenessDefs livenessTransferProofs o1PassContract unitShapeDefs
  venomWf venomInst venomExecSemantics venomState
  fmpStageFmpStepsCallMatch fmpStageFmpStepsCallAbi fmpStagePointRanges o1ComposeSupport
  venomPassDispatcher venomPassSchedule o1LowerDloadRelocationKernel
  ptrDiscipline o1LowerDloadShared venomLayout venomInstProps
  cfgDefs cfgHelpers frameCfgBoundary fmpStageFmpStepsEntryState relation analysisSimDefs rich_list finite_map list option arithmetic

Theorem fmp_entry_lowered_analysis[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE ==>
  ?states. fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states
Proof
  simp[fmp_stage_lowered_def] >> strip_tac >>
  `(strip_dalloca_restores fn).fn_fmp_signature = NONE` by
    simp[fmpRestoreEraseTheory.strip_dalloca_restores_def] >>
  drule_all fmpSourceRestoreCertificateTheory.unsealed_fmp_lowering_reclaim_analysis >>
  simp[] >> metis_tac[]
QED

Theorem fmp_entry_live_changed[local]:
  liveness_changed bbs l st u <=>
    let n = LENGTH (liveness_instrs bbs l) in
    set (df_at [] u l n) <> set (df_at [] st l n) \/
    set (df_at [] u l 0) <> set (df_at [] st l 0)
Proof
  Cases_on `lookup_block l bbs` >>
  simp[liveness_changed_def, livenessBlockProofsTheory.liveness_instrs_def, same_vars_set]
QED

(* A predecessor of a block with nonempty endpoints has either been
   processed or is still queued: the first change from empty enqueues it. *)
Theorem fmp_entry_live_queue_preds[local]:
  (!l s. ~MEM l (h::t) /\ MEM l (cfg_preds_of cfg s) /\
    (df_at [] st s 0 <> [] \/
     df_at [] st s (LENGTH (liveness_instrs bbs s)) <> []) ==>
    lv_processed st l) ==>
  let p = wl_step (liveness_changed bbs) (liveness_block bbs cfg)
                  (cfg_preds_of cfg) (h::t,st) in
  !l s. ~MEM l (FST p) /\ MEM l (cfg_preds_of cfg s) /\
    (df_at [] (SND p) s 0 <> [] \/
     df_at [] (SND p) s (LENGTH (liveness_instrs bbs s)) <> []) ==>
    lv_processed (SND p) l
Proof
  strip_tac >>
  Cases_on `liveness_changed bbs h st (liveness_block bbs cfg h st)` >>
  simp[worklistDefsTheory.wl_step_def, livenessInvariantProofsTheory.lv_processed_block,
       MEM_APPEND] >>
  rpt gen_tac >> strip_tac >> Cases_on `l = h` >> simp[] >>
  first_x_assum (qspecl_then [`l`,`s`] irule) >> simp[] >>
  Cases_on `s = h` >> gvs[livenessBlockProofsTheory.liveness_block_other_inst] >>
  fs[fmp_entry_live_changed] >> metis_tac[LIST_TO_SET_EQ_EMPTY]
QED

Theorem fmp_entry_raw_liveness_endpoints[local]:
  (!l. set (df_at [] (liveness_recompute fn) l
      (LENGTH (liveness_instrs fn.fn_blocks l))) =
    set (liveness_out fn.fn_blocks (cfg_analyze fn) l (liveness_recompute fn))) /\
  (!l s. MEM l (cfg_preds_of (cfg_analyze fn) s) /\
    (df_at [] (liveness_recompute fn) s 0 <> [] \/
     df_at [] (liveness_recompute fn) s
      (LENGTH (liveness_instrs fn.fn_blocks s)) <> []) ==>
    lv_processed (liveness_recompute fn) l)
Proof
  mp_tac (livenessTerminationProofsTheory.liveness_recompute_lift |>
    Q.INST [`Q` |-> `\p.
      lv_queue_consistent fn.fn_blocks (cfg_analyze fn) pred_set$UNIV
        (FST p) (SND p) /\
      (!l s. ~MEM l (FST p) /\ MEM l (cfg_preds_of (cfg_analyze fn) s) /\
        (df_at [] (SND p) s 0 <> [] \/
         df_at [] (SND p) s (LENGTH (liveness_instrs fn.fn_blocks s)) <> []) ==>
        lv_processed (SND p) l)`] |> BETA_RULE) >>
  impl_tac
  >- (conj_tac
      >- (`!s l. liveness_edge_transfer fn.fn_blocks s l [] = []` by
            (rpt gen_tac >> Cases_on `lookup_block s fn.fn_blocks` >>
             simp[liveness_edge_transfer_def, input_vars_from_def]) >>
          simp[livenessConvergenceProofsTheory.lv_queue_consistent_def,
               livenessBlockProofsTheory.liveness_out_def, GSYM MEM,
               dfAnalyzeDefsTheory.init_df_state_def, dfAnalyzeDefsTheory.df_at_def] >>
          rpt strip_tac >>
          qspec_tac (`cfg_succs_of (cfg_analyze fn) l`,`ls`) >>
          Induct >> simp[dfHelperDefsTheory.list_union_def]) >>
      rpt gen_tac >> PairCases_on `p` >> Cases_on `p0` >> simp[] >>
      strip_tac >> conj_tac
      >- (irule livenessConvergenceProofsTheory.lv_queue_step >>
          simp[cfgAnalysisPropsTheory.cfg_edge_symmetry_uncond]) >>
      match_mp_tac (SIMP_RULE bool_ss [LET_THM] fmp_entry_live_queue_preds) >>
      simp[] >> first_assum ACCEPT_TAC) >>
  simp[liveness_recompute_def, livenessTerminationProofsTheory.liveness_recompute_queue_empty,
       livenessConvergenceProofsTheory.lv_queue_consistent_def] >>
  strip_tac >> first_assum ACCEPT_TAC
QED

(* Compare backward transfers at projected instruction positions, given
   the comparison at the end of the block. The discarded restores kill
   no variables; the retained instructions use the very same transfer. *)
Theorem fmp_entry_live_compare_points[local]:
  ys = FILTER (\i. i.inst_opcode <> SETFMP) xs /\
  (!i. i < LENGTH xs /\ (EL i xs).inst_opcode = SETFMP ==>
       (EL i xs).inst_outputs = []) /\
  (!i. i < LENGTH xs ==> raw i = liveness_transfer bbs (EL i xs) (raw (SUC i))) /\
  (!i. i < LENGTH ys ==> erased i = liveness_transfer ebbs (EL i ys) (erased (SUC i))) /\
  set (erased (LENGTH ys)) SUBSET set (raw (LENGTH xs)) ==>
  !d i. d = LENGTH xs - i /\ i <= LENGTH xs ==>
    set (erased (fmp_erased_index xs i)) SUBSET set (raw i)
Proof
  strip_tac >> Induct
  >- (rpt strip_tac >> `i = LENGTH xs` by decide_tac >>
      gvs[fmpRestoreEraseTheory.fmp_erased_index_def, TAKE_LENGTH_ID]) >>
  rpt strip_tac >> `i < LENGTH xs` by decide_tac >>
  `set (erased (fmp_erased_index xs (SUC i))) SUBSET set (raw (SUC i))` by
    (first_x_assum irule >> decide_tac) >>
  drule fmpRestoreErasePlanTheory.fmp_erased_index_suc >> strip_tac >>
  qpat_assum `!i. i < LENGTH xs ==> raw i = _` (qspec_then `i` mp_tac) >>
  simp[] >>
  Cases_on `(EL i xs).inst_opcode = SETFMP`
  >- (fs[] >> simp[liveness_transfer_def, live_update_mem, inst_defs_def,
                     pred_setTheory.SUBSET_DEF] >>
      metis_tac[pred_setTheory.SUBSET_DEF]) >>
  drule_all fmpRestoreEraseShapeTheory.fmp_erased_index_insts >> strip_tac >>
  `fmp_erased_index xs (SUC i) = SUC (fmp_erased_index xs i)` by fs[ADD1] >>
  `erased (fmp_erased_index xs i) =
   liveness_transfer bbs (EL i xs) (erased (SUC (fmp_erased_index xs i)))` by
    (qpat_assum `!i. i < LENGTH _ ==> erased i = _`
       (qspec_then `fmp_erased_index xs i` mp_tac) >>
     simp[] >> simp[liveness_transfer_def]) >>
  asm_rewrite_tac[] >> irule liveness_transfer_mono >> metis_tac[]
QED

Theorem fmp_entry_live_cfg[local]:
  wf_function fn /\ efn = strip_dalloca_restores fn ==>
  (!l s. MEM s (cfg_succs_of (cfg_analyze efn) l) <=>
         MEM s (cfg_succs_of (cfg_analyze fn) l)) /\
  (!l. MEM l (cfg_analyze efn).cfg_dfs_post <=>
       MEM l (cfg_analyze fn).cfg_dfs_post)
Proof
  strip_tac >>
  `wf_function efn` by simp[fmpRestoreEraseShapeTheory.fmp_strip_wf_function] >>
  conj_tac
  >- simp[GSYM codegenReadyComputeTheory.fn_cfg_edge_cfg_analyze,
          fmpRestoreEraseShapeTheory.fmp_strip_cfg] >>
  `!f l. wf_function f ==>
       (MEM l (cfg_analyze f).cfg_dfs_post <=> fn_reachable f l)` by
    (rpt gen_tac >> strip_tac >> drule cfgAnalysisPropsTheory.cfg_analyze_reachable_sets >>
     simp[pred_setTheory.EXTENSION, GSYM codegenReadyComputeTheory.fn_reachable_cfg_analyze] >>
     metis_tac[]) >>
  simp[fn_reachable_def, fmpRestoreEraseShapeTheory.fmp_strip_cfg,
       fmpRestoreEraseShapeTheory.fmp_strip_entry_label]
QED

Theorem fmp_entry_live_edge_transfer[local]:
  wf_function fn ==>
  liveness_edge_transfer (strip_dalloca_restores fn).fn_blocks s l live =
  liveness_edge_transfer fn.fn_blocks s l live
Proof
  strip_tac >> Cases_on `lookup_block s fn.fn_blocks` >>
  simp[liveness_edge_transfer_def, fmpRestoreErasePlanTheory.fmp_strip_lookup_block] >>
  rename1 `lookup_block s fn.fn_blocks = SOME bb` >>
  `list_prefix (\i. i.inst_opcode = PHI) bb.bb_instructions` by
    metis_tac[wf_function_def, lookup_block_mem, fmpStepChunkTheory.bb_well_formed_list] >>
  simp[input_vars_from_def, fmpSourceErasedPointTheory.fmp_source_erased_phis]
QED

Theorem fmp_entry_live_out_subset[local]:
  wf_function fn /\ efn = strip_dalloca_restores fn /\
  (!s. MEM s (cfg_succs_of (cfg_analyze efn) l) ==>
    set (df_at [] st s 0) SUBSET set (df_at [] (liveness_recompute fn) s 0)) ==>
  set (liveness_out efn.fn_blocks (cfg_analyze efn) l st) SUBSET
  set (df_at [] (liveness_recompute fn) l (LENGTH (liveness_instrs fn.fn_blocks l)))
Proof
  strip_tac >>
  `!s. MEM s (cfg_succs_of (cfg_analyze efn) l) <=>
       MEM s (cfg_succs_of (cfg_analyze fn) l)` by metis_tac[fmp_entry_live_cfg] >>
  simp[CONJUNCT1 fmp_entry_raw_liveness_endpoints,
       pred_setTheory.SUBSET_DEF, livenessBlockProofsTheory.liveness_out_def,
       livenessTransferProofsTheory.mem_foldl_list_union, MEM_MAP] >>
  rpt strip_tac >> gvs[] >>
  `MEM s (cfg_succs_of (cfg_analyze fn) l)` by metis_tac[] >>
  qexists `liveness_edge_transfer fn.fn_blocks s l (df_at [] (liveness_recompute fn) s 0)` >>
  conj_tac >- (qexists `s` >> fs[]) >>
  `set (df_at [] st s 0) SUBSET set (df_at [] (liveness_recompute fn) s 0)` by fs[] >>
  drule liveness_edge_transfer_mono >>
  disch_then (qspecl_then [`fn.fn_blocks`,`s`,`l`] mp_tac) >>
  `MEM x (liveness_edge_transfer fn.fn_blocks s l (df_at [] st s 0))` by
    metis_tac[fmp_entry_live_edge_transfer] >>
  simp[pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem fmp_entry_live_instrs[local]:
  liveness_instrs (strip_dalloca_restores fn).fn_blocks l =
  FILTER (\i. i.inst_opcode <> SETFMP) (liveness_instrs fn.fn_blocks l)
Proof
  simp[livenessBlockProofsTheory.liveness_instrs_def,
       fmpRestoreErasePlanTheory.fmp_strip_lookup_block] >>
  Cases_on `lookup_block l fn.fn_blocks` >> simp[]
QED

Theorem fmp_entry_live_compare_update[local]:
  wf_function fn /\ pre_fmp_syntax_ok fn /\ efn = strip_dalloca_restores fn /\
  lv_processed (liveness_recompute fn) l /\
  (!s. MEM s (cfg_succs_of (cfg_analyze efn) l) ==>
    set (df_at [] st s 0) SUBSET set (df_at [] (liveness_recompute fn) s 0)) ==>
  !i. i <= LENGTH (liveness_instrs fn.fn_blocks l) ==>
  set (df_at [] (liveness_block efn.fn_blocks (cfg_analyze efn) l st) l
    (fmp_erased_index (liveness_instrs fn.fn_blocks l) i)) SUBSET
  set (df_at [] (liveness_recompute fn) l i)
Proof
  strip_tac >>
  `!i. i < LENGTH (liveness_instrs fn.fn_blocks l) /\
       (EL i (liveness_instrs fn.fn_blocks l)).inst_opcode = SETFMP ==>
       (EL i (liveness_instrs fn.fn_blocks l)).inst_outputs = []` by
    (Cases_on `lookup_block l fn.fn_blocks` >>
     gvs[livenessBlockProofsTheory.liveness_instrs_def] >>
     rename1 `lookup_block l fn.fn_blocks = SOME bb` >> rpt strip_tac >>
     `MEM (EL i bb.bb_instructions) (fn_insts fn)` by
       (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists `bb` >>
        metis_tac[EL_MEM, lookup_block_mem]) >>
     metis_tac[fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_restore]) >>
  rpt strip_tac >> irule fmp_entry_live_compare_points >> simp[] >>
  conj_tac
  >- (qexists `fn.fn_blocks` >> rpt strip_tac >>
      irule livenessInvariantProofsTheory.lv_coherent_transfer >>
      simp[livenessLocalProofsTheory.liveness_recompute_coherent]) >>
  qexists `(strip_dalloca_restores fn).fn_blocks` >>
  pure_rewrite_tac[GSYM fmp_entry_live_instrs] >>
  simp[livenessBlockProofsTheory.liveness_block_transfer,
       livenessBlockProofsTheory.liveness_block_exit] >>
  irule fmp_entry_live_out_subset >> simp[] >>
  fs[]
QED

Theorem fmp_entry_live_compare_endpoints[local]:
  efn = strip_dalloca_restores fn /\
  (!i. i <= LENGTH (liveness_instrs fn.fn_blocks l) ==>
    set (df_at [] st l (fmp_erased_index (liveness_instrs fn.fn_blocks l) i)) SUBSET
    set (df_at [] (liveness_recompute fn) l i)) ==>
  set (df_at [] st l 0) SUBSET set (df_at [] (liveness_recompute fn) l 0) /\
  set (df_at [] st l (LENGTH (liveness_instrs efn.fn_blocks l))) SUBSET
  set (df_at [] (liveness_recompute fn) l (LENGTH (liveness_instrs fn.fn_blocks l)))
Proof
  strip_tac >> conj_tac
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp[fmpRestoreEraseTheory.fmp_erased_index_def]) >>
  first_x_assum (qspec_then `LENGTH (liveness_instrs fn.fn_blocks l)` mp_tac) >>
  simp[fmpRestoreEraseTheory.fmp_erased_index_def, TAKE_LENGTH_ID, fmp_entry_live_instrs]
QED

(* Even unreachable predecessors can be queued. Compare an erased state
   to the final raw state, and keep track of raw processing for each label
   on the erased queue. *)
Theorem fmp_entry_live_compare_step[local]:
  wf_function fn /\ pre_fmp_syntax_ok fn /\ efn = strip_dalloca_restores fn /\
  EVERY (lv_processed (liveness_recompute fn)) (h::t) /\
  (!l i. i <= LENGTH (liveness_instrs fn.fn_blocks l) ==>
    set (df_at [] st l (fmp_erased_index (liveness_instrs fn.fn_blocks l) i)) SUBSET
    set (df_at [] (liveness_recompute fn) l i)) ==>
  let p = wl_step (liveness_changed efn.fn_blocks)
                    (liveness_block efn.fn_blocks (cfg_analyze efn))
                    (cfg_preds_of (cfg_analyze efn)) (h::t,st) in
  EVERY (lv_processed (liveness_recompute fn)) (FST p) /\
  (!l i. i <= LENGTH (liveness_instrs fn.fn_blocks l) ==>
    set (df_at [] (SND p) l (fmp_erased_index (liveness_instrs fn.fn_blocks l) i)) SUBSET
    set (df_at [] (liveness_recompute fn) l i))
Proof
  simp[worklistDefsTheory.wl_step_def] >> strip_tac >>
  qpat_x_assum `efn = _` SUBST_ALL_TAC >>
  qabbrev_tac `u = liveness_block (strip_dalloca_restores fn).fn_blocks
                    (cfg_analyze (strip_dalloca_restores fn)) h st` >>
  `!l i. i <= LENGTH (liveness_instrs fn.fn_blocks l) ==>
    set (df_at [] u l (fmp_erased_index (liveness_instrs fn.fn_blocks l) i)) SUBSET
    set (df_at [] (liveness_recompute fn) l i)` by
    (rpt strip_tac >> simp[Abbr `u`] >> Cases_on `l = h`
     >- (gvs[] >> irule fmp_entry_live_compare_update >> simp[] >>
         rpt strip_tac >>
         qpat_assum `!l i. _ ==> set (df_at [] st l _) SUBSET _`
           (qspecl_then [`s`,`0`] mp_tac) >>
         simp_tac (srw_ss()) [fmpRestoreEraseTheory.fmp_erased_index_def]) >>
     simp[livenessBlockProofsTheory.liveness_block_other_inst] >>
     first_x_assum irule >> simp[]) >>
  Cases_on `liveness_changed (strip_dalloca_restores fn).fn_blocks h st u` >>
  simp[EVERY_APPEND] >>
  simp[EVERY_MEM] >> rpt strip_tac >> rename1 `MEM l (cfg_preds_of _ h)` >>
  `MEM l (cfg_preds_of (cfg_analyze fn) h)` by
    metis_tac[fmp_entry_live_cfg, cfgAnalysisPropsTheory.cfg_edge_symmetry_uncond] >>
  irule (CONJUNCT2 fmp_entry_raw_liveness_endpoints) >> qexists `h` >> simp[] >>
  strip_tac >> strip_tac >>
  map_every (fn w =>
    mp_tac (fmp_entry_live_compare_endpoints |> Q.INST
      [`efn` |-> `strip_dalloca_restores fn`, `l` |-> `h`, `st` |-> w]) >>
    (impl_tac >- (simp[] >> first_assum ACCEPT_TAC)) >> strip_tac) [`st`, `u`] >>
  gvs[fmp_entry_live_changed, pred_setTheory.SUBSET_EMPTY]
QED

Theorem fmp_entry_live_projected_subset[local]:
  wf_function fn /\ pre_fmp_syntax_ok fn /\
  i <= LENGTH (liveness_instrs fn.fn_blocks l) ==>
  set (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) l
         (fmp_erased_index (liveness_instrs fn.fn_blocks l) i)) SUBSET
  set (live_vars_at (liveness_analyze fn) l i)
Proof
  strip_tac >>
  mp_tac (livenessTerminationProofsTheory.liveness_recompute_lift |>
    Q.INST [`fn` |-> `strip_dalloca_restores fn`, `Q` |-> `\p.
      EVERY (lv_processed (liveness_recompute fn)) (FST p) /\
      (!l i. i <= LENGTH (liveness_instrs fn.fn_blocks l) ==>
        set (df_at [] (SND p) l (fmp_erased_index (liveness_instrs fn.fn_blocks l) i)) SUBSET
        set (df_at [] (liveness_recompute fn) l i))`] |> BETA_RULE) >>
  impl_tac
  >- (conj_tac
      >- (simp[EVERY_MEM, dfAnalyzeDefsTheory.init_df_state_def, dfAnalyzeDefsTheory.df_at_def] >>
          metis_tac[fmp_entry_live_cfg, livenessLocalProofsTheory.liveness_recompute_processed]) >>
      gen_tac >> PairCases_on `p` >> Cases_on `p0` >> simp_tac bool_ss [pairTheory.FST, pairTheory.SND] >>
      simp[MEM] >> strip_tac >>
      match_mp_tac (fmp_entry_live_compare_step |>
        Q.INST [`efn` |-> `strip_dalloca_restores fn`] |> SIMP_RULE bool_ss [LET_THM]) >>
      simp[] >> first_assum ACCEPT_TAC) >>
  simp[liveness_analyze_def, live_vars_at_def, liveness_recompute_def] >>
  strip_tac >> first_x_assum irule >> simp[]
QED

Theorem fmp_entry_phi_live_subset[local]:
  wf_function fn /\ fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  set (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl
         (fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions))) SUBSET
  set (live_vars_at (liveness_analyze fn) lbl (phi_prefix_length bb.bb_instructions))
Proof
  strip_tac >>
  `pre_fmp_syntax_ok fn` by fs[fmp_stage_lowered_def] >>
  `liveness_instrs fn.fn_blocks lbl = bb.bb_instructions` by
    simp[livenessBlockProofsTheory.liveness_instrs_def] >>
  qpat_assum `liveness_instrs _ _ = _` (once_rewrite_tac o single o SYM) >>
  irule fmp_entry_live_projected_subset >> simp[phi_prefix_length_le]
QED

Theorem fmp_entry_after_use_erasure[local]:
  wf_function fn /\
  erase_dalloca_restores infos fn = strip_dalloca_restores fn ==>
  (MEM lbl (fmp_entry_after_use infos fn) <=>
   MEM lbl (fmp_entry_after_use infos (strip_dalloca_restores fn)))
Proof
  strip_tac >> eq_tac
  >- metis_tac[fmpStageControlSeedPhiTheory.fmp_control_after_use_strip,
               fmpRestoreEraseShapeTheory.fmp_strip_wf_function] >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  `wf_function efn` by
    simp[Abbr `efn`, fmpRestoreEraseShapeTheory.fmp_strip_wf_function] >>
  `(!l s. MEM s (cfg_succs_of (cfg_analyze efn) l) <=>
          MEM s (cfg_succs_of (cfg_analyze fn) l)) /\
   (!l. MEM l (cfg_analyze efn).cfg_dfs_post <=>
        MEM l (cfg_analyze fn).cfg_dfs_post)` by
    (irule fmp_entry_live_cfg >> simp[Abbr `efn`]) >>
  `!f l. wf_function f ==>
      (MEM l (cfg_analyze f).cfg_dfs_pre <=>
       MEM l (cfg_analyze f).cfg_dfs_post)` by
    (rpt strip_tac >> drule cfgAnalysisPropsTheory.cfg_analyze_reachable_sets >>
     simp[pred_setTheory.EXTENSION]) >>
  `!l. MEM l (cfg_analyze efn).cfg_dfs_pre <=>
       MEM l (cfg_analyze fn).cfg_dfs_pre` by metis_tac[] >>
  pure_rewrite_tac[fmp_entry_after_use_reach] >> strip_tac >>
  fs[fmp_entry_touch_blocks_def, MEM_FILTER] >>
  qpat_x_assum `MEM bb efn.fn_blocks` mp_tac >>
  simp[Abbr `efn`, fmpRestoreEraseTheory.strip_dalloca_restores_def, MEM_MAP] >>
  disch_then (qx_choose_then `raw` strip_assume_tac) >>
  qexistsl [`raw`, `succ`] >>
  gvs[fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
  metis_tac[]
QED

(* Walks in the raw CFG remain walks in the erased CFG. *)
Theorem fmp_entry_erased_dfs[local]:
  wf_function fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre ==>
  MEM lbl (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre
Proof
  strip_tac >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  `wf_function efn` by
    simp[Abbr `efn`, fmpRestoreEraseShapeTheory.fmp_strip_wf_function] >>
  Cases_on `entry_block fn` >- fs[cfg_analyze_dfs_pre] >>
  rename1 `entry_block fn = SOME rb` >>
  `fn_entry_label efn = SOME rb.bb_label` by
    simp[Abbr `efn`, fmpRestoreEraseShapeTheory.fmp_strip_entry_label,
         fn_entry_label_def] >>
  Cases_on `entry_block efn` >> fs[fn_entry_label_def] >>
  rename1 `entry_block efn = SOME eb` >>
  `!f l. wf_function f ==>
      (MEM l (cfg_analyze f).cfg_dfs_pre <=> cfg_reachable_of (cfg_analyze f) l)` by
    (rpt strip_tac >>
     drule cfgAnalysisPropsTheory.cfg_analyze_reachable_sets >>
     simp[pred_setTheory.EXTENSION] >> metis_tac[]) >>
  `cfg_path (cfg_analyze fn) rb.bb_label lbl` by
    metis_tac[cfgAnalysisPropsTheory.cfg_analyze_semantic_reachability] >>
  `cfg_path (cfg_analyze efn) eb.bb_label lbl` suffices_by
    metis_tac[cfgAnalysisPropsTheory.cfg_analyze_semantic_reachability] >>
  simp[cfg_path_def] >>
  irule RTC_MONOTONE >>
  qexists `\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)` >>
  simp[GSYM cfg_path_def, Abbr `efn`, fmp_strip_cfg_edge]
QED

Theorem fmp_entry_erased_jump_points[local]:
  wf_function fn /\
  lookup_block pl fn.fn_blocks = SOME pb /\
  lookup_block sl fn.fn_blocks = SOME bb /\
  LENGTH pb.bb_instructions = SUC j /\
  MEM (EL j pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
  MEM sl (cfg_succs_of (cfg_analyze fn) pl) ==>
  ?epb ebb.
    lookup_block pl (strip_dalloca_restores fn).fn_blocks = SOME epb /\
    lookup_block sl (strip_dalloca_restores fn).fn_blocks = SOME ebb /\
    epb.bb_label = pl /\ ebb.bb_label = sl /\
    MEM epb (strip_dalloca_restores fn).fn_blocks /\
    MEM ebb (strip_dalloca_restores fn).fn_blocks /\
    epb.bb_instructions = FILTER (\i. i.inst_opcode <> SETFMP) pb.bb_instructions /\
    ebb.bb_instructions = FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions /\
    epb.bb_instructions <> [] /\
    fmp_erased_index pb.bb_instructions j = PRE (LENGTH epb.bb_instructions) /\
    EL (PRE (LENGTH epb.bb_instructions)) epb.bb_instructions = EL j pb.bb_instructions /\
    collect_phis ebb.bb_instructions = collect_phis bb.bb_instructions /\
    phi_prefix_length ebb.bb_instructions = phi_prefix_length bb.bb_instructions /\
    fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions) =
      phi_prefix_length ebb.bb_instructions /\
    MEM sl (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) pl) /\
    (MEM pl (cfg_analyze fn).cfg_dfs_pre ==>
     MEM pl (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre) /\
    (MEM sl (cfg_analyze fn).cfg_dfs_pre ==>
     MEM sl (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre)
Proof
  strip_tac >>
  qabbrev_tac `epb = pb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) pb.bb_instructions` >>
  qabbrev_tac `ebb = bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  `lookup_block pl (strip_dalloca_restores fn).fn_blocks = SOME epb` by
    simp[Abbr `epb`, fmpRestoreErasePlanTheory.fmp_strip_lookup_block] >>
  `lookup_block sl (strip_dalloca_restores fn).fn_blocks = SOME ebb` by
    simp[Abbr `ebb`, fmpRestoreErasePlanTheory.fmp_strip_lookup_block] >>
  `MEM epb (strip_dalloca_restores fn).fn_blocks /\
   MEM ebb (strip_dalloca_restores fn).fn_blocks /\
   epb.bb_label = pl /\ ebb.bb_label = sl` by
    metis_tac[lookup_block_mem, lookup_block_label] >>
  `bb_well_formed epb /\ bb_well_formed bb` by
    metis_tac[wf_function_def, lookup_block_mem,
              fmpRestoreEraseShapeTheory.fmp_strip_wf_function] >>
  `j < LENGTH pb.bb_instructions /\ (EL j pb.bb_instructions).inst_opcode <> SETFMP` by
    fs[] >>
  `fmp_erased_index pb.bb_instructions j < LENGTH epb.bb_instructions /\
   EL (fmp_erased_index pb.bb_instructions j) epb.bb_instructions =
     EL j pb.bb_instructions` by
    simp[Abbr `epb`, fmpRestoreEraseShapeTheory.fmp_erased_index_insts] >>
  `is_terminator (EL (fmp_erased_index pb.bb_instructions j) epb.bb_instructions).inst_opcode` by
    fs[is_terminator_def] >>
  `epb.bb_instructions <> [] /\
   fmp_erased_index pb.bb_instructions j = PRE (LENGTH epb.bb_instructions)` by
    metis_tac[bb_well_formed_def] >>
  `list_prefix (\i. i.inst_opcode = PHI) bb.bb_instructions` by
    fs[fmpStepChunkTheory.bb_well_formed_list] >>
  `collect_phis ebb.bb_instructions = collect_phis bb.bb_instructions /\
   phi_prefix_length ebb.bb_instructions = phi_prefix_length bb.bb_instructions /\
   fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions) =
     phi_prefix_length ebb.bb_instructions` by
    simp[Abbr `ebb`, fmpSourceErasedPointTheory.fmp_source_erased_phis] >>
  `EL (PRE (LENGTH epb.bb_instructions)) epb.bb_instructions =
   EL j pb.bb_instructions` by metis_tac[] >>
  qexistsl [`epb`, `ebb`] >>
  simp[fmp_strip_cfg_edge, fmp_entry_erased_dfs] >>
  simp[Abbr `epb`, Abbr `ebb`]
QED

Theorem fmp_entry_effect_cases[local]:
  !ins prev v u. phi_eff (SOME prev) v ins = SOME (Var u) ==>
    (u = v /\ EVERY (\q. ~MEM v q.inst_outputs) (collect_phis ins)) \/
    (?phi. MEM phi (collect_phis ins) /\ MEM v phi.inst_outputs /\
      resolve_phi prev phi.inst_operands = SOME (Var u))
Proof
  Induct >> simp[phi_eff_def, phi_read_def, collect_phis_def] >>
  rpt gen_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[] >>
  Cases_on `MEM v h.inst_outputs` >> simp[]
  >- (Cases_on `h.inst_outputs = [v]` >> simp[] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`prev`,`v`,`u`] mp_tac) >>
  Cases_on `phi_read (SOME prev) v ins` >> simp[phi_eff_def] >>
  metis_tac[]
QED

(* Live-edge transfer supplies either a selected PHI or a non-PHI key.
   SSA identifies the selected writer in the original function, even when
   the live-edge witness was computed on the erased function. *)
Theorem fmp_entry_effect_from_live_edge[local]:
  ssa_form fn /\ MEM bb fn.fn_blocks /\
  ((?phi. MEM phi (collect_phis bb.bb_instructions) /\
          MEM v phi.inst_outputs /\
          !u. resolve_phi pl phi.inst_operands = SOME (Var u) ==> MEM u live) \/
   (MEM v live /\ EVERY (\q. ~MEM v q.inst_outputs) (collect_phis bb.bb_instructions))) /\
  phi_eff (SOME pl) v bb.bb_instructions = SOME (Var u) ==>
  MEM u live
Proof
  strip_tac >> drule fmp_entry_effect_cases >> strip_tac >> gvs[]
  >- (gvs[EVERY_MEM] >> metis_tac[]) >-
  (`phi = phi'` by
     (irule ssa_outputs_same_inst >>
      conj_tac >- (qexists `fn` >> simp[fn_insts_blocks_MEM] >>
        metis_tac[collect_phis_mem]) >>
      qexists `v` >> simp[]) >>
   gvs[])
  >- gvs[EVERY_MEM] >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

Theorem fmp_entry_effect_live[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  fmp_reclaim_states infos fn = SOME states /\
  MEM pl (cfg_analyze fn).cfg_dfs_pre /\
  MEM sl (cfg_analyze fn).cfg_dfs_pre /\
  MEM sl (cfg_succs_of (cfg_analyze fn) pl) /\
  lookup_block pl fn.fn_blocks = SOME pb /\
  lookup_block sl fn.fn_blocks = SOME bb /\
  pb.bb_instructions <> [] /\
  MEM v (live_vars_at (liveness_analyze fn) sl
    (phi_prefix_length bb.bb_instructions)) /\
  phi_eff (SOME pl) v bb.bb_instructions = SOME (Var u) ==>
  MEM u (live_vars_at (liveness_analyze fn) pl
    (PRE (LENGTH pb.bb_instructions)))
Proof
  strip_tac >> drule_all fmp_stage_live_edge >> strip_tac >>
  irule fmp_entry_effect_from_live_edge >>
  goal_assum (drule_at Any) >> simp[] >>
  metis_tac[lookup_block_mem]
QED

Theorem fmp_entry_effect_live_erased[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  MEM pl (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
  MEM sl (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
  MEM sl (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) pl) /\
  lookup_block pl (strip_dalloca_restores fn).fn_blocks = SOME epb /\
  lookup_block sl (strip_dalloca_restores fn).fn_blocks = SOME ebb /\
  epb.bb_instructions <> [] /\
  collect_phis ebb.bb_instructions = collect_phis bb.bb_instructions /\
  MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) sl
    (phi_prefix_length ebb.bb_instructions)) /\
  phi_eff (SOME pl) v bb.bb_instructions = SOME (Var u) ==>
  MEM u (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) pl
    (PRE (LENGTH epb.bb_instructions)))
Proof
  strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by
    simp[fmpRestoreEraseShapeTheory.fmp_strip_wf_function] >>
  `fn_inst_wf (strip_dalloca_restores fn)` by
    (simp[fn_inst_wf_def] >> rpt strip_tac >>
     `MEM inst (fn_insts (strip_dalloca_restores fn))` by
       metis_tac[fn_insts_def, fmp_fn_insts_blocks_intro] >>
     fs[fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, MEM_FILTER, fn_insts_def] >>
     fs[fn_inst_wf_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  simp[] >> rpt strip_tac >>
  drule_all fmp_stage_live_edge >> strip_tac >>
  irule fmp_entry_effect_from_live_edge >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Theorem fmp_entry_effect_tracked[local]:
  MEM bb fn.fn_blocks /\ ~retpc_var fn v /\
  phi_eff (SOME pl) v bb.bb_instructions = SOME (Var u) ==>
  ~retpc_var fn u
Proof
  strip_tac >> drule fmp_entry_effect_cases >> strip_tac >> gvs[] >>
  `MEM phi bb.bb_instructions /\ phi.inst_opcode = PHI` by
    metis_tac[collect_phis_mem] >>
  `MEM phi (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `MEM (Var u) phi.inst_operands` by
    metis_tac[venomExecProofsTheory.resolve_phi_MEM_el] >>
  gvs[retpc_var_def] >> metis_tac[copy_phi_var_phi]
QED

Theorem fmp_entry_jump_phis_live[local]:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  (!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions) /\
  phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions /\
  fmp_env_rel sm fn live G tn.t_var sb tb /\
  sb.vs_labels = tb.vs_labels /\ sb.vs_current_bb = tb.vs_current_bb /\
  (!v u. MEM v next /\ phi_eff (SOME sb.vs_current_bb) v bb.bb_instructions = SOME (Var u) ==>
    MEM u live) /\
  enters_block fn (jump_to lbl sb) s1 ==>
  ?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_env_rel sm fn next (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn).t_var s1 t1 /\
    t1 = (jump_to lbl tb) with <|vs_vars := t1.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
    (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==>
      FLOOKUP t1.vs_vars v = FLOOKUP (jump_to lbl tb).vs_vars v)
Proof
  strip_tac >> irule fmp_entry_phis_transport >> simp[jump_to_def] >>
  qexists `live` >> reverse conj_tac >- gvs[fmp_env_rel_def, jump_to_def] >>
  qpat_x_assum `sb.vs_current_bb = tb.vs_current_bb` (fn th => fs[GSYM th]) >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- metis_tac[] >>
  irule fmp_entry_effect_tracked >> goal_assum (drule_at Any) >>
  metis_tac[lookup_block_mem]
QED

Theorem fmp_entry_jump_phis[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  fmp_reclaim_states infos fn = SOME states /\
  MEM sb.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  LENGTH pb.bb_instructions = SUC sb.vs_inst_idx /\
  (!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions) /\
  phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn)
    sb.vs_current_bb sb.vs_inst_idx) G tn.t_var sb tb /\
  sb.vs_labels = tb.vs_labels /\ sb.vs_current_bb = tb.vs_current_bb /\
  enters_block fn (jump_to lbl sb) s1 ==>
  ?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) lbl
      (phi_prefix_length bb.bb_instructions))
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn).t_var s1 t1 /\
    t1 = (jump_to lbl tb) with <|vs_vars := t1.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
    (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==>
      FLOOKUP t1.vs_vars v = FLOOKUP (jump_to lbl tb).vs_vars v)
Proof
  strip_tac >> irule fmp_entry_jump_phis_live >> simp[] >>
  qexists `live_vars_at (liveness_analyze fn) sb.vs_current_bb sb.vs_inst_idx` >>
  simp[] >> rpt strip_tac >>
  `pb.bb_instructions <> []` by (Cases_on `pb.bb_instructions` >> gvs[]) >>
  qpat_x_assum `sb.vs_current_bb = tb.vs_current_bb` (fn th => fs[GSYM th]) >>
  drule_all fmp_entry_effect_live >> simp[]
QED

Theorem fmp_entry_jump_phis_erased[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  MEM sb.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
  MEM lbl (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
  MEM lbl (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) sb.vs_current_bb) /\
  lookup_block sb.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME epb /\
  lookup_block lbl (strip_dalloca_restores fn).fn_blocks = SOME ebb /\
  lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  epb.bb_instructions <> [] /\
  collect_phis ebb.bb_instructions = collect_phis bb.bb_instructions /\
  fmp_erased_index pb.bb_instructions sb.vs_inst_idx = PRE (LENGTH epb.bb_instructions) /\
  fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions) =
    phi_prefix_length ebb.bb_instructions /\
  (!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions) /\
  phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    sb.vs_current_bb (fmp_erased_index pb.bb_instructions sb.vs_inst_idx)) G tn.t_var sb tb /\
  sb.vs_labels = tb.vs_labels /\ sb.vs_current_bb = tb.vs_current_bb /\
  enters_block fn (jump_to lbl sb) s1 ==>
  ?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_env_rel sm fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl
      (fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions)))
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn).t_var s1 t1 /\
    t1 = (jump_to lbl tb) with <|vs_vars := t1.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
    (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==>
      FLOOKUP t1.vs_vars v = FLOOKUP (jump_to lbl tb).vs_vars v)
Proof
  strip_tac >> irule fmp_entry_jump_phis_live >> simp[] >>
  qexists `live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    sb.vs_current_bb (PRE (LENGTH epb.bb_instructions))` >>
  simp[] >> reverse conj_tac >- gvs[] >>
  rpt strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_mem] >>
  qpat_x_assum `sb.vs_current_bb = tb.vs_current_bb` (fn th => fs[GSYM th]) >>
  drule_all fmp_entry_effect_live_erased >> simp[]
QED

Theorem fmp_entry_phi_read_collect[local]:
  !ins. phi_read prev v (collect_phis ins) = phi_read prev v ins
Proof
  Induct >> simp[collect_phis_def, phi_read_def] >> gen_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[phi_read_def]
QED

Theorem fmp_entry_prov_restrict_lookup[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME ebb /\
  collect_phis ebb.bb_instructions = collect_phis bb.bb_instructions /\
  (!u. phi_eff s.vs_prev_bb v bb.bb_instructions = SOME (Var u) ==> MEM u live) ==>
  FLOOKUP (entry_prov (strip_dalloca_restores fn) s (DRESTRICT G (set live))) v =
  FLOOKUP (entry_prov fn s G) v
Proof
  strip_tac >>
  `phi_read s.vs_prev_bb v ebb.bb_instructions = phi_read s.vs_prev_bb v bb.bb_instructions` by
    metis_tac[fmp_entry_phi_read_collect] >>
  simp[entry_prov_def, FLOOKUP_phis_prov, phi_eff_def] >>
  qpat_x_assum `!u. _` (mp_tac o REWRITE_RULE [phi_eff_def]) >>
  Cases_on `phi_read s.vs_prev_bb v bb.bb_instructions` >>
  simp[op_prov_def, FLOOKUP_DRESTRICT] >>
  Cases_on `x` >> simp[] >>
  rename1 `phi_read _ _ bb.bb_instructions = SOME (SOME op)` >>
  Cases_on `op` >> simp[]
QED

Theorem fmp_entry_restricted_cover_jump[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  MEM sb.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
  MEM lbl (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
  MEM lbl (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) sb.vs_current_bb) /\
  lookup_block sb.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME epb /\
  lookup_block lbl (strip_dalloca_restores fn).fn_blocks = SOME ebb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  epb.bb_instructions <> [] /\
  collect_phis ebb.bb_instructions = collect_phis bb.bb_instructions /\
  eidx = PRE (LENGTH epb.bb_instructions) /\
  enext = phi_prefix_length ebb.bb_instructions /\
  fmp_frame_covers sm env eb lo (DRESTRICT G (set (live_vars_at
    (liveness_analyze (strip_dalloca_restores fn)) sb.vs_current_bb eidx))) ==>
  fmp_frame_covers sm env eb lo (DRESTRICT (entry_prov fn (jump_to lbl sb) G)
    (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl enext)))
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_mem] >>
  qabbrev_tac `live = live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    sb.vs_current_bb eidx` >>
  `fmp_frame_covers sm env eb lo
    (entry_prov (strip_dalloca_restores fn) (jump_to lbl sb) (DRESTRICT G (set live)))` by
    (irule fmp_stage_covers_phis >> simp[jump_to_def, fmpRestoreEraseShapeTheory.fmp_strip_wf_function] >>
     goal_assum (drule_at Any)) >>
  simp[fmp_frame_covers_def, FLOOKUP_DRESTRICT] >> rpt strip_tac >>
  `FLOOKUP (entry_prov (strip_dalloca_restores fn) (jump_to lbl sb)
    (DRESTRICT G (set live))) v = FLOOKUP (entry_prov fn (jump_to lbl sb) G) v` by
    (irule fmp_entry_prov_restrict_lookup >> simp[jump_to_def] >>
     simp[Abbr `live`] >> rpt strip_tac >>
     drule_all fmp_entry_effect_live_erased >> simp[]) >>
  fs[fmp_frame_covers_def] >> metis_tac[]
QED

Theorem fmp_entry_jump_past_root[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) /\
  lookup_block rl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  MEM (EL idx bb.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
  (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) ==>
  rp <= idx
Proof
  strip_tac >>
  `~(SUC idx = rp)` by
    (strip_tac >> drule_all fmp_stage_root_crossing >> gvs[]) >>
  qpat_x_assum `fmp_stage_root _ _ _ = _` mp_tac >>
  simp[fmp_stage_root_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule split_fmp_entry_users >> strip_tac >>
  gvs[lookup_block_def, FIND_def, INDEX_FIND_def] >>
  `~(idx < LENGTH users)` by
    (strip_tac >>
     `MEM (EL idx users) users` by simp[EL_MEM] >>
     fs[EVERY_MEM, EL_APPEND_EQN]) >>
  Cases_on `retpc` >> gvs[callLayoutDefsTheory.OPTION_TO_LIST_def] >>
  decide_tac
QED

Theorem fmp_entry_stack_not_phi_output[local]:
  ssa_form fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i (fn_insts analyzed) ==> MEM i (fn_insts fn)) /\
  fmp_reclaim_states infos analyzed = SOME states /\
  df_at NONE states lbl idx = SOME st /\ MEM v st.frs_stack /\
  MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
  ~MEM v i.inst_outputs
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> qexists `bb` >> simp[]) >>
  drule_all fmpStepAnalysisTheory.fmp_reclaim_states_stack >>
  rewrite_tac[EVERY_MEM] >> disch_then drule >>
  rewrite_tac[fmpStepStackTheory.fmp_dalloca_output_def] >> strip_tac >>
  strip_tac >>
  `inst = i` by (irule ssa_outputs_same_inst >> fs[fn_insts_def] >> metis_tac[]) >>
  gvs[]
QED

(* The analysis stack can come from a retained instruction list, but
   SSA uniqueness and the ledger both refer to the raw function. *)
Theorem fmp_entry_jump_ledger_from_stack[local]:
  ssa_form fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i (fn_insts analyzed) ==> MEM i (fn_insts fn)) /\
  fmp_reclaim_states infos analyzed = SOME states /\
  df_at NONE states lbl idx = SOME st /\
  fmp_ledger_ok (fn_insts fn) env t lo regions /\
  MAP (\r. r.fr_mark) regions = st.frs_stack ++ ks /\
  EVERY (\r. elo <= r.fr_lo) regions /\
  fmp_ledger_link sm eb lo regions /\
  fmp_sites_ok sm fmp0 raw0 lo raw_fmp /\
  (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==> lookup_var v t1 = lookup_var v t) ==>
  fmp_ledger_ok (fn_insts fn) env t1 lo (TAKE (LENGTH st.frs_stack) regions) /\
  MAP (\r. r.fr_mark) (TAKE (LENGTH st.frs_stack) regions) = st.frs_stack /\
  EVERY (\r. elo <= r.fr_lo) (TAKE (LENGTH st.frs_stack) regions) /\
  fmp_ledger_link sm eb lo (TAKE (LENGTH st.frs_stack) regions)
Proof
  strip_tac >> irule fmp_ledger_restrict_stack >>
  conj_tac >- metis_tac[] >> simp[] >>
  reverse conj_tac >- metis_tac[] >> qexists `t` >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> rpt strip_tac >>
  `MEM r.fr_mark st.frs_stack` by
    (`MEM r.fr_mark (MAP (\r. r.fr_mark) (TAKE (LENGTH st.frs_stack) regions))` by
       (simp[MEM_MAP] >> metis_tac[]) >>
     gvs[MAP_TAKE, TAKE_LENGTH_APPEND]) >>
  drule_all fmp_entry_stack_not_phi_output >> simp[]
QED

Theorem fmp_entry_jump_ledger[local]:
  wf_function fn /\ ssa_form fn /\
  fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\
  MEM pb fn.fn_blocks /\ MEM bb fn.fn_blocks /\
  MEM bb.bb_label (cfg_succs_of (cfg_analyze fn) pb.bb_label) /\
  LENGTH pb.bb_instructions = SUC idx /\
  MEM (EL idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
  df_at NONE states pb.bb_label idx = SOME st /\
  fmp_ledger_ok (fn_insts fn) env t lo regions /\
  MAP (\r. r.fr_mark) regions =
    SND (fmp_pop_at infos fn (liveness_analyze fn) env (pb.bb_label,idx)
      (EL idx pb.bb_instructions) st) /\
  EVERY (\r. elo <= r.fr_lo) regions /\
  fmp_ledger_link sm eb lo regions /\
  fmp_sites_ok sm fmp0 raw0 lo raw_fmp /\
  (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==> lookup_var v t1 = lookup_var v t) ==>
  ?st' regions'.
    df_at NONE states bb.bb_label (phi_prefix_length bb.bb_instructions) = SOME st' /\
    fmp_ledger_ok (fn_insts fn) env t1 lo regions' /\
    MAP (\r. r.fr_mark) regions' = st'.frs_stack /\
    EVERY (\r. elo <= r.fr_lo) regions' /\
    fmp_ledger_link sm eb lo regions' /\
    regions' = TAKE (LENGTH st'.frs_stack) regions
Proof
  strip_tac >>
  `?st' ks. df_at NONE states bb.bb_label
       (phi_prefix_length bb.bb_instructions) = SOME st' /\
    SND (fmp_pop_at infos fn (liveness_analyze fn) env (pb.bb_label,idx)
      (EL idx pb.bb_instructions) st) = st'.frs_stack ++ ks` by
    (irule fmp_analysis_jump_phi_prefix >> simp[] >>
     metis_tac[venomExecProofsTheory.phi_prefix_length_le,
               venomExecProofsTheory.phi_prefix_length_el_phi]) >>
  `!i. MEM i (fn_insts fn) ==> MEM i (fn_insts fn)` by simp[] >>
  `MAP (\r. r.fr_mark) regions = st'.frs_stack ++ ks` by metis_tac[] >>
  drule_all fmp_entry_jump_ledger_from_stack >> strip_tac >>
  qexistsl [`st'`, `TAKE (LENGTH st'.frs_stack) regions`] >> simp[]
QED

Theorem fmp_entry_erased_jump_stack[local]:
  let erased = strip_dalloca_restores fn in
  wf_function fn /\
  fmp_reclaim_states infos erased = SOME states /\
  fmp_base_analyze (fn_insts erased) = SOME env /\
  MEM epb erased.fn_blocks /\ MEM ebb erased.fn_blocks /\
  MEM ebb.bb_label (cfg_succs_of (cfg_analyze erased) epb.bb_label) /\
  LENGTH epb.bb_instructions = SUC eidx /\
  EL eidx epb.bb_instructions = bi /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  df_at NONE states epb.bb_label eidx = SOME st ==>
  ?st' ks. df_at NONE states ebb.bb_label (phi_prefix_length ebb.bb_instructions) = SOME st' /\
    SND (fmp_pop_at infos erased (liveness_analyze erased) env
           (epb.bb_label,eidx) bi st) = st'.frs_stack ++ ks
Proof
  simp[] >> strip_tac >>
  qpat_assum `EL eidx epb.bb_instructions = bi` (SUBST1_TAC o SYM) >>
  irule fmp_analysis_jump_phi_prefix >>
  simp[fmpRestoreEraseShapeTheory.fmp_strip_wf_function,
       phi_prefix_length_le, phi_prefix_length_el_phi]
QED

(* A point invariant can use weaker syntax than full instruction WF.
   Successful lowering supplies singleton DALLOCA outputs, which are
   the only output-arity checks needed by the reclaim guard. *)
Theorem fmp_entry_process_invariant[local]:
  P NONE /\ P seed /\ (!a b. P a /\ P b ==> P (fmp_reclaim_option_join a b)) /\
  (!p i a. MEM i (fn_insts fn) /\ P a ==> P (transfer p i a)) /\
  FEVERY (P o SND) st.ds_boundary /\ FEVERY (P o SND) st.ds_inst ==>
  let st' = fmp_process_block transfer (SOME (entry,seed)) cfg fn.fn_blocks lbl st in
  FEVERY (P o SND) st'.ds_boundary /\ FEVERY (P o SND) st'.ds_inst
Proof
  strip_tac >>
  drule_all (DISCH_ALL (CONJUNCT1 (UNDISCH fmpStageDallocaFrontierTheory.fmp_guard_fold_at))) >>
  strip_tac >> simp[fmpReclaimDefsTheory.fmp_process_block_def, COND_RAND, COND_RATOR] >>
  disj2_tac >>
  irule (CONJUNCT2 FEVERY_STRENGTHEN_THM) >> simp[] >>
  first_x_assum irule >> simp[dfAnalyzeDefsTheory.df_boundary_def] >>
  Cases_on `FLOOKUP st.ds_boundary lbl` >> fs[FEVERY_ALL_FLOOKUP] >> metis_tac[]
QED

Theorem fmp_entry_analysis_invariant[local]:
  P NONE /\ P (SOME fmp_empty_reclaim_state) /\
  (!a b. P a /\ P b ==> P (fmp_reclaim_option_join a b)) /\
  (!p i a live env. MEM i (fn_insts fn) /\ P a ==> P (fmp_transfer infos fn live env p i a)) /\
  fmp_reclaim_states infos fn = SOME states ==>
  P (df_at NONE states lbl idx)
Proof
  strip_tac >>
  `?env. fmp_reclaim_analyze_fuel (fmp_reclaim_fuel fn) infos fn
    (liveness_analyze fn) env = SOME states` by
    (fs[fmpReclaimDefsTheory.fmp_reclaim_states_def, AllCaseEqs()] >> metis_tac[]) >>
  `FEVERY (P o SND) states.ds_inst` suffices_by
    (simp[FEVERY_ALL_FLOOKUP, dfAnalyzeDefsTheory.df_at_def] >>
     Cases_on `FLOOKUP states.ds_inst (lbl,idx)` >> simp[] >>
     strip_tac >> first_x_assum drule >> simp[]) >>
  pop_assum mp_tac >> simp[fmpReclaimDefsTheory.fmp_reclaim_analyze_fuel_def] >>
  Cases_on `entry_block fn` >> simp[] >> strip_tac >> gvs[] >>
  irule fmpStageDallocaFrontierTheory.fmp_guard_populate >> simp[] >>
  qmatch_goalsub_abbrev_tac `SND (wl_iterate_fuel fuel changed process deps wl init)` >>
  qabbrev_tac `Q = \s : fmp_reclaim_state option df_state.
    FEVERY (P o SND) s.ds_boundary /\ FEVERY (P o SND) s.ds_inst` >>
  `Q (SND (wl_iterate_fuel fuel changed process deps wl init))`
    suffices_by simp[Abbr `Q`] >>
  irule fmpStepAnalysisTheory.fmp_worklist_valid >>
  simp[Abbr `Q`, Abbr `process`, Abbr `init`] >> conj_tac
  >- (simp[dfAnalyzeDefsTheory.init_df_state_def, FEVERY_ALL_FLOOKUP] >>
      metis_tac[dfAnalyzeProofsTheory.foldl_fempty_val]) >>
  rpt gen_tac >> strip_tac >>
  irule (SIMP_RULE bool_ss [LET_THM] fmp_entry_process_invariant) >> simp[]
QED

Theorem fmp_entry_enabled_from_shape[local]:
  (!i. MEM i (fn_insts fn) ==>
    i.inst_opcode <> GETFMP /\ (i.inst_opcode = DALLOCA ==> LENGTH i.inst_outputs = 1)) /\
  fmp_reclaim_states infos fn = SOME states /\ df_at NONE states lbl idx = SOME st ==>
  st.frs_can_reclaim /\ st.frs_captures = []
Proof
  strip_tac >>
  qabbrev_tac `P = OPTION_ALL (\a. a.frs_can_reclaim /\ a.frs_captures = [])` >>
  `P (df_at NONE states lbl idx)` suffices_by simp[Abbr `P`, OPTION_ALL_def] >>
  irule fmp_entry_analysis_invariant >>
  simp[Abbr `P`, OPTION_ALL_def, fmpReclaimDefsTheory.fmp_empty_reclaim_state_def] >>
  conj_tac
  >- (Cases >> Cases >> simp[OPTION_ALL_def, fmpReclaimDefsTheory.fmp_reclaim_option_join_def,
                fmpReclaimDefsTheory.fmp_reclaim_join_def, dfHelperDefsTheory.list_union_def]) >>
  qexistsl [`fn`, `infos`] >> simp[] >>
  rpt gen_tac >> Cases_on `a` >> simp[OPTION_ALL_def] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  simp[fmpReclaimDefsTheory.fmp_transfer_def, fmpReclaimDefsTheory.fmp_reclaim_step_def] >>
  pairarg_tac >>
  simp[fmpReclaimDefsTheory.fmp_apply_effect_def] >>
  Cases_on `fmp_clears_marks infos i` >>
  simp[OPTION_ALL_def, fmpReclaimDefsTheory.fmp_empty_reclaim_state_def] >>
  Cases_on `i.inst_opcode = DALLOCA`
  >- (`?m. i.inst_outputs = [m]` by (Cases_on `i.inst_outputs` >> fs[LENGTH_NIL]) >>
      simp[fmpAliasDefsTheory.fmp_single_output_def, OPTION_ALL_def]) >>
  fs[fmpReclaimDefsTheory.fmp_getfmp_outputs_def, OPTION_ALL_def, dfHelperDefsTheory.list_union_def]
QED

Theorem fmp_entry_lowered_reclaim_guard[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  df_at NONE states lbl idx = SOME st ==>
  st.frs_can_reclaim /\ st.frs_captures = []
Proof
  strip_tac >>
  `!i. MEM i (fn_insts (strip_dalloca_restores fn)) ==>
    i.inst_opcode <> GETFMP /\ (i.inst_opcode = DALLOCA ==> LENGTH i.inst_outputs = 1)`
    suffices_by (strip_tac >> drule_all fmp_entry_enabled_from_shape >> simp[]) >>
  qpat_x_assum `fmp_stage_lowered _ _ _ _ _` mp_tac >> simp[fmp_stage_lowered_def] >>
  strip_tac >> gen_tac >> strip_tac >> conj_tac
  >- (`MEM i (fn_insts fn)` by
        fs[fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, MEM_FILTER] >>
      drule_all fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_opcode >>
      Cases_on `i.inst_opcode = GETFMP` >> simp[fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
  strip_tac >> qabbrev_tac `efn = strip_dalloca_restores fn` >>
  Cases_on `efn.fn_fmp_signature`
  >- (`fmp_lower_input infos (strip_ctx_dalloca_restores ctx) efn` by
        (CCONTR_TAC >> fs[fmp_lower_function_with_info_def]) >>
      qpat_x_assum `fmp_lower_input _ _ _` mp_tac >>
      fs[fmp_lower_input_def, fmp_lower_blocks_shape_def, fmp_lower_insts_shape_def,
         fn_insts_def, MEM_fn_insts_blocks_iff, EVERY_MEM] >> strip_tac >>
      `fmp_lower_inst_shape infos (strip_ctx_dalloca_restores ctx) i` by metis_tac[] >>
      gvs[fmp_lower_inst_shape_def]) >>
  `no_raw_fmp_ops efn` by
    (CCONTR_TAC >> fs[fmp_lower_function_with_info_def]) >>
  qpat_x_assum `no_raw_fmp_ops _` (mp_tac o REWRITE_RULE [no_raw_fmp_ops_def]) >>
  disch_then drule >> simp[is_raw_fmp_opcode_def]
QED

(* With reclamation enabled, a certified-restore delay cannot survive a
   restored jump: its ledger head would be a dead mark in the kept suffix. *)
Theorem fmp_entry_jump_frontier[local]:
  let erased = strip_dalloca_restores fn in
  let live = liveness_analyze erased in
  st.frs_can_reclaim /\ st.frs_captures = [] /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  MAP (\r. r.fr_mark) regions =
    SND (fmp_pop_at infos erased live env (pl,eidx) bi st) /\
  fmp_ledger_ok (fn_insts fn) env t lo regions /\
  fmp_stage_frontier infos fn erased env (live_vars_at live pl eidx)
    sm seed raw_base lo regions raw_fmp ==>
  fmp_frontier_rel seed raw_base lo raw_fmp
Proof
  SIMP_TAC bool_ss [LET_THM] >> strip_tac >>
  qpat_x_assum `fmp_stage_frontier _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_stage_frontier_def] >> disch_then (DISJ_CASES_THEN2 ACCEPT_TAC strip_assume_tac) >>
  `fmp_is_reclaim_point infos bi` by
    (qpat_x_assum `MEM _ [JMP; JNZ; DJMP]` mp_tac >>
     simp[fmpReclaimDefsTheory.fmp_is_reclaim_point_def] >> metis_tac[]) >>
  qpat_x_assum `MEM _ [JMP; JNZ; DJMP]` kall_tac >>
  gvs[fmpReclaimDefsTheory.fmp_pop_at_def, fmpLedgerPropsTheory.fmp_ledger_ok_def] >>
  qmatch_asmsub_abbrev_tac `_ = SND (fmp_pop_prefix is_dead _)` >>
  `~is_dead r.fr_mark` by
    metis_tac[fmpReclaimPropsTheory.fmp_pop_prefix_maximal, NOT_CONS_NIL, HD] >>
  `fmp_dalloca_query (fn_insts (strip_dalloca_restores fn)) env r.fr_mark = SOME r.fr_site` by
    (qpat_x_assum `fmp_dalloca_query (fn_insts fn) _ _ = _` mp_tac >>
     simp[fmpAliasPropsTheory.fmp_dalloca_query_exact,
          fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, EXISTS_MEM, MEM_FILTER] >>
     strip_tac >> qexists `inst` >> simp[]) >>
  gvs[Abbr `is_dead`, fmpReclaimDefsTheory.fmp_mark_dead_def]
QED

Theorem fmp_entry_erased_jump_ledger[local]:
  let erased = strip_dalloca_restores fn in
  let live = liveness_analyze erased in
  wf_function fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_reclaim_states infos erased = SOME states /\
  fmp_base_analyze (fn_insts erased) = SOME env /\
  MEM epb erased.fn_blocks /\ MEM ebb erased.fn_blocks /\
  MEM ebb.bb_label (cfg_succs_of (cfg_analyze erased) epb.bb_label) /\
  LENGTH epb.bb_instructions = SUC eidx /\
  EL eidx epb.bb_instructions = bi /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  df_at NONE states epb.bb_label eidx = SOME st /\
  fmp_ledger_ok (fn_insts fn) env t lo regions /\
  MAP (\r. r.fr_mark) regions =
    SND (fmp_pop_at infos erased live env (epb.bb_label,eidx) bi st) /\
  EVERY (\r. elo <= r.fr_lo) regions /\
  fmp_ledger_link sm eb lo regions /\
  fmp_sites_ok sm fmp0 raw0 lo raw_fmp /\
  (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==> lookup_var v t1 = lookup_var v t) ==>
  ?st' regions'.
    df_at NONE states ebb.bb_label (phi_prefix_length ebb.bb_instructions) = SOME st' /\
    fmp_ledger_ok (fn_insts fn) env t1 lo regions' /\
    MAP (\r. r.fr_mark) regions' = st'.frs_stack /\
    EVERY (\r. elo <= r.fr_lo) regions' /\
    fmp_ledger_link sm eb lo regions' /\
    regions' = TAKE (LENGTH st'.frs_stack) regions /\
    (!seed raw_base.
      fmp_stage_frontier infos fn erased env (live_vars_at live epb.bb_label eidx)
        sm seed raw_base lo regions raw_fmp ==>
      fmp_stage_frontier infos fn erased env
        (live_vars_at live ebb.bb_label (phi_prefix_length ebb.bb_instructions))
        sm seed raw_base lo regions' raw_fmp)
Proof
  SIMP_TAC bool_ss [LET_THM] >> strip_tac >>
  drule_all fmp_entry_lowered_reclaim_guard >> strip_tac >>
  drule_all (SIMP_RULE bool_ss [LET_THM] fmp_entry_erased_jump_stack) >> strip_tac >>
  `!i. MEM i (fn_insts (strip_dalloca_restores fn)) ==> MEM i (fn_insts fn)` by
    simp[fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, MEM_FILTER] >>
  `MAP (\r. r.fr_mark) regions = st'.frs_stack ++ ks` by metis_tac[] >>
  drule_all fmp_entry_jump_ledger_from_stack >> strip_tac >>
  qexists `st'` >> simp[] >>
  rpt strip_tac >>
  simp[fmp_stage_frontier_def] >> disj1_tac >>
  drule_all (SIMP_RULE bool_ss [LET_THM] fmp_entry_jump_frontier) >> simp[]
QED

Theorem fmp_entry_state_frame[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  enters_block fn s s1 ==>
  s1 = s with <|vs_vars := s1.vs_vars;
    vs_inst_idx := phi_prefix_length bb.bb_instructions|>
Proof
  simp[contextCodegenRelTheory.enters_block_def] >> rpt strip_tac >> gvs[] >>
  drule venomExecProofsTheory.eval_phis_only_updates_vs_vars >>
  disch_then (fn th => once_rewrite_tac[th]) >> simp[]
QED

Theorem fmp_entry_jump_rootless_floor:
  wf_function fn /\ all_reachable fn /\ first_block_no_preds fn /\
  fn_inst_ids_distinct fn' /\ fn.fn_fmp_signature = NONE /\
  active_inst fn bi sb /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  enters_block fn (jump_to lbl sb) s /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_stage_root infos ctx fn = SOME (entry,rp) /\
  fmp_stage_root_at infos ctx fn lbl = NONE /\
  fmp_locked_floor C' fmp0 raw0 fn sb lo [] ([] : (venom_state # num) list) floor ==>
  ?floor'.
    fmp_locked_floor C' fmp0 raw0 fn s
      (if MEM lbl (fmp_entry_after_use infos fn) then lo else fmp0) [] ([] : (venom_state # num) list) floor' /\
    (floor = NONE \/ floor' = floor) /\
    (~MEM lbl (fmp_entry_after_use infos fn) ==> floor = NONE)
Proof
  strip_tac >>
  drule_all fmp_entry_jump_phase >> strip_tac >>
  drule_all fmp_entry_jump_edge >> strip_tac >>
  `MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb)` by
    (qpat_assum `bb.bb_label = _` (SUBST1_TAC o SYM) >>
     irule bb_succs_in_cfg_succs >> fs[venomWfTheory.wf_function_def]) >>
  `MEM lbl (fmp_entry_after_use infos fn) <=>
   MEM lbl (fmp_entry_after_use infos (strip_dalloca_restores fn))` by
    (irule fmp_entry_after_use_erasure >> fs[fmp_stage_lowered_def]) >>
  qpat_assum `fmp_locked_floor _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_locked_floor_def, fmp_entry_snapshot_def]) >>
  `entry' = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `entry' = fn'` SUBST_ALL_TAC >>
  `fmp_stage_entry_phase infos' ctx' fn sb.vs_current_bb sb.vs_inst_idx =
   fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx` by
    (irule fmp_stage_entry_phase_agrees >> metis_tac[]) >>
  Cases_on `MEM lbl (fmp_entry_after_use infos fn)`
  >- (simp[] >> Cases_on `floor`
      >- (`fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx <>
             FmpBeforeUse` by metis_tac[] >>
          `fmp_stage_entry_phase infos' ctx' fn sb.vs_current_bb sb.vs_inst_idx =
             FmpPendingRoot` by
            (Cases_on `fmp_stage_entry_phase infos' ctx' fn sb.vs_current_bb sb.vs_inst_idx` >> fs[]) >>
          `MEM lbl (fmp_entry_after_use infos' fn)` by
            (`fmp_entry_touch_blocks infos fn = fmp_entry_touch_blocks infos' fn` by
               (irule fmp_stage_touch_agrees >> metis_tac[]) >>
             fs[fmp_entry_after_use_def]) >>
          qexists_tac `SOME lo` >> simp[] >>
          irule fmp_entry_pending_floor_lock >>
          qexistsl_tac [`ctx'`, `fn'`, `infos'`, `lbl`, `runner'`, `sb`] >> fs[]) >>
      rename1 `fmp_locked_floor _ _ _ _ _ _ _ _ (SOME seed)` >>
      qexists_tac `SOME seed` >> simp[] >>
      drule_all (INST_TYPE [alpha |-> ``:venom_state``] fmp_locked_floor_jump) >> simp[]) >>
  `~MEM lbl (fmp_entry_after_use infos (strip_dalloca_restores fn))` by
    metis_tac[] >>
  `fmp_stage_entry_phase infos ctx fn lbl s.vs_inst_idx = FmpBeforeUse` by
    simp[fmp_stage_entry_phase_def, fmp_entry_phase_def] >>
  `fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx <>
    FmpAfterUse` by metis_tac[fmpEntryRootPhaseTheory.fmp_entry_phase_distinct] >>
  `floor = NONE` by
    (Cases_on `fmp_stage_entry_phase infos' ctx' fn sb.vs_current_bb sb.vs_inst_idx` >> fs[]) >>
  qexists_tac `NONE` >> simp[] >>
  irule fmp_entry_jump_forget_runner >> metis_tac[]
QED

Theorem fmp_entry_empty_stack_at_phi[local]:
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  ~MEM lbl (fmp_entry_after_use infos (strip_dalloca_restores fn)) ==>
  ?env states st.
    fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
    fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
    df_at NONE states lbl
      (fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions)) = SOME st /\
    st.frs_stack = []
Proof
  strip_tac >> drule_all fmp_entry_lowered_analysis >> strip_tac >>
  drule fmpReclaimPropsTheory.fmp_reclaim_states_has_bases >> strip_tac >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  qabbrev_tac `ebb = bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  `wf_function efn` by
    simp[Abbr `efn`, fmpRestoreEraseShapeTheory.fmp_strip_wf_function] >>
  `all_reachable efn` by
    (qpat_x_assum `all_reachable fn` mp_tac >>
     simp[cfgWfTheory.all_reachable_def, fn_reachable_def, Abbr `efn`,
          fmpRestoreEraseShapeTheory.fmp_strip_entry_label,
          fmpRestoreEraseShapeTheory.fmp_strip_cfg,
          fmpRestoreEraseTheory.strip_dalloca_restores_def, MEM_MAP, PULL_EXISTS]) >>
  `lookup_block lbl efn.fn_blocks = SOME ebb` by
    simp[Abbr `efn`, Abbr `ebb`, fmpRestoreErasePlanTheory.fmp_strip_lookup_block] >>
  `MEM ebb efn.fn_blocks /\ ebb.bb_label = lbl` by
    metis_tac[lookup_block_mem, lookup_block_label] >>
  `list_prefix (\i. i.inst_opcode = PHI) bb.bb_instructions` by
    metis_tac[wf_function_def, lookup_block_mem, fmpStepChunkTheory.bb_well_formed_list] >>
  `fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions) =
   phi_prefix_length ebb.bb_instructions` by
    simp[Abbr `ebb`, fmpSourceErasedPointTheory.fmp_source_erased_phis] >>
  qexistsl [`env`, `states`] >> simp[] >>
  qpat_assum `ebb.bb_label = lbl` (once_rewrite_tac o single o SYM) >>
  irule fmp_reclaim_before_touch_stack >>
  simp[phi_prefix_length_le, phi_prefix_length_el_phi] >>
  qexistsl [`efn`, `infos`] >> simp[]
QED

Theorem fmp_entry_phi_env_erased[local]:
  wf_function fn /\ fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) lbl
    (phi_prefix_length bb.bb_instructions)) G tv s u ==>
  fmp_env_rel sm fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl
    (fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions))) G tv s u
Proof
  strip_tac >> drule_all fmp_entry_phi_live_subset >>
  simp[pred_setTheory.SUBSET_DEF, fmp_env_rel_def, MEM] >>
  qpat_x_assum `fmp_env_rel _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_env_rel_def] >> metis_tac[]
QED

Theorem fmp_entry_root_destination_frame_erased_core[local]:
  wf_function fn /\ all_reachable fn /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lbl <> (HD fn.fn_blocks).bb_label /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,phi_prefix_length bb.bb_instructions) /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  t1 = (update_var runner (n2w seed) u) with vs_inst_idx := SUC u.vs_inst_idx /\
  fmp_frame_rel FEMPTY fmp0 raw0 raw0 fmp0 lo T fn fn' PG G tn.t_var sb tb /\
  fmp_env_rel FEMPTY fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl
    (fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions))) G1 tv1 s u /\
  fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed /\
  fmp0 <= seed /\ seed <= raw0 ==>
  (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) FEMPTY fmp0 raw0 raw0 fmp0 seed F fn fn' PG G1 tv1 s t1
Proof
  Cases_on `marked` >> PURE_REWRITE_TAC [COND_CLAUSES] >>
  (strip_tac >>
  `fmp_stage_roots infos ctx fn <> [] /\ fn.fn_fmp_signature = NONE` by
    (conj_tac
     >- (strip_tac >> fs[fmp_stage_root_at_def, alistTheory.ALOOKUP_def]) >>
     Cases_on `fn.fn_fmp_signature` >>
     fs[fmp_stage_root_at_def, fmp_stage_roots_def, fmp_stage_root_def, alistTheory.ALOOKUP_def]) >>
  `~MEM lbl (fmp_entry_after_use infos (strip_dalloca_restores fn))` by
    (strip_tac >> drule_all fmp_entry_after_use_has_no_root >>
     disch_then (qspec_then `0` mp_tac) >> simp[]) >>
  drule_all fmp_entry_empty_stack_at_phi >> strip_tac >>
  `~fmp_stage_before_root infos ctx fn lbl (phi_prefix_length bb.bb_instructions)` by
    (simp[fmp_stage_before_root_def, fmp_stage_entry_phase_def, fmp_entry_phase_def] >>
     IF_CASES_TAC >> simp[]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions
    (phi_prefix_length bb.bb_instructions) = SUC (phi_prefix_length bb.bb_instructions)` by
    (drule_all fmp_entry_phi_tidx_roots >> simp[arithmeticTheory.ADD1]) >>
  `~MEM runner (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl
    (fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions)))` by
    metis_tac[fmp_stage_runner_not_live, fmp_entry_phi_live_subset, pred_setTheory.SUBSET_DEF, MEM] >>
  `fmp_env_rel FEMPTY fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl
    (fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions))) G1 tv1 s t1` by
    (qpat_x_assum `fmp_env_rel _ _ _ _ _ _ u` mp_tac >>
     simp[fmp_env_rel_def, update_var_def, FLOOKUP_UPDATE] >>
     rpt strip_tac >> Cases_on `v = runner` >> simp[]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_frame_rel_def, LET_THM]) >>
  qpat_x_assum `s = _` (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `u = _` (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  simp[fmp_frame_rel_def, fmp_frame_rel_with_marks_def] >> qexistsl [`infos`, `ctx`, `runner`] >>
  Cases_on `fmp_stage_roots infos ctx fn` >>
  fs[update_var_def, fmp_params_rel_def, fmp_frame_covers_def, fmp_ledger_link_def,
     lookup_var_def, FLOOKUP_UPDATE, FLOOKUP_EMPTY, fmp_stage_frontier_def, fmp_frontier_rel_def] >>
  qexists `seed` >> simp[])
QED

val fmp_entry_root_destination_frame_erased =
  SIMP_RULE bool_ss [COND_CLAUSES] (Q.INST [`marked` |-> `F`] fmp_entry_root_destination_frame_erased_core);
val fmp_entry_root_destination_frame_erased_marked =
  SIMP_RULE bool_ss [COND_CLAUSES] (Q.INST [`marked` |-> `T`] fmp_entry_root_destination_frame_erased_core);

Theorem fmp_entry_jump_drop_frame_erased_core[local]:
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lbl <> (HD fn.fn_blocks).bb_label /\
  fmp_stage_root_at infos ctx fn lbl = NONE /\
  ~MEM lbl (fmp_entry_after_use infos (strip_dalloca_restores fn)) /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_frame_rel FEMPTY fmp0 raw0 raw0 fmp0 lo T fn fn' PG G tn.t_var sb tb /\
  fmp_env_rel FEMPTY fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl
    (fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions))) G1 tv1 s u /\
  fmp0 <= raw0 ==>
  (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) FEMPTY fmp0 raw0 raw0 fmp0 fmp0 F fn fn' PG G1 tv1 s u
Proof
  Cases_on `marked` >> PURE_REWRITE_TAC [COND_CLAUSES] >>
  (strip_tac >> drule_all fmp_entry_empty_stack_at_phi >> strip_tac >>
  `fmp_stage_before_root infos ctx fn lbl (phi_prefix_length bb.bb_instructions)` by
    simp[fmp_stage_before_root_def, fmp_stage_entry_phase_def, fmp_entry_phase_def] >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions
    (phi_prefix_length bb.bb_instructions) = phi_prefix_length bb.bb_instructions` by
    (drule_all fmp_entry_phi_tidx_roots >>
     disch_then (qspecl_then [`infos`,`ctx`] mp_tac) >> simp[]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_frame_rel_def, LET_THM]) >>
  qpat_x_assum `s = _` (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `u = _` (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  simp[fmp_frame_rel_def, fmp_frame_rel_with_marks_def] >> qexistsl [`infos`,`ctx`,`runner`] >>
  Cases_on `fmp_stage_roots infos ctx fn` >>
  fs[fmp_frontier_rel_def, fmp_params_rel_def, fmp_frame_covers_def, FLOOKUP_EMPTY])
QED

val fmp_entry_jump_drop_frame_erased =
  SIMP_RULE bool_ss [COND_CLAUSES] (Q.INST [`marked` |-> `F`] fmp_entry_jump_drop_frame_erased_core);

Theorem fmp_entry_root_destination_frame:
  wf_function fn /\ all_reachable fn /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lbl <> (HD fn.fn_blocks).bb_label /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,phi_prefix_length bb.bb_instructions) /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  t1 = (update_var runner (n2w seed) u) with vs_inst_idx := SUC u.vs_inst_idx /\
  fmp_frame_rel FEMPTY fmp0 raw0 raw0 fmp0 lo T fn fn' PG G tn.t_var sb tb /\
  fmp_env_rel FEMPTY fn (live_vars_at (liveness_analyze fn) lbl
    (phi_prefix_length bb.bb_instructions)) G1 tv1 s u /\
  fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed /\
  fmp0 <= seed /\ seed <= raw0 ==>
  fmp_frame_rel FEMPTY fmp0 raw0 raw0 fmp0 seed F fn fn' PG G1 tv1 s t1
Proof
  strip_tac >> drule_all fmp_entry_phi_env_erased >> strip_tac >>
  drule_all fmp_entry_root_destination_frame_erased >> simp[]
QED

Theorem fmp_entry_jump_drop_frame:
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lbl <> (HD fn.fn_blocks).bb_label /\
  fmp_stage_root_at infos ctx fn lbl = NONE /\
  ~MEM lbl (fmp_entry_after_use infos fn) /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_frame_rel FEMPTY fmp0 raw0 raw0 fmp0 lo T fn fn' PG G tn.t_var sb tb /\
  fmp_env_rel FEMPTY fn (live_vars_at (liveness_analyze fn) lbl
    (phi_prefix_length bb.bb_instructions)) G1 tv1 s u /\
  fmp0 <= raw0 ==>
  fmp_frame_rel FEMPTY fmp0 raw0 raw0 fmp0 fmp0 F fn fn' PG G1 tv1 s u
Proof
  strip_tac >> drule_all fmp_entry_phi_env_erased >> strip_tac >>
  `~MEM lbl (fmp_entry_after_use infos (strip_dalloca_restores fn))` by
    (`erase_dalloca_restores infos fn = strip_dalloca_restores fn` by
       fs[fmp_stage_lowered_def] >>
     drule_all fmp_entry_after_use_erasure >> disch_then (qspec_then `lbl` mp_tac) >> simp[]) >>
  drule_all fmp_entry_jump_drop_frame_erased >> simp[]
QED

Triviality fmp_entry_jump_root_unlocked:
  fmp_locked_floor C' fmp0 raw0 fn sb lo [] [] floor /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn_is_context_entry ctx fn /\
  wf_function fn /\ all_reachable fn /\ fn_inst_ids_distinct fn' /\
  fn.fn_fmp_signature = NONE /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  IS_SOME (fmp_stage_root_at infos ctx fn lbl) ==>
  floor = NONE
Proof
  simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >> strip_tac >>
  Cases_on `fmp_stage_entry_phase infos' ctx' fn sb.vs_current_bb sb.vs_inst_idx` >>
  fs[] >>
  drule_all fmp_entry_lock_successor >> strip_tac >>
  `fmp_stage_roots infos ctx fn = fmp_stage_roots infos' ctx' fn` by
    metis_tac[fmp_stage_entry_roots_agree] >>
  fs[fmp_stage_root_at_def]
QED

Theorem fmp_entry_jump_reinitialize_layout_erased_core[local]:
  raw0 = w2n (fmp : bytes32) /\ wf_function fn' /\
  (!l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom) /\
  initial_fmp_value fmp0 eom <= w2n fmp /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_stage_root infos ctx fn = SOME (entry,rp) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lbl <> (HD fn.fn_blocks).bb_label /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,phi_prefix_length bb.bb_instructions) /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl
    (fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions))) (entry_prov fn (jump_to lbl sb) G)
    (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T [] PG G tn fn sb lo tb [] ==>
  ?t1 next_lo. (!kf. fmp_target_run kf C' fn.fn_name u 1 t1) /\
    (?bt. lookup_block lbl fn'.fn_blocks = SOME bt /\
          u.vs_inst_idx + 1 < LENGTH bt.bb_instructions /\
          ?id bound. get_instruction bt u.vs_inst_idx =
            SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    (if marked then fmp_stage_rel_with_marks else fmp_stage_rel) D C' sm fmp0 raw0 eom F [] PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s next_lo t1 []
Proof
  Cases_on `marked` >> PURE_REWRITE_TAC [COND_CLAUSES] >>
  (strip_tac >>
  `fn_inst_ids_distinct fn'` by fs[venomWfTheory.wf_function_def] >>
  `entry = (HD fn.fn_blocks).bb_label` by metis_tac[fmp_entry_root_label] >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_stage_rel_def, fmp_frame_base_def, fmp_frame_lo_def] >>
  strip_tac >>
  `IS_SOME (fmp_stage_root_at infos ctx fn lbl)` by simp[] >>
  drule_all fmp_entry_jump_root_unlocked >> strip_tac >>
  fs[fmp_memory_ceiling_def] >>
  `s.vs_current_bb = lbl /\ u.vs_current_bb = lbl /\
    s.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
    u.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
    w2n u.vs_initial_fmp = fmp0 /\ w2n fmp <= w2n s.vs_fmp` by
    (qpat_assum `s = _` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `u = _` (fn th => once_rewrite_tac[th]) >>
     fs[jump_to_def, fmp_frame_rel_def]) >>
  `fmp_stage_root_at infos ctx fn lbl = SOME (lbl,s.vs_inst_idx) /\
    lbl <> entry /\ s.vs_inst_idx = u.vs_inst_idx` by fs[] >>
  drule_all (Q.INST [`fmp0` |-> `fmp0`, `raw` |-> `fmp`, `t` |-> `u`]
    (INST_TYPE [alpha |-> ``:venom_state``] fmp_run_entry_jump_root)) >> strip_tac >>
  qpat_x_assum `sm = FEMPTY` SUBST_ALL_TAC >>
  drule_all fmp_entry_root_destination_frame_erased >> strip_tac >>
  drule_all fmp_entry_root_destination_frame_erased_marked >> strip_tac >>
  qexistsl_tac [`t1`, `seed`] >> simp[] >>
  conj_tac
  >- (qpat_assum `fmp_entry_floor_witness _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [fmp_entry_floor_witness_def]) >>
      `rl = lbl` by fs[] >>
      qpat_x_assum `rl = lbl` SUBST_ALL_TAC >>
      `ri = u.vs_inst_idx` by metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
      qpat_x_assum `ri = u.vs_inst_idx` SUBST_ALL_TAC >>
      `bb_well_formed bb'` by
        metis_tac[venomWfTheory.wf_function_def, lookup_block_MEM] >>
      qpat_x_assum `get_instruction bb' u.vs_inst_idx = _`
        (strip_assume_tac o SRULE [get_instruction_def, AllCaseEqs()]) >>
      qexists_tac `bb'` >> simp[] >> conj_tac
      >- (CCONTR_TAC >> `u.vs_inst_idx = PRE (LENGTH bb'.bb_instructions)` by decide_tac >>
          gvs[venomWfTheory.bb_well_formed_def, LAST_EL, mk_inst_def, is_terminator_def]) >>
      metis_tac[get_instruction_def]) >>
  simp[fmp_stage_rel_def, fmp_stage_rel_with_marks_def, fmp_frame_base_def,
       fmp_frame_lo_def, fmp_saved_rel_def, fmp_saved_rel_with_marks_def,
       fmp_sites_ok_def] >>
  qpat_assum `s = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality, jump_to_def]) >>
  qpat_assum `u = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality, jump_to_def]) >>
  gvs[update_var_def, jump_to_def, entry_taint_vars_def, ld_shared_agree_def] >>
  qexists_tac `floor'` >> simp[] >>
  Cases_on `floor'` >>
  gvs[fmp_memory_ceiling_def, ld_memory_agree_def] >>
  fs[pairTheory.FORALL_PROD, FLOOKUP_fmp_ld_sites, FLOOKUP_EMPTY])
QED

val fmp_entry_jump_reinitialize_layout_erased =
  SIMP_RULE bool_ss [COND_CLAUSES] (Q.INST [`marked` |-> `F`] fmp_entry_jump_reinitialize_layout_erased_core);

Theorem fmp_entry_jump_reinitialize_layout:
  raw0 = w2n (fmp : bytes32) /\ wf_function fn' /\
  (!l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom) /\
  initial_fmp_value fmp0 eom <= w2n fmp /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_stage_root infos ctx fn = SOME (entry,rp) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lbl <> (HD fn.fn_blocks).bb_label /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,phi_prefix_length bb.bb_instructions) /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) lbl
    (phi_prefix_length bb.bb_instructions)) (entry_prov fn (jump_to lbl sb) G)
    (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T [] PG G tn fn sb lo tb [] ==>
  ?t1 next_lo. (!kf. fmp_target_run kf C' fn.fn_name u 1 t1) /\
    (?bt. lookup_block lbl fn'.fn_blocks = SOME bt /\
          u.vs_inst_idx + 1 < LENGTH bt.bb_instructions /\
          ?id bound. get_instruction bt u.vs_inst_idx =
            SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F [] PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s next_lo t1 []
Proof
  strip_tac >> drule_all fmp_entry_phi_env_erased >> strip_tac >>
  drule_all fmp_entry_jump_reinitialize_layout_erased >> simp[]
QED

Theorem fmp_entry_jump_reinitialize:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  C.ctx_entry = SOME fn.fn_name /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_stage_root infos ctx fn = SOME (entry,rp) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lbl <> (HD fn.fn_blocks).bb_label /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,phi_prefix_length bb.bb_instructions) /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) lbl
    (phi_prefix_length bb.bb_instructions)) (entry_prov fn (jump_to lbl sb) G)
    (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T [] PG G tn fn sb lo tb [] ==>
  ?t1 next_lo. (!kf. fmp_target_run kf C' fn.fn_name u 1 t1) /\
    (?bt. lookup_block lbl fn'.fn_blocks = SOME bt /\
          u.vs_inst_idx + 1 < LENGTH bt.bb_instructions) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F [] PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s next_lo t1 []
Proof
  strip_tac >>
  `wf_function fn'` by metis_tac[fmp_call_target_wf] >>
  `max_live_eom C' = max_live_eom C` by
    (qpat_assum `fmp_stage_ctx _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_ctx_def]) >>
     irule ctx_pass_stage_max_live_eom >> goal_assum (drule_at Any) >>
     simp[fn_pass_static_layout_effect_def, fn_pass_tag_def]) >>
  `(!l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom) /\
    initial_fmp_value fmp0 eom <= w2n fmp` by
    (gvs[fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def, fmp_variant_room_def] >>
     metis_tac[]) >>
  drule_all fmp_entry_jump_reinitialize_layout >> metis_tac[]
QED

Theorem fmp_entry_lowered_inst_wf[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\ fmp_stage_roots infos ctx fn <> [] ==>
  fn_inst_wf fn
Proof
  strip_tac >>
  `fn.fn_fmp_signature = NONE` by
    (Cases_on `fn.fn_fmp_signature` >> fs[fmp_stage_roots_def, fmp_stage_root_def]) >>
  qpat_x_assum `fmp_stage_lowered _ _ _ _ _` (strip_assume_tac o SRULE [fmp_stage_lowered_def, LET_THM]) >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  `efn.fn_fmp_signature = NONE` by simp[Abbr `efn`, fmpRestoreEraseTheory.strip_dalloca_restores_def] >>
  `fn_inst_wf efn` by
    (CCONTR_TAC >> fs[fmp_lower_function_with_info_def, fmpReclaimDefsTheory.analyze_fmp_reclaims_def, AllCaseEqs()]) >>
  simp[fn_inst_wf_def] >> rpt strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[fn_insts_def, fn_insts_blocks_MEM] >>
  Cases_on `inst.inst_opcode = SETFMP`
  >- (fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
      first_x_assum drule >>
      simp[inst_wf_def, fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
      strip_tac >> Cases_on `inst.inst_operands` >> fs[] >>
      Cases_on `h` >> fs[] >> Cases_on `t` >> fs[]) >>
  `MEM inst (fn_insts efn)` by
    simp[Abbr `efn`, fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, MEM_FILTER] >>
  fs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]
QED

(* Reclaim population fills point states for every block, but it does not
   change the boundary map produced by the reachable-block worklist. *)
Theorem fmp_entry_unreachable_boundary[local]:
  fmp_reclaim_states infos fn = SOME states /\
  ~MEM lbl (cfg_analyze fn).cfg_dfs_pre ==>
  df_boundary NONE states lbl = NONE
Proof
  strip_tac >>
  `?env. fmp_reclaim_analyze_fuel (fmp_reclaim_fuel fn) infos fn
    (liveness_analyze fn) env = SOME states` by
    (fs[fmpReclaimDefsTheory.fmp_reclaim_states_def, AllCaseEqs()] >> metis_tac[]) >>
  pop_assum mp_tac >> simp[fmpReclaimDefsTheory.fmp_reclaim_analyze_fuel_def] >>
  Cases_on `entry_block fn` >> simp[] >> disch_then (SUBST1_TAC o SYM) >>
  simp[dfAnalyzeDefsTheory.df_boundary_def, fmp_populate_boundary] >>
  qmatch_goalsub_abbrev_tac `wl_iterate_fuel fuel ch proc dep wl init` >>
  qabbrev_tac `Q = \p : string list # fmp_reclaim_state option df_state.
    EVERY (\l. MEM l (cfg_analyze fn).cfg_dfs_pre) (FST p) /\
    df_boundary NONE (SND p) lbl = NONE` >>
  `Q (wl_iterate_fuel fuel ch proc dep wl init)` suffices_by
    simp[Abbr `Q`, dfAnalyzeDefsTheory.df_boundary_def] >>
  irule livenessWorklistProofsTheory.wl_iterate_fuel_invariant >> simp[] >>
  conj_tac
  >- (simp[Abbr `Q`, Abbr `wl`, Abbr `init`, EVERY_MEM, dfAnalyzeDefsTheory.init_df_state_def] >>
      Cases_on `FLOOKUP (FOLDL (\m l. m |+ (l,NONE : fmp_reclaim_state option))
                  FEMPTY (MAP (\b. b.bb_label) fn.fn_blocks)) lbl` >>
      fs[dfAnalyzeDefsTheory.df_boundary_def] >> metis_tac[dfAnalyzeProofsTheory.foldl_fempty_val]) >>
  simp[Abbr `Q`, pairTheory.FORALL_PROD] >>
  map_every qx_gen_tac [`work`, `st`] >> Cases_on `work` >> simp[] >>
  strip_tac >>
  `h <> lbl` by metis_tac[] >>
  `df_boundary NONE (proc h st) lbl = NONE` by
    (simp[Abbr `proc`, fmpReclaimDefsTheory.fmp_process_block_def, COND_RAND, COND_RATOR] >>
     fs[dfAnalyzeDefsTheory.df_boundary_def, FLOOKUP_UPDATE]) >>
  simp[worklistDefsTheory.wl_step_def, Abbr `dep`, Abbr `wl`, COND_RAND, COND_RATOR,
       EVERY_APPEND] >>
  metis_tac[cfg_dfs_pre_succs_closed]
QED

Theorem fmp_entry_reclaim_last_reachable[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\ LENGTH bb.bb_instructions = SUC k /\
  fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\
  df_at NONE states bb.bb_label k = SOME st ==>
  MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by fs[wf_function_def, fn_labels_def] >>
  `k < LENGTH bb.bb_instructions` by simp[] >>
  `?exit_st. df_at NONE states bb.bb_label (LENGTH bb.bb_instructions) = SOME exit_st` by
    (drule_all fmp_reclaim_states_df_at_suc >>
     simp[fmpReclaimDefsTheory.fmp_transfer_def, fmpReclaimDefsTheory.fmp_reclaim_step_def] >>
     pairarg_tac >> simp[] >> metis_tac[]) >>
  `?entry. entry_block fn = SOME entry` by
    (drule fmp_reclaim_states_populate >> metis_tac[]) >>
  drule_all fmp_reclaim_states_df_at_exit >> strip_tac >>
  drule_all fmp_reclaim_states_stable >> strip_tac >>
  qpat_x_assum `df_at NONE states bb.bb_label (LENGTH _) = FST _`
    (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  drule_all fmp_process_block_stable >> strip_tac >>
  metis_tac[fmp_entry_unreachable_boundary, optionTheory.NOT_SOME_NONE]
QED

Theorem fmp_entry_source_phi_lookup[local]:
  enters_block fn (jump_to lbl sb) s /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==> ~MEM v i.inst_outputs) ==>
  lookup_var v s = lookup_var v sb
Proof
  simp[contextCodegenRelTheory.enters_block_def, lookup_var_def, jump_to_def] >>
  rpt strip_tac >> gvs[] >>
  `!idx. idx < phi_prefix_length bb.bb_instructions ==>
     ~MEM v (EL idx bb.bb_instructions).inst_outputs` by
    (gen_tac >> strip_tac >> first_x_assum irule >>
     metis_tac[phi_prefix_length_el_phi, phi_prefix_length_le, EL_MEM, LESS_LESS_EQ_TRANS]) >>
  mp_tac (Q.SPECL [`jump_to lbl sb`, `bb.bb_instructions`, `v`] eval_phis_flookup_idx) >>
  simp[jump_to_def]
QED

(* The source and target both enter immediately after their PHIs. The
   source points are raw, but the analysis handoff uses the erased edge. *)
Theorem fmp_entry_jump_frame_erased_core[local]:
  wf_function fn /\ ssa_form fn /\
  lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  LENGTH pb.bb_instructions = SUC sb.vs_inst_idx /\
  MEM (EL sb.vs_inst_idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl
    (fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions)))
    (entry_prov fn (jump_to lbl sb) G) (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u /\
  (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
     ~MEM v i.inst_outputs) ==> lookup_var v u = lookup_var v tb) /\
  (marked ==> !v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
     ~MEM v i.inst_outputs) ==> lookup_var v s = lookup_var v sb) /\
  fmp_sites_ok sm fmp0 raw0 lo sb.vs_fmp /\
  (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var sb tb /\
  (!infos ctx runner. fmp_stage_lowered infos ctx runner fn fn' ==>
    fmp_stage_root_at infos ctx fn lbl = NONE /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions
      (phi_prefix_length bb.bb_instructions) = phi_prefix_length bb.bb_instructions /\
    (fmp_stage_roots infos ctx fn <> [] ==>
      (fmp_stage_before_root infos ctx fn sb.vs_current_bb sb.vs_inst_idx <=>
       fmp_stage_before_root infos ctx fn lbl (phi_prefix_length bb.bb_instructions)))) /\
  (!infos ctx runner states env st.
    fmp_stage_lowered infos ctx runner fn fn' /\ fmp_stage_roots infos ctx fn <> [] /\
    fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
    fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
    df_at NONE states sb.vs_current_bb (fmp_erased_index pb.bb_instructions sb.vs_inst_idx) = SOME st /\
    fmp_frame_covers sm env eb lo (DRESTRICT G (set (live_vars_at
      (liveness_analyze (strip_dalloca_restores fn)) sb.vs_current_bb
      (fmp_erased_index pb.bb_instructions sb.vs_inst_idx)))) ==>
    fmp_frame_covers sm env eb lo (DRESTRICT (entry_prov fn (jump_to lbl sb) G)
      (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl
        (fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions)))))) ==>
  (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) sm fmp0 raw0 eb elo lo F fn fn' PG
    (entry_prov fn (jump_to lbl sb) G) (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u
Proof
  Cases_on `marked` >> PURE_REWRITE_TAC [COND_CLAUSES] >>
  (strip_tac >>
  qpat_assum `lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb` (fn th =>
    FIRST [qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
             (strip_assume_tac o SRULE [fmp_frame_rel_def, LET_THM, th]),
           qpat_x_assum `fmp_frame_rel_with_marks _ _ _ _ _ _ _ _ _ _ _ _ _ _`
             (strip_assume_tac o SRULE [fmp_frame_rel_with_marks_def, LET_THM, th])]) >>
  qpat_x_assum `!ii cc rr. fmp_stage_lowered ii cc rr fn fn' ==> _` drule >> strip_tac >>
  qpat_x_assum `s = _` (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `u = _` (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  `fmp_params_rel sm PG s u` by fs[fmp_params_rel_def] >>
  simp[fmp_frame_rel_def, fmp_frame_rel_with_marks_def] >> qexistsl [`infos`, `ctx`, `runner`] >> simp[] >>
  conj_tac >- (rpt strip_tac >> first_x_assum irule >> metis_tac[]) >>
  conj_tac >- (rpt gen_tac >> strip_tac >> first_x_assum drule >> simp[]) >>
  Cases_on `fmp_stage_roots infos ctx fn` >> simp[] >>
  qpat_x_assum `case _ of [] => _ | _ => _` (strip_assume_tac o SRULE []) >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_mem] >>
  drule_all fmp_entry_erased_jump_points >> strip_tac >>
  `LENGTH epb.bb_instructions = SUC (fmp_erased_index pb.bb_instructions sb.vs_inst_idx)` by
    (Cases_on `epb.bb_instructions` >> fs[]) >>
  `(EL sb.vs_inst_idx pb.bb_instructions).inst_opcode <> SETFMP` by fs[] >>
  `fmp_stage_roots infos ctx fn <> []` by simp[] >>
  qpat_x_assum `!infos ctx runner states env st. _` drule_all >> strip_tac >>
  `MEM ebb.bb_label (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) epb.bb_label) /\
   df_at NONE states epb.bb_label (fmp_erased_index pb.bb_instructions sb.vs_inst_idx) = SOME st /\
   EL (fmp_erased_index pb.bb_instructions sb.vs_inst_idx) epb.bb_instructions =
   EL sb.vs_inst_idx pb.bb_instructions` by
    (qpat_assum `epb.bb_label = _` (SUBST1_TAC) >>
     qpat_assum `ebb.bb_label = _` (SUBST1_TAC) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `fmp_erased_index pb.bb_instructions _ = _` SUBST1_TAC >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `h::t <> [] ==> _`
    (PURE_REWRITE_TAC o single o SYM o SRULE []) >>
  qpat_x_assum `if fmp_stage_before_root _ _ _ _ _ then _ else _` mp_tac >>
  qpat_assum `(EL sb.vs_inst_idx pb.bb_instructions).inst_opcode <> SETFMP`
    (fn th => PURE_REWRITE_TAC [EQT_INTRO th, COND_CLAUSES]) >>
  Cases_on `fmp_stage_before_root infos ctx fn sb.vs_current_bb sb.vs_inst_idx` >>
  pop_assum (PURE_REWRITE_TAC o (fn th => [th, COND_CLAUSES])) >> strip_tac
  >- (drule_all (SIMP_RULE bool_ss [LET_THM] fmp_entry_erased_jump_stack) >> strip_tac >>
      `st'.frs_stack = []` by metis_tac[APPEND_eq_NIL] >>
      qexistsl [`env`, `states`, `st'`] >> simp[] >>
      qpat_assum `ebb.bb_label = _` (fn hl =>
        qpat_assum `phi_prefix_length ebb.bb_instructions = _` (fn hp =>
          qpat_assum `df_at NONE states ebb.bb_label _ = SOME st'`
            (ACCEPT_TAC o PURE_REWRITE_RULE [hl, hp])))) >>
  `lookup_var runner u = SOME (n2w lo)` by
    (qpat_assum `lookup_var runner tb = _` (SUBST1_TAC o SYM) >>
     qpat_assum `!v. _ ==> lookup_var v u = _` irule >> rpt strip_tac >>
     drule fmp_stage_runner_fresh >> simp[fn_ir_vars_member] >>
     metis_tac[fn_insts_blocks_MEM]) >>
  `MAP (\r. r.fr_mark) regions =
   SND (fmp_pop_at infos (strip_dalloca_restores fn)
       (liveness_analyze (strip_dalloca_restores fn)) env
       (epb.bb_label,fmp_erased_index pb.bb_instructions sb.vs_inst_idx)
       (EL sb.vs_inst_idx pb.bb_instructions) st)` by
    (qpat_assum `epb.bb_label = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  drule_all (SIMP_RULE bool_ss [LET_THM] fmp_entry_erased_jump_ledger) >> strip_tac >>
  qpat_assum `ebb.bb_label = _` (fn hl =>
    qpat_assum `phi_prefix_length ebb.bb_instructions = _` (fn hp =>
    qpat_assum `epb.bb_label = _` (fn hs =>
      RULE_ASSUM_TAC (PURE_REWRITE_RULE [hl, hp, hs])))) >>
  `(!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
     ~MEM v i.inst_outputs) ==> lookup_var v s = lookup_var v sb) ==>
   !seed base. fmp_ledger_source_marks seed base sb regions ==>
     fmp_ledger_source_marks seed base s (TAKE (LENGTH st'.frs_stack) regions)` by
    (rpt strip_tac >> irule fmp_ledger_source_marks_frame >>
     qexistsl [`regions`, `sb`] >> simp[] >>
     rpt strip_tac >- metis_tac[rich_listTheory.MEM_TAKE] >>
     first_x_assum irule >> rpt strip_tac >>
     `MEM r.fr_mark st'.frs_stack` by metis_tac[MEM_MAP] >>
     `!i. MEM i (fn_insts (strip_dalloca_restores fn)) ==> MEM i (fn_insts fn)` by
       simp[fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, MEM_FILTER] >>
     drule_all fmp_entry_stack_not_phi_output >> simp[]) >>
  qexistsl [`env`, `states`, `st'`] >> simp[] >>
  qexists `TAKE (LENGTH st'.frs_stack) regions` >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_x_assum `if fn_is_context_entry _ _ then _ else _` mp_tac >>
  Cases_on `fn_is_context_entry ctx fn` >>
  pop_assum (PURE_REWRITE_TAC o (fn th => [th, COND_CLAUSES])) >> strip_tac
  >- (qexists `seed` >> conj_tac
      >- (irule fmp_entry_floor_successor >> conj_tac >- first_assum ACCEPT_TAC >>
          qexists `sb.vs_current_bb` >> simp[]) >>
      conj_tac
      >- (qpat_x_assum `!seed raw_base. fmp_stage_frontier _ _ _ _ _ _ _ _ _ _ _ ==> _`
            irule >> first_assum ACCEPT_TAC) >>
      `EVERY (\r. seed <= r.fr_lo) (TAKE (LENGTH st'.frs_stack) regions)` by
        (irule rich_listTheory.EVERY_TAKE >> first_assum ACCEPT_TAC) >>
      simp[] >> metis_tac[]) >>
  `fmp_stage_frontier infos fn (strip_dalloca_restores fn) env
    (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl
      (phi_prefix_length bb.bb_instructions))
    sm elo eb lo (TAKE (LENGTH st'.frs_stack) regions) sb.vs_fmp` by
    (qpat_x_assum `!seed raw_base. fmp_stage_frontier _ _ _ _ _ _ _ _ _ _ _ ==> _` irule >>
     first_assum ACCEPT_TAC) >>
  simp[] >> metis_tac[])
QED

val fmp_entry_jump_frame_erased =
  SIMP_RULE bool_ss [COND_CLAUSES] (Q.INST [`marked` |-> `F`] fmp_entry_jump_frame_erased_core);

Theorem fmp_entry_frame_from_geometry:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  fn.fn_fmp_signature = NONE /\
  lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  MEM pb fn.fn_blocks /\ MEM bb fn.fn_blocks /\
  LENGTH pb.bb_instructions = SUC sb.vs_inst_idx /\
  MEM (EL sb.vs_inst_idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  MEM sb.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  (!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions) /\
  phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions /\
  (!infos ctx runner. fmp_stage_lowered infos ctx runner fn fn' ==>
    (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
      lbl <> rl /\ (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\
      (!i. MEM i (fn_insts fn) ==> ~MEM runner i.inst_outputs)) /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn)
      (fmp_stage_root_at infos ctx fn lbl)
      lbl bb.bb_instructions (phi_prefix_length bb.bb_instructions) =
        phi_prefix_length bb.bb_instructions /\
    (fmp_stage_roots infos ctx fn <> [] ==>
      (fmp_stage_before_root infos ctx fn sb.vs_current_bb sb.vs_inst_idx <=>
       fmp_stage_before_root infos ctx fn lbl
         (phi_prefix_length bb.bb_instructions)))) /\
  fmp_sites_ok sm fmp0 raw0 lo sb.vs_fmp /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var sb tb /\
  enters_block fn (jump_to lbl sb) s1 ==>
  ?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn).t_var s1 t1
Proof
  strip_tac >>
  qpat_assum `lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb`
    (fn th => qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o SRULE [fmp_frame_rel_def, LET_THM, th])) >>
  drule_all fmp_entry_lowered_analysis >> strip_tac >>
  drule_all fmp_entry_erased_jump_points >> strip_tac >>
  rpt (qpat_x_assum `MEM _ (cfg_analyze fn).cfg_dfs_pre ==> _` (fn th =>
    drule th >> strip_tac)) >>
  drule_all fmp_entry_jump_phis_erased >> strip_tac >>
  `s1 = (jump_to lbl sb) with <|vs_vars := s1.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|>` by
    (irule fmp_entry_state_frame >> qexists `fn` >> simp[jump_to_def]) >>
  `!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
         ~MEM v i.inst_outputs) ==> lookup_var v t1 = lookup_var v tb` by
    (qpat_assum `!v. _ ==> FLOOKUP _ _ = _` mp_tac >> simp[lookup_var_def, jump_to_def]) >>
  qexists `t1` >> simp[] >>
  qpat_x_assum `sb.vs_current_bb = tb.vs_current_bb` kall_tac >>
  qpat_x_assum `epb.bb_instructions = FILTER _ _` kall_tac >>
  qpat_x_assum `ebb.bb_instructions = FILTER _ _` kall_tac >>
  qpat_assum `MEM _ [JMP; JNZ; DJMP]` (assume_tac o SRULE []) >>
  irule fmp_entry_jump_frame_erased >> simp[] >> qexists `tb` >> simp[] >>
  reverse conj_tac
  >- (map_every qx_gen_tac [`infos1`, `ctx1`, `runner1`] >> strip_tac >>
      qpat_assum `!infos ctx runner. _`
        (qspecl_then [`infos1`, `ctx1`, `runner1`] mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
      `fmp_stage_root_at infos1 ctx1 fn lbl = NONE` suffices_by (fs[] >> (metisTools.METIS_TAC [])) >>
      Cases_on `fmp_stage_root infos1 ctx1 fn`
      >- simp[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
      rename1 `fmp_stage_root _ _ _ = SOME root` >> PairCases_on `root` >>
      `lbl <> (HD fn.fn_blocks).bb_label` by
        metis_tac[fmp_entry_root_label] >>
      drule_all (Q.INST [`lbl` |-> `lbl`, `bb` |-> `bb`] fmp_entry_phi_tidx_roots) >>
      disch_then (qspecl_then [`infos1`, `ctx1`] mp_tac) >>
      Cases_on `fmp_stage_root_at infos1 ctx1 fn lbl` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  irule fmp_entry_restricted_cover_jump >> simp[] >>
  goal_assum (drule_at Any)
QED

Theorem fmp_entry_stage_from_geometry:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 /\
  lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  MEM pb fn.fn_blocks /\ MEM bb fn.fn_blocks /\
  LENGTH pb.bb_instructions = SUC sb.vs_inst_idx /\
  EL sb.vs_inst_idx pb.bb_instructions = bi /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) pb.bb_label) /\
  MEM pb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  (!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions) /\
  phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions /\
  (!infos ctx runner. fmp_stage_lowered infos ctx runner fn fn' ==>
    (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==> lbl <> rl) /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      lbl bb.bb_instructions (phi_prefix_length bb.bb_instructions) =
      phi_prefix_length bb.bb_instructions /\
    fmp_stage_root_at infos ctx fn lbl = NONE /\
    (fmp_stage_before_root infos ctx fn sb.vs_current_bb sb.vs_inst_idx <=>
     fmp_stage_before_root infos ctx fn lbl
       (phi_prefix_length bb.bb_instructions))) ==>
  ?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 lo t1 ts
Proof
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_def] >>
  qpat_x_assum `fmp0 = _` kall_tac >> qpat_x_assum `raw0 = _` kall_tac >>
  `pb.bb_label = sb.vs_current_bb` by metis_tac[lookup_block_label] >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  rename1 `fmp_frame_rel _ _ _ _ _ _ T fn fn_target PG G tn.t_var sb tb` >>
  `fn_target = fn'` by metis_tac[SOME_11] >>
  qpat_x_assum `fn_target = fn'` SUBST_ALL_TAC >>
  `?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
      (fmp_frame_lo fmp0 ts) lo F fn fn' PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn).t_var s1 t1` by
    (qpat_assum `MEM bi.inst_opcode [JMP; JNZ; DJMP]` (assume_tac o SRULE []) >>
     irule fmp_entry_frame_from_geometry >> simp[] >>
     rpt gen_tac >> disch_tac >>
     qpat_assum `!infos ctx runner. _` drule >> strip_tac >>
     `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions
        (phi_prefix_length bb.bb_instructions) = phi_prefix_length bb.bb_instructions` by
       (qpat_x_assum `fmp_stage_tidx _ _ _ _ _ = _` mp_tac >>
        Cases_on `fmp_stage_root infos ctx fn` >> simp[] >>
        rename1 `fmp_stage_root _ _ _ = SOME root` >> PairCases_on `root` >>
        `lbl <> root0` by metis_tac[] >> simp[fmp_stage_tidx_def]) >>
     simp[] >> rpt gen_tac >> disch_tac >>
     drule_all fmp_stage_witness_pin >> strip_tac >>
     simp[o1_fn_shape_def] >> metis_tac[o1_fn_shape_def]) >>
  `s1 = (jump_to lbl sb) with <|vs_vars := s1.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|>` by
    (irule fmp_entry_state_frame >> qexists `fn` >> simp[jump_to_def]) >>
  `t1 = (jump_to lbl tb) with <|vs_vars := t1.vs_vars;
      vs_inst_idx := phi_prefix_length bb'.bb_instructions|>` by
    (irule fmp_entry_state_frame >> qexists `fn'` >> simp[jump_to_def]) >>
  qpat_x_assum `s1 = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `t1 = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  (* A saved entry snapshot is unchanged. For the active entry, use the
     floor witness's own lowering to compare the phases across the edge. *)
  `?next_floor. fmp_locked_floor C' fmp0 raw0 fn s1 lo stk ts next_floor /\
     (next_floor <> floor ==> floor = NONE)` by
    (Cases_on `stk`
     >- (`ts = []` by (Cases_on `ts` >> fs[fmp_saved_rel_def]) >>
         qpat_x_assum `ts = []` SUBST_ALL_TAC >>
         qpat_x_assum `fmp_locked_floor _ _ _ _ sb _ _ _ _` mp_tac >>
         simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >> strip_tac >>
         qpat_assum `!infos ctx runner. _` drule >> strip_tac >>
         `fmp_stage_entry_phase infos ctx fn lbl (phi_prefix_length bb.bb_instructions) <>
           FmpPendingRoot` by
           (simp[fmp_stage_entry_phase_def, fmp_entry_phase_def] >> IF_CASES_TAC >> simp[]) >>
         `fmp_stage_entry_phase infos ctx fn lbl (phi_prefix_length bb.bb_instructions) =
          if fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx = FmpBeforeUse
          then FmpBeforeUse else FmpAfterUse` by
           (qpat_x_assum `fmp_stage_entry_phase _ _ _ _ _ <> FmpPendingRoot` mp_tac >>
            qpat_x_assum `fmp_stage_before_root _ _ _ _ _ <=> _`
              (mp_tac o SRULE [fmp_stage_before_root_def]) >>
            Cases_on `fmp_stage_entry_phase infos ctx fn lbl (phi_prefix_length bb.bb_instructions)` >>
            simp[]) >>
         Cases_on `fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx` >>
         qpat_x_assum `case _ of FmpBeforeUse => _ | FmpPendingRoot => _ | FmpAfterUse => _`
           (strip_assume_tac o SRULE [])
         >- (qexists `floor` >> simp[] >> qexistsl [`infos`, `ctx`, `runner`] >> simp[])
         >- (qexists `SOME lo` >> simp[] >>
             qexistsl [`infos`, `ctx`, `runner`] >> simp[] >>
             conj_tac >- (irule fmp_entry_floor_successor >> simp[] >>
                          qexists `sb.vs_current_bb` >> simp[]) >>
             fs[fmp_frontier_rel_def]) >>
         qexists `floor` >> simp[] >> qexistsl [`infos`, `ctx`, `runner`] >>
         simp[] >> irule fmp_entry_floor_successor >> simp[] >>
         qexists `sb.vs_current_bb` >> simp[]) >>
     Cases_on `ts` >- fs[fmp_saved_rel_def] >>
     rename1 `fmp_saved_rel _ _ _ _ (_::_) (p::_)` >> PairCases_on `p` >>
     qpat_x_assum `fmp_locked_floor _ _ _ _ sb _ _ _ _` mp_tac >>
     simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >> metis_tac[]) >>
  qexists `t1` >> simp[fmp_stage_rel_def] >>
  reverse conj_tac >-
    (qpat_x_assum `ld_shared_agree _ _ _ sb tb`
       (mp_tac o REWRITE_RULE [ld_shared_agree_def]) >>
     simp[ld_shared_agree_def, entry_taint_vars_def, jump_to_def]) >>
  qexists `next_floor` >> simp[entry_taint_vars_def, jump_to_def] >>
  Cases_on `next_floor = floor` >- simp[] >>
  (* Locking an empty site map only narrows the fixed-byte memory bound. *)
  `floor = NONE` by simp[] >> qpat_x_assum `floor = NONE` SUBST_ALL_TAC >>
  `sm = FEMPTY` by
    (qpat_x_assum `case NONE of NONE => _ | SOME seed => _` mp_tac >> simp[]) >>
  Cases_on `next_floor` >- fs[] >>
  simp[fmp_sites_ok_def, fmp_memory_ceiling_def] >>
  qpat_x_assum `ld_memory_agree _ _ _ _ _` mp_tac >>
  simp[ld_memory_agree_def, fmp_memory_ceiling_def] >>
  metis_tac[MIN_LE, LESS_LESS_EQ_TRANS]
QED

Theorem fmp_entry_jump_keep_frame:
  wf_function fn /\ ssa_form fn /\
  lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  MEM pb fn.fn_blocks /\ MEM bb fn.fn_blocks /\
  pb.bb_label = sb.vs_current_bb /\ bb.bb_label = lbl /\
  LENGTH pb.bb_instructions = SUC sb.vs_inst_idx /\
  MEM (EL sb.vs_inst_idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  lbl <> (HD fn.fn_blocks).bb_label /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn) lbl
    (phi_prefix_length bb.bb_instructions)) (entry_prov fn (jump_to lbl sb) G)
    (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u /\
  (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
     ~MEM v i.inst_outputs) ==> lookup_var v u = lookup_var v tb) /\
  fmp_sites_ok sm fmp0 raw0 lo sb.vs_fmp /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var sb tb /\
  (!infos ctx runner. fmp_stage_lowered infos ctx runner fn fn' ==>
    fmp_stage_root_at infos ctx fn lbl = NONE /\
    (fmp_stage_roots infos ctx fn <> [] ==>
     ~fmp_stage_before_root infos ctx fn sb.vs_current_bb sb.vs_inst_idx /\
     ~fmp_stage_before_root infos ctx fn lbl (phi_prefix_length bb.bb_instructions))) ==>
  fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG
    (entry_prov fn (jump_to lbl sb) G) (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u
Proof
  strip_tac >>
  qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_frame_rel_def, LET_THM]) >>
  drule_all fmp_entry_phi_env_erased >> strip_tac >>
  qpat_x_assum `sb.vs_current_bb = tb.vs_current_bb` kall_tac >>
  qpat_assum `MEM _ [JMP; JNZ; DJMP]` (assume_tac o SRULE []) >>
  irule fmp_entry_jump_frame_erased >> simp[] >> qexists `tb` >> simp[] >>
  reverse conj_tac
  >- (map_every qx_gen_tac [`infos1`, `ctx1`, `runner1`] >> strip_tac >>
      qpat_assum `!infos ctx runner. _` (qspecl_then [`infos1`, `ctx1`, `runner1`] mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
      drule_all (Q.INST [`lbl` |-> `lbl`, `bb` |-> `bb`] fmp_entry_phi_tidx_roots) >>
      disch_then (qspecl_then [`infos1`, `ctx1`] mp_tac) >> simp[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  drule_all fmp_entry_lowered_inst_wf >> strip_tac >>
  drule_all fmp_entry_erased_jump_points >> strip_tac >>
  `LENGTH epb.bb_instructions = SUC (fmp_erased_index pb.bb_instructions sb.vs_inst_idx)` by
    (Cases_on `epb.bb_instructions` >> fs[]) >>
  `df_at NONE states epb.bb_label (fmp_erased_index pb.bb_instructions sb.vs_inst_idx) = SOME st` by
    (qpat_assum `epb.bb_label = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `wf_function (strip_dalloca_restores fn)` by
    simp[fmpRestoreEraseShapeTheory.fmp_strip_wf_function] >>
  drule_all fmp_entry_reclaim_last_reachable >> strip_tac >>
  `MEM sb.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
   MEM lbl (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre` by
    (conj_asm1_tac >- metis_tac[] >>
     drule cfg_dfs_pre_succs_closed >> simp[EVERY_MEM]) >>
  qpat_x_assum `epb.bb_instructions = FILTER _ _` kall_tac >>
  qpat_x_assum `ebb.bb_instructions = FILTER _ _` kall_tac >>
  irule fmp_entry_restricted_cover_jump >> (metisTools.METIS_TAC [])
QED

Triviality fmp_entry_jump_memory:
  (next_lo = lo \/ sm = FEMPTY) /\
  (next_floor = floor \/ floor = NONE) /\
  (case floor of NONE => sm = FEMPTY
                | SOME seed => fmp_sites_ok sm seed raw0 lo fmp) /\
  ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor) mask m m' ==>
  (case next_floor of NONE => sm = FEMPTY
                     | SOME seed => fmp_sites_ok sm seed raw0 next_lo fmp) /\
  ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom next_floor) mask m m'
Proof
  Cases_on `next_floor = floor`
  >- (simp[] >> strip_tac >> gvs[] >>
      Cases_on `floor` >> simp[fmp_sites_ok_def]) >>
  simp[] >> strip_tac >>
  qpat_x_assum `floor = NONE` SUBST_ALL_TAC >>
  fs[] >> Cases_on `next_floor` >>
  gvs[fmp_memory_ceiling_def, fmp_sites_ok_def, ld_memory_agree_def,
      pairTheory.FORALL_PROD, FLOOKUP_fmp_ld_sites, FLOOKUP_EMPTY] >>
  rpt strip_tac >> first_x_assum irule >> fs[]
QED

Theorem fmp_entry_jump_no_init_core[local]:
  (if marked then fmp_stage_rel_with_marks else fmp_stage_rel) D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  phi_prefix_length bb.bb_instructions = phi_prefix_length bb'.bb_instructions /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) sm fmp0 raw0 (fmp_frame_base raw0 stk)
    (fmp_frame_lo fmp0 ts) next_lo F fn fn' PG
    (entry_prov fn (jump_to lbl sb) G) (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u /\
  (next_lo = lo \/ sm = FEMPTY) /\
  (!floor. fmp_locked_floor C' fmp0 raw0 fn sb lo stk ts floor ==>
    ?floor'. fmp_locked_floor C' fmp0 raw0 fn s next_lo stk ts floor' /\
             (floor' = floor \/ floor = NONE)) ==>
  (!kf. fmp_target_run kf C' fn.fn_name u 0 u) /\
  (if marked then fmp_stage_rel_with_marks else fmp_stage_rel) D C' sm fmp0 raw0 eom F stk PG
    (entry_prov fn (jump_to lbl sb) G) (entry_taint_vars fn (jump_to lbl sb) tn) fn s next_lo u ts
Proof
  Cases_on `marked` >> PURE_REWRITE_TAC [COND_CLAUSES] >>
  (DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  FIRST [qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
           (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]),
         qpat_assum `fmp_stage_rel_with_marks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
           (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_with_marks_def])] >>
  `fn'' = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `fn'' = fn'` SUBST_ALL_TAC >>
  qpat_x_assum `!floor. _` drule >>
  disch_then (qx_choose_then `next_floor` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `s = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `u = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  conj_tac
  >- (gen_tac >> simp[fmp_target_run_def, run_insts_def] >>
      fs[phi_prefix_length_le, venom_state_component_equality]) >>
  `fmp_sites_ok sm fmp0 raw0 next_lo s.vs_fmp` by
    (qpat_x_assum `next_lo = lo \/ sm = FEMPTY` strip_assume_tac
     >- (qpat_assum `next_lo = lo` (fn th => once_rewrite_tac[th]) >>
         qpat_assum `s.vs_fmp = sb.vs_fmp` (fn th => once_rewrite_tac[th]) >>
         qpat_assum `fmp_sites_ok _ _ _ _ _` ACCEPT_TAC) >>
     simp[fmp_sites_ok_def]) >>
  qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb` (fn h =>
    let val add = assume_tac o SRULE [h, entry_taint_vars_def, jump_to_def]
    in FIRST [qpat_assum `fmp_frame_rel _ _ _ _ _ next_lo F _ _ _ _ _ s u` add,
              qpat_assum `fmp_frame_rel_with_marks _ _ _ _ _ next_lo F _ _ _ _ _ s u` add]
    end) >>
  qpat_assum `ld_shared_agree D _ tn sb tb`
    (assume_tac o SRULE [ld_shared_agree_def]) >>
  simp[fmp_stage_rel_def, fmp_stage_rel_with_marks_def, entry_taint_vars_def,
       jump_to_def, ld_shared_agree_def] >>
  qexists_tac `next_floor` >> simp[] >>
  irule fmp_entry_jump_memory >>
  qexistsl_tac [`floor`, `lo`] >> fs[])
QED

Theorem fmp_entry_jump_no_init:
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  phi_prefix_length bb.bb_instructions = phi_prefix_length bb'.bb_instructions /\
  s = (jump_to lbl sb) with <|vs_vars := s.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  u = (jump_to lbl tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
  fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
    (fmp_frame_lo fmp0 ts) next_lo F fn fn' PG
    (entry_prov fn (jump_to lbl sb) G) (entry_taint_vars fn (jump_to lbl sb) tn).t_var s u /\
  (next_lo = lo \/ sm = FEMPTY) /\
  (!floor. fmp_locked_floor C' fmp0 raw0 fn sb lo stk ts floor ==>
    ?floor'. fmp_locked_floor C' fmp0 raw0 fn s next_lo stk ts floor' /\
             (floor' = floor \/ floor = NONE)) ==>
  (!kf. fmp_target_run kf C' fn.fn_name u 0 u) /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
    (entry_prov fn (jump_to lbl sb) G) (entry_taint_vars fn (jump_to lbl sb) tn) fn s next_lo u ts
Proof
  mp_tac (Q.INST [`marked` |-> `F`] fmp_entry_jump_no_init_core) >> simp[]
QED

Triviality fmp_entry_jump_stack:
  frame_reachable vs C stk PG G tn fn bi sb /\
  callee_first names C.ctx_functions /\
  C.ctx_entry = SOME fn.fn_name ==>
  stk = []
Proof
  rpt strip_tac >>
  drule_all dload_frame_live_order >> strip_tac >>
  drule fmp_frame_reachable_entry_last >> disch_then drule >> strip_tac >>
  Cases_on `stk` >> gvs[] >>
  qpat_x_assum `!i j. _` (qspecl_then [`0`, `SUC (LENGTH t)`] mp_tac) >>
  `EL (LENGTH t) (h.cf_fn::MAP (\f. f.cf_fn) t) =
    LAST (h.cf_fn::MAP (\f. f.cf_fn) t)` by simp[LAST_EL] >>
  simp[] >> metis_tac[ld_list_precedes_irrefl]
QED

Triviality fmp_entry_jump_no_roots_floor:
  wf_function fn /\ all_reachable fn /\ fn_inst_ids_distinct fn' /\
  fn.fn_fmp_signature = NONE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fmp_stage_root infos ctx fn = NONE /\
  fmp_locked_floor C' fmp0 raw0 fn sb lo [] ([] : (venom_state # num) list) floor ==>
  floor = NONE /\ fmp_locked_floor C' fmp0 raw0 fn s lo [] ([] : (venom_state # num) list) NONE
Proof
  strip_tac >>
  qpat_x_assum `fmp_locked_floor _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_locked_floor_def, fmp_entry_snapshot_def]) >>
  `entry' = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `entry' = fn'` SUBST_ALL_TAC >>
  `fmp_stage_root infos' ctx' fn = NONE` by
    metis_tac[fmp_stage_has_root_agrees, optionTheory.NOT_IS_SOME_EQ_NONE] >>
  `fmp_entry_touch_blocks infos' fn = []` by
    metis_tac[fmp_stage_root_iff_touch, optionTheory.IS_SOME_DEF] >>
  `!l. ~MEM l (fmp_entry_after_use infos' (strip_dalloca_restores fn))` by
    (gen_tac >> `MEM l (fmp_entry_after_use infos' fn) <=>
     MEM l (fmp_entry_after_use infos' (strip_dalloca_restores fn))` by
       (irule fmp_entry_after_use_erasure >> fs[fmp_stage_lowered_def]) >>
     qpat_x_assum `MEM l _ <=> MEM l _` (PURE_REWRITE_TAC o single o SYM) >>
     simp[fmp_entry_after_use_def]) >>
  `!l p. fmp_stage_entry_phase infos' ctx' fn l p = FmpBeforeUse` by
    simp[fmp_stage_entry_phase_def, fmp_entry_phase_def,
         fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
  fs[] >> simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >>
  qexistsl_tac [`infos'`, `ctx'`, `runner'`] >> simp[]
QED

Triviality fmp_entry_jump_callee_phase:
  fmp_stage_lowered infos ctx runner fn fn' /\ ~fn_is_context_entry ctx fn /\
  lookup_block src fn.fn_blocks = SOME pb /\ idx < LENGTH pb.bb_instructions /\
  MEM (EL idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
  lbl <> (HD fn.fn_blocks).bb_label ==>
  fmp_stage_root_at infos ctx fn lbl = NONE /\
  ~fmp_stage_before_root infos ctx fn src idx /\
  ~fmp_stage_before_root infos ctx fn lbl at
Proof
  strip_tac >> Cases_on `fmp_stage_root infos ctx fn`
  >- simp[fmp_stage_roots_def, fmp_stage_root_at_def,
          fmp_stage_before_root_def, alistTheory.ALOOKUP_def] >>
  rename1 `fmp_stage_root infos ctx fn = SOME rt` >> PairCases_on `rt` >>
  `rt0 = (HD fn.fn_blocks).bb_label` by metis_tac[fmp_entry_root_label] >>
  `src = rt0 ==> rt1 <= idx` by
    (strip_tac >> irule fmp_entry_jump_past_root >>
     qexistsl_tac [`pb`, `ctx`, `fn`, `fn'`, `infos`, `rt0`, `runner`] >> fs[]) >>
  Cases_on `src = rt0` >>
  gvs[fmp_stage_roots_def, fmp_stage_root_at_def,
      fmp_stage_before_root_def, alistTheory.ALOOKUP_def]
QED

Triviality fmp_entry_jump_saved_floor:
  stk <> [] /\ fmp_saved_rel C' sm fmp0 raw0 stk ts /\
  fmp_locked_floor C' fmp0 raw0 fn sb lo stk ts floor ==>
  fmp_locked_floor C' fmp0 raw0 fn s next_lo stk ts floor
Proof
  Cases_on `stk` >> Cases_on `ts` >> simp[fmp_saved_rel_def] >>
  PairCases_on `h'` >> simp[fmp_locked_floor_def, fmp_entry_snapshot_def]
QED

Theorem fmp_stage_block_entry_layout_core[local]:
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  fmp_variant_room (SOME fmp) C' vs' /\ max_live_eom C' = SOME eom /\
  (C.ctx_entry = SOME fn.fn_name ==>
    !l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom) /\
  o1_fn_shape C fn /\ ssa_form fn /\ make_ssa_input_ok fn /\
  fn.fn_fmp_signature = NONE /\ wf_function fn' /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  (?names. callee_first names C.ctx_functions) /\
  (!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name)) /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  (if marked then fmp_stage_rel_with_marks else fmp_stage_rel) D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  ?u n t1 next_lo bt. enters_block fn' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl fn'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (n = 0 \/ ?id bound runner. get_instruction bt u.vs_inst_idx =
      SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
    (if marked then fmp_stage_rel_with_marks else fmp_stage_rel) D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 next_lo t1 ts
Proof
  strip_tac >>
  qpat_x_assum `fmp0 = _` SUBST_ALL_TAC >>
  qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\ all_reachable fn` by
    fs[o1_fn_shape_def, make_ssa_input_ok_def] >>
  drule_all fmp_entry_jump_edge >> strip_tac >>
  drule_all fmp_entry_jump_dfs >> strip_tac >>
  rename1 `lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb` >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
    (qpat_x_assum `enters_block _ _ _` mp_tac >>
     simp[contextCodegenRelTheory.enters_block_def, jump_to_def, AllCaseEqs()] >> metis_tac[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  `EL sb.vs_inst_idx pb.bb_instructions = bi` by
    (qpat_x_assum `active_inst fn bi sb` mp_tac >>
     simp[active_inst_def] >> strip_tac >>
     `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
       fs[venomWfTheory.wf_function_def, fn_labels_def] >>
     imp_res_tac MEM_lookup_block >> gvs[]) >>
  `MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb)` by
    (qpat_assum `pb.bb_label = _` (SUBST1_TAC o SYM) >>
     irule bb_succs_in_cfg_succs >> fs[venomWfTheory.wf_function_def]) >>
  qpat_x_assum `bb.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
  `fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom T stk PG G tn fn sb lo tb ts` by
    (Cases_on `marked` >> fs[] >> metis_tac[fmp_stage_rel_with_marks_imp]) >>
  `(if marked then fmp_frame_rel_with_marks else fmp_frame_rel) sm (w2n vs'.vs_initial_fmp) (w2n fmp)
    (fmp_frame_base (w2n fmp) stk) (fmp_frame_lo (w2n vs'.vs_initial_fmp) ts)
    lo T fn fn' PG G tn.t_var sb tb` by
    (Cases_on `marked` >> fs[fmp_stage_rel_def, fmp_stage_rel_with_marks_def] >>
     metis_tac[optionTheory.SOME_11]) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_def]) >>
  `fn'' = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `fn'' = fn'` SUBST_ALL_TAC >>
  qpat_assum `lookup_block sb.vs_current_bb fn.fn_blocks = SOME pb`
    (fn th => qpat_assum `fmp_frame_rel _ _ _ _ _ _ T _ _ _ _ _ sb tb`
      (strip_assume_tac o SRULE [fmp_frame_rel_def, LET_THM, th])) >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  drule_all fmp_entry_block_phis >> strip_tac >>
  drule_all fmp_entry_lowered_analysis >> strip_tac >>
  `LENGTH pb.bb_instructions = SUC sb.vs_inst_idx /\
   MEM (EL sb.vs_inst_idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP]` by
    (qpat_assum `MEM bi.inst_opcode _` (assume_tac o SRULE []) >> simp[]) >>
  drule_all fmp_entry_erased_jump_points >> strip_tac >>
  rpt (qpat_x_assum `MEM _ (cfg_analyze fn).cfg_dfs_pre ==> _` (fn th =>
    drule th >> strip_tac)) >>
  `!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions` by
    (gen_tac >> qpat_assum `collect_phis bb'.bb_instructions = collect_phis bb.bb_instructions`
       (mp_tac o AP_TERM ``eval_phis (u:venom_state)``) >>
     simp[fnFrameStepsPhiTheory.phi_eval_collect]) >>
  `?u. enters_block fn' (jump_to bb.bb_label tb) u /\
    fmp_env_rel sm fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) bb.bb_label
      (fmp_erased_index bb.bb_instructions (phi_prefix_length bb.bb_instructions)))
      (entry_prov fn (jump_to bb.bb_label sb) G)
      (entry_taint_vars fn (jump_to bb.bb_label sb) tn).t_var s1 u /\
    u = (jump_to bb.bb_label tb) with <|vs_vars := u.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|> /\
    (!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==>
      FLOOKUP u.vs_vars v = FLOOKUP (jump_to bb.bb_label tb).vs_vars v)` by
    (drule_all fmp_entry_jump_phis_erased >> simp[]) >>
  qpat_x_assum `sb.vs_current_bb = tb.vs_current_bb` kall_tac >>
  `s1 = (jump_to bb.bb_label sb) with <|vs_vars := s1.vs_vars;
      vs_inst_idx := phi_prefix_length bb.bb_instructions|>` by
    (irule fmp_entry_state_frame >> qexists_tac `fn` >> simp[jump_to_def]) >>
  `fn_inst_ids_distinct fn'` by fs[venomWfTheory.wf_function_def] >>
  qexists_tac `u` >> simp[] >>
  `!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==> lookup_var v u = lookup_var v tb` by
    simp[lookup_var_def, jump_to_def] >>
  `!v. (!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
      ~MEM v i.inst_outputs) ==> lookup_var v s1 = lookup_var v sb` by
    (rpt strip_tac >> irule fmp_entry_source_phi_lookup >> metis_tac[]) >>
  `!next_lo.
      (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) sm (w2n vs'.vs_initial_fmp) (w2n fmp)
        (fmp_frame_base (w2n fmp) stk) (fmp_frame_lo (w2n vs'.vs_initial_fmp) ts)
        next_lo F fn fn' PG (entry_prov fn (jump_to bb.bb_label sb) G)
        (entry_taint_vars fn (jump_to bb.bb_label sb) tn).t_var s1 u /\
      (next_lo = lo \/ sm = FEMPTY) /\
      (!fl. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn sb lo stk ts fl ==>
        ?fl'. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn s1 next_lo stk ts fl' /\
              (fl' = fl \/ fl = NONE)) ==>
      ?n t1 lo1. n <= 1 /\
        (n = 0 \/ n + u.vs_inst_idx < LENGTH bb'.bb_instructions) /\
        (n = 0 \/ ?id bound r. get_instruction bb' u.vs_inst_idx =
          SOME (mk_inst id INITIAL_FMP [Lit bound] [r])) /\ (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
        (if marked then fmp_stage_rel_with_marks else fmp_stage_rel) D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F stk PG
          (entry_prov fn (jump_to bb.bb_label sb) G)
          (entry_taint_vars fn (jump_to bb.bb_label sb) tn) fn s1 lo1 t1 ts` by
    (gen_tac >> DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
     qexistsl_tac [`0`, `u`, `next_lo`] >> simp[] >>
     irule (Q.INST [`bb'` |-> `bb'`, `fn'` |-> `fn'`, `bb` |-> `bb`,
        `T` |-> `T`, `sb` |-> `sb`, `tb` |-> `tb`, `lo` |-> `lo`, `marked` |-> `marked`]
        fmp_entry_jump_no_init_core) >>
     qexistsl_tac [`bb`, `bb'`, `fn'`, `lo`, `tb`] >> fs[]) >>
  `(!infos1 ctx1 runner1. fmp_stage_lowered infos1 ctx1 runner1 fn fn' ==>
     fmp_stage_root_at infos1 ctx1 fn bb.bb_label = NONE /\
     (fmp_stage_roots infos1 ctx1 fn <> [] ==>
        ~fmp_stage_before_root infos1 ctx1 fn sb.vs_current_bb sb.vs_inst_idx /\
        ~fmp_stage_before_root infos1 ctx1 fn bb.bb_label
          (phi_prefix_length bb.bb_instructions))) ==>
     (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) sm (w2n vs'.vs_initial_fmp) (w2n fmp)
       (fmp_frame_base (w2n fmp) stk) (fmp_frame_lo (w2n vs'.vs_initial_fmp) ts)
       lo F fn fn' PG (entry_prov fn (jump_to bb.bb_label sb) G)
       (entry_taint_vars fn (jump_to bb.bb_label sb) tn).t_var s1 u` by
    (strip_tac >> simp[] >>
     irule (Q.INST [`marked` |-> `marked`] fmp_entry_jump_frame_erased_core) >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     qexistsl [`bb`, `pb`, `tb`] >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     conj_tac
     >- (rpt gen_tac >> strip_tac >>
         irule fmp_entry_restricted_cover_jump >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
         conj_tac >- (qexistsl [`bb`, `ebb`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
         conj_tac >- goal_assum (drule_at Any) >>
         rpt (conj_tac >- first_assum ACCEPT_TAC) >>
         qexistsl [`fmp_erased_index pb.bb_instructions sb.vs_inst_idx`, `epb`] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     conj_tac
     >- (map_every qx_gen_tac [`infos1`,`ctx1`,`runner1`] >> strip_tac >>
         qpat_assum `!i c r. fmp_stage_lowered i c r fn fn' ==> _`
           (qspecl_then [`infos1`,`ctx1`,`runner1`] mp_tac) >>
         (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
         drule_all (Q.INST [`lbl` |-> `bb.bb_label`, `bb` |-> `bb`] fmp_entry_phi_tidx_roots) >>
         disch_then (qspecl_then [`infos1`,`ctx1`] mp_tac) >> simp[] >>
         disch_tac >> disch_tac >>
         qpat_assum `fmp_stage_roots infos1 ctx1 fn <> [] ==> _` drule >> simp[]) >>
     rpt conj_tac >>
     (first_assum ACCEPT_TAC ORELSE (DISCH_TAC >> first_assum ACCEPT_TAC))) >>
  Cases_on `fmp_stage_root infos ctx fn`
  >- (`!i1 c1 r1. fmp_stage_lowered i1 c1 r1 fn fn' ==>
          fmp_stage_root_at i1 c1 fn bb.bb_label = NONE /\
          (fmp_stage_roots i1 c1 fn <> [] ==>
            ~fmp_stage_before_root i1 c1 fn sb.vs_current_bb sb.vs_inst_idx /\
            ~fmp_stage_before_root i1 c1 fn bb.bb_label
              (phi_prefix_length bb.bb_instructions))` by
        (rpt gen_tac >> DISCH_TAC >>
         `fmp_stage_root i1 c1 fn = NONE` by
           metis_tac[fmp_stage_has_root_agrees, optionTheory.NOT_IS_SOME_EQ_NONE] >>
         simp[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def]) >>
      `!fl. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn sb lo stk ts fl ==>
         ?fl'. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn s1 lo stk ts fl' /\
               (fl' = fl \/ fl = NONE)` by
        (ntac 2 strip_tac >>
         Cases_on `stk = []`
         >- (Cases_on `ts` >> fs[fmp_saved_rel_def] >>
             drule_all fmp_entry_jump_no_roots_floor >> strip_tac >>
             qexists_tac `NONE` >> simp[]) >>
         qexists_tac `fl` >> simp[] >>
         irule fmp_entry_jump_saved_floor >>
         simp[] >> conj_tac
         >- (qexists_tac `sm` >> simp[]) >>
         qexistsl_tac [`lo`, `sb`] >> simp[]) >>
      first_x_assum (qspec_then `lo` irule) >> simp[] >>
      qpat_assum `(!a b c. _) ==> (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) _ _ _ _ _ _ F _ _ _ _ _ s1 u` irule >>
      first_assum ACCEPT_TAC) >>
  rename1 `fmp_stage_root infos ctx fn = SOME ft` >> PairCases_on `ft` >>
  `fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name` by metis_tac[] >>
  Cases_on `C.ctx_entry = SOME fn.fn_name`
  >- (`fn_is_context_entry ctx fn` by simp[] >>
      drule_all fmp_entry_jump_stack >> DISCH_THEN SUBST_ALL_TAC >>
      `ts = []` by
        (Cases_on `ts` >> simp[] >>
         qpat_x_assum `fmp_saved_rel _ _ _ _ [] _`
           (mp_tac o REWRITE_RULE [fmp_saved_rel_def]) >> simp[]) >>
      qpat_x_assum `ts = []` SUBST_ALL_TAC >>
      Cases_on `fmp_stage_root_at infos ctx fn bb.bb_label`
      >- (qabbrev_tac `next_lo =
             if MEM bb.bb_label (fmp_entry_after_use infos fn) then lo else w2n vs'.vs_initial_fmp` >>
          `MEM bi.inst_opcode [JMP; JNZ; DJMP]` by simp[] >>
          `!fl. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn sb lo [] ([] : (venom_state # num) list) fl ==>
             ?fl'. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn s1 next_lo [] ([] : (venom_state # num) list) fl' /\
                   (fl' = fl \/ fl = NONE) /\
                   (~MEM bb.bb_label (fmp_entry_after_use infos fn) ==> fl = NONE)` by
            (gen_tac >> DISCH_TAC >>
             drule_all (Q.INST [`lbl` |-> `bb.bb_label`, `s` |-> `s1`,
               `sb` |-> `sb`, `floor` |-> `fl`] fmp_entry_jump_rootless_floor) >>
             simp[Abbr `next_lo`, DISJ_COMM]) >>
          `MEM bb.bb_label (fmp_entry_after_use infos fn) <=>
           MEM bb.bb_label (fmp_entry_after_use infos (strip_dalloca_restores fn))` by
            (irule fmp_entry_after_use_erasure >> fs[fmp_stage_lowered_def]) >>
          Cases_on `MEM bb.bb_label (fmp_entry_after_use infos fn)`
          >- (`next_lo = lo` by fs[Abbr `next_lo`] >>
              drule_all fmp_entry_jump_phase >> strip_tac >>
              `fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx <>
                FmpBeforeUse` by metis_tac[] >>
              `!i1 c1 r1. fmp_stage_lowered i1 c1 r1 fn fn' ==>
                   fmp_stage_root_at i1 c1 fn bb.bb_label = NONE /\
                   (fmp_stage_roots i1 c1 fn <> [] ==>
                    ~fmp_stage_before_root i1 c1 fn sb.vs_current_bb sb.vs_inst_idx /\
                    ~fmp_stage_before_root i1 c1 fn bb.bb_label
                      (phi_prefix_length bb.bb_instructions))` by
                (rpt gen_tac >> DISCH_TAC >>
                 `?rl ri. fmp_stage_root i1 c1 fn = SOME (rl,ri)` by
                   metis_tac[fmp_stage_has_root_agrees, optionTheory.IS_SOME_EXISTS,
                             optionTheory.IS_SOME_DEF, pairTheory.PAIR] >>
                 `fn_is_context_entry c1 fn` by metis_tac[] >>
                 `fmp_stage_roots i1 c1 fn = fmp_stage_roots infos ctx fn` by
                   metis_tac[fmp_stage_entry_roots_agree] >>
                 `fmp_entry_touch_blocks i1 fn = fmp_entry_touch_blocks infos fn` by
                   metis_tac[fmp_stage_touch_agrees] >>
                 `MEM bb.bb_label (fmp_entry_after_use i1 fn)` by
                   fs[fmp_entry_after_use_def] >>
                 `fmp_stage_entry_phase i1 c1 fn sb.vs_current_bb sb.vs_inst_idx =
                  fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx` by
                   metis_tac[fmp_stage_entry_phase_agrees] >>
                 `fmp_stage_root_at i1 c1 fn bb.bb_label = NONE` by
                   fs[fmp_stage_root_at_def] >>
                 `MEM bb.bb_label (fmp_entry_after_use i1 (strip_dalloca_restores fn))` by
                   (`MEM bb.bb_label (fmp_entry_after_use i1 fn) <=>
                     MEM bb.bb_label (fmp_entry_after_use i1 (strip_dalloca_restores fn))` by
                      (irule fmp_entry_after_use_erasure >> fs[fmp_stage_lowered_def]) >>
                    metis_tac[]) >>
                 `fmp_stage_entry_phase i1 c1 fn bb.bb_label
                    (phi_prefix_length bb.bb_instructions) = FmpAfterUse` by
                   simp[fmp_stage_entry_phase_def, fmp_entry_phase_def] >>
                 simp[fmp_stage_before_root_def]) >>
              first_x_assum (qspec_then `lo` irule) >> fs[] >>
              qpat_assum `(!a b c. _) ==> (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) _ _ _ _ _ _ F _ _ _ _ _ s1 u` irule >>
              first_assum ACCEPT_TAC) >>
          `~MEM bb.bb_label (fmp_entry_after_use infos (strip_dalloca_restores fn))` by
            (qpat_x_assum `MEM bb.bb_label (fmp_entry_after_use infos fn) <=> _`
               (PURE_REWRITE_TAC o single o SYM) >> first_assum ACCEPT_TAC) >>
          `sm = FEMPTY` by
            (qpat_assum `!fl. fmp_locked_floor _ _ _ _ _ _ _ _ fl ==> _`
               (qspec_then `floor` (fn th =>
                 qpat_assum `fmp_locked_floor _ _ _ _ _ _ _ _ floor`
                   (strip_assume_tac o MATCH_MP th))) >>
             fs[]) >>
          qpat_x_assum `sm = FEMPTY` SUBST_ALL_TAC >>
          `next_lo = w2n vs'.vs_initial_fmp` by fs[Abbr `next_lo`] >>
          `w2n vs'.vs_initial_fmp <= w2n fmp` by
            qpat_assum `fmp_variant_room (SOME fmp) C' vs'`
              (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [fmp_variant_room_def]) >>
          first_x_assum (qspec_then `w2n vs'.vs_initial_fmp` irule) >> simp[] >>
          conj_tac
          >- (gen_tac >> DISCH_TAC >>
              qpat_assum `!fl. fmp_locked_floor _ _ _ _ _ _ _ _ fl ==> _`
                (qspec_then `fl` (fn th =>
                  qpat_assum `fmp_locked_floor _ _ _ _ _ _ _ _ fl`
                    (qx_choose_then `next_fl` (MAP_EVERY assume_tac o CONJUNCTS) o MATCH_MP th))) >>
              qexists_tac `next_fl` >>
              qpat_assum `next_lo = w2n vs'.vs_initial_fmp` (fn eq =>
                qpat_assum `fmp_locked_floor _ _ _ _ s1 next_lo _ _ next_fl`
                  (assume_tac o REWRITE_RULE [eq])) >>
              simp[]) >>
          simp[fmp_frame_base_def, fmp_frame_lo_def] >>
          simp[] >>
          irule (Q.INST [`marked` |-> `marked`] fmp_entry_jump_drop_frame_erased_core) >>
          simp[fmp_frame_base_def, fmp_frame_lo_def] >>
          qexistsl_tac [`G`,`bb`,`ctx`,`infos`,`bb.bb_label`,`lo`,`runner`,`sb`,`tb`,`tn`] >>
          qpat_assum `fmp_frame_rel _ _ _ _ _ _ T _ _ _ _ _ sb tb`
            (assume_tac o SRULE [fmp_frame_base_def, fmp_frame_lo_def]) >>
          simp[]) >>
      `?ridx. fmp_stage_root_at infos ctx fn bb.bb_label = SOME (bb.bb_label,ridx)` by
        (qpat_x_assum `fmp_stage_root_at _ _ _ _ = SOME _` mp_tac >>
         simp[fmp_stage_root_at_def, AllCaseEqs()] >> metis_tac[]) >>
      `ridx = phi_prefix_length bb.bb_instructions` by
        metis_tac[fmp_entry_nonentry_root_position] >>
      qpat_x_assum `ridx = _` SUBST_ALL_TAC >>
      `!l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom` by metis_tac[] >>
      `initial_fmp_value (w2n vs'.vs_initial_fmp) eom <= w2n fmp` by
        fs[fmp_variant_room_def] >>
      drule_all (SIMP_RULE bool_ss [] (Q.INST [`s` |-> `s1`, `u` |-> `u`,
         `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n fmp`, `marked` |-> `marked`]
         fmp_entry_jump_reinitialize_layout_erased_core)) >>
      disch_then (qspec_then `marked` strip_assume_tac) >>
      `bt = bb'` by
        (qpat_assum `lookup_block bb.bb_label fn'.fn_blocks = SOME bb'`
           (fn th => fs[th])) >>
      qpat_x_assum `bt = bb'` SUBST_ALL_TAC >>
      qexistsl_tac [`1`, `t1`, `next_lo`] >> simp[arithmeticTheory.ADD_COMM] >>
      metis_tac[]) >>
  `stk <> []` by
    (DISCH_TAC >> drule frame_reachable_entry_frame >> simp[] >>
     metis_tac[lookup_function_selected_name]) >>
  `!i1 c1 r1. fmp_stage_lowered i1 c1 r1 fn fn' ==>
    fmp_stage_root_at i1 c1 fn bb.bb_label = NONE /\
    (fmp_stage_roots i1 c1 fn <> [] ==>
     ~fmp_stage_before_root i1 c1 fn sb.vs_current_bb sb.vs_inst_idx /\
     ~fmp_stage_before_root i1 c1 fn bb.bb_label
       (phi_prefix_length bb.bb_instructions))` by
    (rpt gen_tac >> DISCH_TAC >>
     `?rl ri. fmp_stage_root i1 c1 fn = SOME (rl,ri)` by
       metis_tac[fmp_stage_has_root_agrees, optionTheory.IS_SOME_EXISTS,
                 optionTheory.IS_SOME_DEF, pairTheory.PAIR] >>
     `~fn_is_context_entry c1 fn` by metis_tac[] >>
     `sb.vs_inst_idx < LENGTH pb.bb_instructions` by
       (qpat_assum `LENGTH pb.bb_instructions = SUC sb.vs_inst_idx`
          (PURE_REWRITE_TAC o single) >> simp[]) >>
     drule_all (Q.INST [`lbl` |-> `bb.bb_label`,
       `at` |-> `phi_prefix_length bb.bb_instructions`] fmp_entry_jump_callee_phase) >>
     simp[]) >>
  `!fl. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn sb lo stk ts fl ==>
     ?fl'. fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn s1 lo stk ts fl' /\
           (fl' = fl \/ fl = NONE)` by
    (ntac 2 strip_tac >> qexists_tac `fl` >> simp[] >>
     irule fmp_entry_jump_saved_floor >> simp[] >> conj_tac
     >- (qexists_tac `sm` >> simp[]) >>
     qexistsl_tac [`lo`, `sb`] >> simp[]) >>
  first_x_assum (qspec_then `lo` irule) >> simp[] >>
  qpat_assum `(!a b c. _) ==> (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) _ _ _ _ _ _ F _ _ _ _ _ s1 u` irule >>
  first_assum ACCEPT_TAC
QED

Theorem fmp_stage_block_entry_layout:
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  fmp_variant_room (SOME fmp) C' vs' /\ max_live_eom C' = SOME eom /\
  (C.ctx_entry = SOME fn.fn_name ==>
    !l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom) /\
  o1_fn_shape C fn /\ ssa_form fn /\ make_ssa_input_ok fn /\
  fn.fn_fmp_signature = NONE /\ wf_function fn' /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  (?names. callee_first names C.ctx_functions) /\
  (!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name)) /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  ?u n t1 next_lo bt. enters_block fn' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl fn'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (n = 0 \/ ?id bound runner. get_instruction bt u.vs_inst_idx =
      SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 next_lo t1 ts
Proof
  mp_tac (Q.INST [`marked` |-> `F`] fmp_stage_block_entry_layout_core) >> simp[]
QED

Theorem fmp_stage_block_entry_layout_with_marks:
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  fmp_variant_room (SOME fmp) C' vs' /\ max_live_eom C' = SOME eom /\
  (C.ctx_entry = SOME fn.fn_name ==>
    !l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom) /\
  o1_fn_shape C fn /\ ssa_form fn /\ make_ssa_input_ok fn /\
  fn.fn_fmp_signature = NONE /\ wf_function fn' /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  (?names. callee_first names C.ctx_functions) /\
  (!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name)) /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  ?u n t1 next_lo bt. enters_block fn' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl fn'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (n = 0 \/ ?id bound runner. get_instruction bt u.vs_inst_idx =
      SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
    fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 next_lo t1 ts
Proof
  mp_tac (Q.INST [`marked` |-> `T`] fmp_stage_block_entry_layout_core) >> simp[]
QED

Theorem fmp_stage_block_entry_prefix_core[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  (if marked then fmp_stage_rel_with_marks else fmp_stage_rel) D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  ?u n t1 next_lo bt. enters_block fn' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl fn'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (n = 0 \/ ?id bound runner. get_instruction bt u.vs_inst_idx =
      SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
    (if marked then fmp_stage_rel_with_marks else fmp_stage_rel) D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 next_lo t1 ts
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule venomInstPropsTheory.lookup_function_self >>
     gvs[fmp_stage_ctx_def, o1_ctx_shape_def, ctx_wf_def,
         ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  `wf_function fn'` by metis_tac[fmp_call_target_wf] >>
  `!infos ctx runner rl rp.
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
    (fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name)` by
    (rpt strip_tac >> drule_all fmp_stage_witness_pin >> simp[]) >>
  `max_live_eom C' = max_live_eom C` by
    (qpat_assum `fmp_stage_ctx _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_ctx_def]) >>
     irule ctx_pass_stage_max_live_eom >> goal_assum (drule_at Any) >>
     simp[fn_pass_static_layout_effect_def, fn_pass_tag_def]) >>
  qpat_x_assum `fmp_stage_ctx _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def]) >>
  `?names. callee_first names C.ctx_functions` by metis_tac[] >>
  `C.ctx_entry = SOME fn.fn_name ==>
    !l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom` by
    (strip_tac >>
     qpat_x_assum `!entry out. C.ctx_entry = SOME entry /\ _ ==> _`
       (qspecl_then [`fn.fn_name`, `fn`] mp_tac) >>
     fs[] >> metis_tac[]) >>
  `max_live_eom C' = SOME eom` by metis_tac[] >>
  mp_tac (Q.INST
    [`D` |-> `D`, `C` |-> `C`, `C'` |-> `C'`, `vs` |-> `vs`,
     `vs'` |-> `vs'`, `fmp` |-> `fmp`, `fmp0` |-> `fmp0`, `raw0` |-> `raw0`,
     `eom` |-> `eom`, `stk` |-> `stk`, `PG` |-> `PG`, `G` |-> `G`,
     `tn` |-> `tn`, `fn` |-> `fn`, `fn'` |-> `fn'`, `bi` |-> `bi`,
     `sb` |-> `sb`, `lo` |-> `lo`, `tb` |-> `tb`, `ts` |-> `ts`,
     `sm` |-> `sm`, `k` |-> `k`, `lbl` |-> `lbl`, `s1` |-> `s1`,
     `inst` |-> `inst`, `marked` |-> `marked`]
    fmp_stage_block_entry_layout_core) >>
  impl_tac >- (simp[] >> rpt conj_tac >> metis_tac[]) >>
  metis_tac[]
QED

Theorem fmp_stage_block_entry_prefix:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  ?u n t1 next_lo bt. enters_block fn' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl fn'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (n = 0 \/ ?id bound runner. get_instruction bt u.vs_inst_idx =
      SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 next_lo t1 ts
Proof
  mp_tac (Q.INST [`marked` |-> `F`] fmp_stage_block_entry_prefix_core) >> simp[]
QED

Theorem fmp_stage_block_entry_prefix_with_marks:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  ?u n t1 next_lo bt. enters_block fn' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl fn'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (n = 0 \/ ?id bound runner. get_instruction bt u.vs_inst_idx =
      SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
    fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 next_lo t1 ts
Proof
  mp_tac (Q.INST [`marked` |-> `T`] fmp_stage_block_entry_prefix_core) >> simp[]
QED

Theorem fmp_stage_block_entry:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  ?u n t1 next_lo bt. enters_block fn' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl fn'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 next_lo t1 ts
Proof
  strip_tac >> drule_all fmp_stage_block_entry_prefix >> metis_tac[]
QED
