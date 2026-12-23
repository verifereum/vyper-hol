Theory requestCutSelectedReplay
Ancestors
  dftGasInvObservationSetup[qualified,ignore_grammar]
  requestCutAbortObservation[qualified] requestCutRetainedCodeEnd[qualified]
  gasFocusWalkInventoryReplay gasFocusJointProgress gasFocusOptLabelFlow
  gasFocusStaticReplay requestCutStoppedAssert requestCutHistoricalRecording
  requestCutFrontierCases requestCutFrontierGuards requestCutFrontierObservation
  frameRawProjection stepWriteFootprintBase jointRequestCut stateFrame jointTraceMemory
  requestCutEntryFacts requestCutReplayJoin requestCutClippedPipeline requestCutStageFacts
  requestCutPacketOracle requestCutPacketFrontierKeys requestCutRootOracle
  requestCutPacketNativeVisit requestCutRecordingFrontier requestCutRetainedRow
  requestCutPacketVisitGeometry requestCutDftPacketVisit requestCutReplaySuffix
  requestCutStaticFrontier contextPlanLayoutProps
  stackPlanTypes lowerDloadOracleCallAssembly dretDesugarDefs
  dftGasInvForwardActive dftGasInvMemoryObservation dftWf dftDefs dftRunRel
  requestCutStaticCrossing requestCutStoppedTerminal requestCutTerminalPrefix
  e2eRequestCutDefs o1PipelineCorrect o1SafeUpto o1PassContract o1PassLift
  o1RequestContract unitTransformDefs o1ComposeSupport o1PipelineCompose
  dftFinitePacket dftGasFromListTraceDefs dftGasOracleDefs contextCodegenRel
  fnFramePrefixDriver fnFrameSymbolicPrefix frameJointTrace frameJointTransition
  o1ContractCfgNormJointCursors codegenEntryRel codegenEntrySim unitMemInv
  venomPipelineRunner venomPassSchedule venomState venomInst venomWf unitShapeDefs
  venomExecSemantics venomCompilerWf asmSem asmSymSem asmFrameRel asmOptimizer
  codegenSymRel asmIR extCallOracle vfmExecution finite_map words list alist
  gasFocusOwnSetup gasFocusPrefixDriver gasFocusUniformStop gasFocusOptStaticAssembly
  cfgNormCursorDecodeRead decodeReadProtected decodeAbortReplay decodeAbortBlock
  asmOptProtectedAbort asmOwnProtectedTrace fnFrameSymbolicReady codegenRequestPrefix
  dftDecodePairedRead dftGasInvPairedHistory dftGasInvPairedPrefix dftGasInvReachSlice
  dftGasInvPrefixRun dftGasInvFlexibleTrace dftGasInvReachAvailability dftContractGas
  requestCutNativeEventCover requestCutCfgFrontierGuard decodeAbortProps decodeAbortDefs
  dftGasToListReachBoundary dftGasInvCrossingProbe fnFramePrefix fnBlockBodySteps
  blockSimHelpers codegenRel dftGasInvTerminalReach venomExecProps rich_list
  fnPlanPlaceRevertPostamble asmRelocDataEnv asmSpliceOwn
  asmSymBridge codegenLabelDisciplined symbolResolve createHaltDefs callTrace
  dftGasAheadDefs
  requestCutStoppedObservation requestCutCfgWindowEvidence dftWaveStaticMemoryInv
  createHaltRunPin[qualified]
  dftGasFromListLookup o1DftStageSsa dftGasInvMemoryRanges
  requestCutFrontierCover requestCutEventCoverUpto requestCutEventAbort requestCutCfgStatic
  o1CreateSizeTransport requestCutAbortBound dftCreateHaltGasPredicates
  dftGasInvOracleFrame dftGasSimLocalBoundary genBlockSim simplifyCfgAvailability
  contextRawReachable[qualified] venomRunBounded[qualified]
  o1ContractSimplifyCfgSrcFrame concretizePtrCoverageStaticMemReachability
  frameReadFreeReplay requestCutPreDftReplay gasCount createWindowExitRequest
  createHaltRun[qualified] createHaltWindowInduction asmOwnReadTrace
  asmOptOwnReadTraceRecordingExit asmWf asmDataEnv asmSymOwnStep
  asmFinalizerPrefixStatic e2eProducers

Theorem endpoint_oversized_source_create_abort[local]:
  unit_wf unit /\ o1_source_unit_ok unit /\ unit_defs_reach_uses unit /\
  vi.vs_vars = FEMPTY /\ ~vi.vs_halted /\
  raw_reachable vi unit.cu_context f i u /\
  MEM i.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok i u ==>
  step_inst 0 unit.cu_context i u = Abort ExHalt_abort (halt_state (set_returndata [] u))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule contextRawReachableTheory.raw_reachable_members >> strip_tac >>
  `!g. MEM g unit.cu_context.ctx_functions ==> wf_function g /\ fn_inst_wf g` by
    fs[unit_wf_def, venom_wf_def] >>
  `wf_function f /\ fn_inst_wf f` by metis_tac[] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >>
  `fn_defs_reach_uses f` by fs[unit_defs_reach_uses_def, EVERY_MEM] >>
  `inst_shape_ok i` by
    (fs[o1_source_unit_ok_def, unit_shape_ok_def, fn_shape_ok_def, EVERY_MEM] >>
     metis_tac[]) >>
  `EVERY (\op. ~is_label_operand op) i.inst_operands` by
    (qpat_assum `MEM i.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
     gvs[inst_shape_ok_def, label_positions_ok_def]) >>
  `!nm g. lookup_function nm unit.cu_context.ctx_functions = SOME g ==> wf_function g` by
    metis_tac[lookup_function_MEM] >>
  drule ptr_raw_reachable_frame >> strip_tac >>
  drule_all scfg_frame_reachable_entry_root >> strip_tac >>
  `IS_SOME (eval_operands i.inst_operands u)` by
    (simp[eval_operands_IS_SOME_EVERY, EVERY_MEM] >> gen_tac >> strip_tac >>
     Cases_on `op` >> simp[eval_operand_def]
     >- (`i.inst_opcode <> PHI` by fs[MEM] >>
         metis_tac[scfg_frame_operand_defined]) >>
     qpat_assum `EVERY _ i.inst_operands` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then drule >> simp[stackPlanTypesTheory.is_label_operand_def]) >>
  qpat_x_assum `~inst_create_size_ok i u` mp_tac >>
  simp[venomRunBoundedTheory.inst_create_size_ok_def] >> strip_tac >>
  qpat_x_assum `MEM i.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, inst_wf_def,
    LENGTH_EQ_NUM_compute, eval_operands_IS_SOME_EVERY, exec_create_abort_iff,
    optionTheory.IS_SOME_EXISTS] >>
  Cases_on `u.vs_call_ctx.cc_static` >> gvs[exec_create_abort_iff]
QED

Theorem endpoint_create_abort_before_cut[local]:
  (!rq rqs. record_request rq rqs = rqs ++ [rq]) /\
  unit_wf unit /\ o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\
  run_pipeline_stages rp o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  (!j. j < LENGTH o1_fn_passes ==>
    ctx_pass_stage rp (EL j o1_fn_passes) (o1_walk_view rp j) (stage j) (stage (SUC j))) /\
  (!j. j <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage j)) /\
  (!j. j <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row j) (stage j).ctx_functions) /\
  dead_wf D /\ o1_initial_state_ok v7 /\ v7.vs_fmp = v7.vs_initial_fmp /\
  code_layout_valid v7 /\ fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) v7 /\
  vi = (v7 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
  clip = (vi with vs_outcomes := TAKE (k - LENGTH vi.vs_requests) vi.vs_outcomes) /\
  o1_inv D 0 (stage 0) clip /\ raw_safe_rq_upto D 0 k unit.cu_context vi /\
  k < LENGTH v7.vs_outcomes /\
  raw_reachable v7 (stage 7) fn7 create (stop with vs_gas_readings := ws) /\
  MEM create.inst_opcode [CREATE; CREATE2] /\ LENGTH stop.vs_requests <= k /\
  ~stop.vs_call_ctx.cc_static /\
  step_inst 0 (stage 7) create stop = Abort ExHalt_abort (halt_state (set_returndata [] stop)) /\
  raw_reachable vi unit.cu_context fn inst s /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel unit.cu_context inst s = OK post /\ k < LENGTH post.vs_requests ==>
  F
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `raw_reachable v7 _ _ _ _` (fn reach =>
    qpat_assum `!rq rqs. record_request rq rqs = _`
      (strip_assume_tac o MATCH_MP (SPEC_ALL raw_reachable_recorded_oracle_drop) o C CONJ reach)) >>
  `stop.vs_outcomes <> []` by (fs[DROP_EQ_NIL] >> decide_tac) >>
  `~inst_create_size_ok create stop` by
    (qpat_assum `MEM create.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) [])
     >- (drule_all step_inst_create_abort >> strip_tac >>
         gvs[venomRunBoundedTheory.inst_create_size_ok_def] >> metis_tac[])
     >> drule_all step_inst_create2_abort >> strip_tac >>
     gvs[venomRunBoundedTheory.inst_create_size_ok_def] >> metis_tac[]) >>
  `fixed_region_reserved 0 unit.cu_context` by simp[ptrDisciplineTheory.fixed_region_reserved_def] >>
  `LENGTH (stop with vs_gas_readings := ws).vs_requests <= k /\
   ~inst_create_size_ok create (stop with vs_gas_readings := ws)` by
    simp[inst_create_size_ok_gas_readings] >>
  mp_tac (Q.INST [`lo` |-> `0`, `i` |-> `create`, `fn` |-> `fn7`,
    `t` |-> `stop with vs_gas_readings := ws`] (SPEC_ALL oversized_create_walk)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`f`,`j`,`u`] (map_every assume_tac o CONJUNCTS)) >>
  `vi.vs_vars = FEMPTY /\ ~vi.vs_halted` by fs[o1_initial_state_ok_def] >>
  drule_all endpoint_oversized_source_create_abort >> strip_tac >>
  `EVERY wf_function unit.cu_context.ctx_functions` by
    fs[unit_wf_def, venom_wf_def, EVERY_MEM] >>
  `j.inst_opcode <> INVOKE` by fs[MEM] >>
  drule_all raw_reachable_abort_step_requests_bound >> simp[] >> decide_tac
QED

fun replay_create_abort_before_cut src_fn create stop =
  `F` suffices_by simp[] >>
  `~(^stop).vs_call_ctx.cc_static` by
    (qpat_assum `ev_reachable orc vs0 (stage 7) p d ^src_fn ^create ^stop`
       (mp_tac o MATCH_MP (SPEC_ALL inv_ev_reachable_call_ctx)) >>
     simp[]) >>
  `step_inst 0 (stage 7) ^create ^stop =
    Abort ExHalt_abort (halt_state (set_returndata [] ^stop))` by
    (qpat_assum `MEM (^create).inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
     qpat_assum `ev_step orc p d 0 (stage 7) ^create ^stop = _` mp_tac >>
     qpat_assum `(^create).inst_opcode = _` (fn op_eq =>
       simp_tac (srw_ss()) [op_eq, ev_step_ordinary])) >>
  `o1_initial_state_ok v7 /\ v7.vs_fmp = v7.vs_initial_fmp /\
   code_layout_valid v7 /\ fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) v7 /\
   clip = (vs with vs_outcomes := TAKE (k - LENGTH vs.vs_requests) vs.vs_outcomes) /\
   k < LENGTH v7.vs_outcomes` by
    (map_every (fn pat => qpat_assum pat mp_tac)
       [`v7 = vs0 with vs_gas_readings := _`,
        `vs = v7 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>`,
        `short = TAKE _ _`, `clip = vs with vs_outcomes := short`,
        `o1_initial_state_ok vs0`, `vs0.vs_fmp = vs0.vs_initial_fmp`,
        `code_layout_valid vs0`, `fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs0`,
        `vs0.vs_outcomes = MAP SND (call_trace es0)`, `k < LENGTH (call_requests es0)`] >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[o1_initial_state_ok_def, lowerDloadDefsTheory.code_layout_valid_def,
          fmp_variant_room_def, call_requests_def] >> rpt strip_tac >> gvs[]) >>
  mp_tac (Q.INST [`rp` |-> `rpolicy`, `supply` |-> `t`, `entry` |-> `nm`,
    `vi` |-> `vs`, `fn7` |-> `^src_fn`,
    `create` |-> `^create`, `stop` |-> `^stop`] (SPEC_ALL endpoint_create_abort_before_cut)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  simp_tac bool_ss [];

fun choose_named [] use th = use th
  | choose_named (name::names) use th =
      let val (bound,_) = dest_exists (concl th)
      in X_CHOOSE_THEN (mk_var (name,type_of bound)) (choose_named names use) th end

fun fixed_native_tape path block =
  `!cut_fuel. N <= cut_fuel ==>
    ?extra. keys = MAP FST (trace_gas (trace_blocks [] 0 cut_fuel (stage 7) root_sf
      (root_entry with vs_gas_readings := raw ++ [0w]))) ++ extra` by
    (qx_gen_tac `cut_fuel` >> strip_tac >>
     `~(?u. SND (rooted_eval cut_fuel (stage 7) levels
       (root_entry with vs_gas_readings := gs ++ (gr ++ [0w]))) = OK u)` by
       (strip_tac >>
        qpat_assum `!cut_fuel gs tail. N <= cut_fuel /\ LIST_REL _ Mcut gs ==> _`
          (qspecl_then [`cut_fuel`, `gs`, `gr ++ [0w]`] mp_tac) >>
        (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
        qpat_assum `SND (rooted_eval cut_fuel _ _ _) = OK _`
          (fn eq => PURE_REWRITE_TAC [eq]) >>
        simp[NoAsms] >>
        disch_then (map_every assume_tac o CONJUNCTS) >>
        qpat_assum `~(?native_fuel u. N <= native_fuel /\ rooted_eval native_fuel _ _ _ = (Ecut,OK u))` mp_tac >>
        simp_tac bool_ss [NOT_EXISTS_THM] >>
        disch_then (qspecl_then [`cut_fuel`, `u`] mp_tac) >>
        map_every (fn pat => qpat_assum pat mp_tac)
          [`N <= cut_fuel`, `gs ++ (gr ++ [0w]) = raw ++ [0w]`,
           `SND (rooted_eval cut_fuel _ _ _) = OK u`,
           `FST (rooted_eval cut_fuel _ _ _) = Ecut`] >>
        POP_ASSUM_LIST (K all_tac) >>
        simp_tac (srw_ss()) [APPEND_ASSOC] >> metis_tac[pairTheory.PAIR]) >>
     mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`,
       `packet` |-> `(j,obs)`, `a` |-> path, `e` |-> block,
       `q8` |-> `JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8`,
       `fuel` |-> `cut_fuel`, `tail` |-> `gr ++ [0w]`,
       `paths` |-> `MAP (\(ai,ds,ei,qi,zi). ai) cuts`,
       `r` |-> `SND (rooted_eval cut_fuel (stage 7) levels
           (root_entry with vs_gas_readings := gs ++ (gr ++ [0w])))`]
        (INST [mk_var ("row_order", ``:num list``) |-> mk_var ("retained_order", ``:num list``),
          mk_var ("hin", ``:venom_state``) |-> mk_var ("in_state", ``:venom_state``),
          mk_var ("row_count", ``:num``) |-> mk_var ("retained_count", ``:num``)]
          request_cut_packet_frontier_keys)) >>
     (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY REFL_TAC >>
       disj1_tac >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (CONJUNCTS_THEN2 (K all_tac)
       (CONJUNCTS_THEN2 (K all_tac) (qx_choose_then `native_extra` assume_tac))) >>
     qexists_tac `native_extra ++ kr` >>
     map_every (fn pat => qpat_assum pat mp_tac)
       [`keys = Kcut ++ kr`, `Kcut = _ ++ native_extra`, `gs ++ (gr ++ [0w]) = raw ++ [0w]`] >>
     POP_ASSUM_LIST (K all_tac) >> simp_tac (srw_ss()) [APPEND_ASSOC]) >>
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `v` |-> `vs0`,
    `lbl` |-> `lbl7`, `success` |-> `F`, `tail` |-> `[0w]`,
    `q8` |-> `JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8`]
    request_cut_packet_root_oracle) >>
  (impl_tac >- (simp_tac bool_ss [] >>
    rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `keys`]))) >>
  qpat_assum `Abbrev (orc = _)` (fn th =>
    PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def, focus_gas_oracle_def] th)]) >>
  simp_tac bool_ss [] >> strip_tac

Theorem request_cut_trace_visit_raw[local]:
  EVERY wf_function C.ctx_functions /\
  joint_trace vs0 C q0 evs qs qlast /\ j <= LENGTH evs /\
  EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
  raw_reachable vs0 C fn inst s
Proof
  metis_tac[joint_trace_reachable_at, joint_config_raw]
QED

Theorem request_cut_trace_before_memory_failure[local]:
  EVERY wf_function C.ctx_functions /\
  joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\
  joint_trace vs0 C q1 evs' qs' q' /\
  ~lowered_mem_ok eom (w2n s.vs_initial_fmp) C fn inst s /\
  j <= LENGTH evs' /\
  (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
    i < j /\ EL i (q1::qs') = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
    lowered_mem_ok eom (w2n s1.vs_initial_fmp) C fn1 inst1 s1) ==>
  j <= LENGTH evs
Proof
  strip_tac >> CCONTR_TAC >>
  `LENGTH evs < j /\ LENGTH evs <= LENGTH evs'` by decide_tac >>
  qpat_assum `joint_trace vs0 C q0 evs qs _`
    (assume_tac o MATCH_MP joint_trace_endpoint) >>
  qspecl_then [`LENGTH (evs:origin_event option list)`, `q0`, `evs`, `qs`,
    `JointConfig stk PG G tn fn inst s oms om hs h`, `q1`, `evs'`, `qs'`, `q'`]
    mp_tac (Q.INST [`C` |-> `C:venom_context`] cut_joint_trace_execution_agrees) >>
  impl_tac >- simp[] >>
  Cases_on `EL (LENGTH evs) (q1::qs')` >>
  simp[] >> rpt strip_tac >>
  metis_tac[]
QED

Theorem cut_index_before_recorded_stop[local]:
  EVERY wf_function C.ctx_functions /\
  joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\
  joint_trace vs0 C q1 evs' qs' q' /\
  k < LENGTH s.vs_requests /\
  j <= LENGTH evs' /\
  EL j (q1::qs') = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
  request_cut k s1 ==>
  j < LENGTH evs
Proof
  strip_tac >> CCONTR_TAC >>
  `LENGTH evs <= j /\ LENGTH evs <= LENGTH evs'` by decide_tac >>
  qpat_assum `joint_trace vs0 C q0 evs qs _`
    (assume_tac o MATCH_MP joint_trace_endpoint) >>
  qspecl_then [`LENGTH (evs:origin_event option list)`, `q0`, `evs`, `qs`,
    `JointConfig stk PG G tn fn inst s oms om hs h`, `q1`, `evs'`, `qs'`, `q'`]
    mp_tac (Q.INST [`C` |-> `C:venom_context`] cut_joint_trace_execution_agrees) >>
  impl_tac >- simp[] >>
  Cases_on `EL (LENGTH evs) (q1::qs')` >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `EL (LENGTH evs) (q1::qs') =
    JointConfig mstk mPG mG mtn mfn mi mid moms mom mhs mh` >>
  `mid.vs_requests <<= s1.vs_requests` by
    (mp_tac (Q.INST [`q0` |-> `q1`, `es` |-> `evs'`, `qs` |-> `qs'`, `q` |-> `q'`,
       `j` |-> `j:num`, `k` |-> `LENGTH (evs:origin_event option list)`,
       `stk` |-> `mstk`, `PG` |-> `mPG`, `G` |-> `mG`, `tn` |-> `mtn`,
       `fn` |-> `mfn`, `inst` |-> `mi`, `s` |-> `mid`, `oms` |-> `moms`,
       `om` |-> `mom`, `hs` |-> `mhs`, `h` |-> `mh`,
       `stk'` |-> `stk1`, `PG'` |-> `PG1`, `G'` |-> `G1`, `tn'` |-> `tn1`,
       `fn'` |-> `fn1`, `inst'` |-> `inst1`, `t` |-> `s1`, `oms'` |-> `oms1`,
       `om'` |-> `om1`, `hs'` |-> `hs1`, `h'` |-> `h1`]
       (SPEC_ALL joint_trace_requests_prefix)) >> simp[]) >>
  drule_then assume_tac IS_PREFIX_LENGTH >>
  rpt disch_tac >> fs[request_cut_def] >> decide_tac
QED

Theorem request_cut_plain_trace_guards[local]:
  EVERY wf_function C.ctx_functions /\
  code_end_offset_ok (\ctx fn i s.
    raw_reachable vs0 ctx fn i s /\ request_cut k s /\ ~in_static_abort_prefix fn s) C /\
  joint_trace vs0 C q0 evs qs qlast /\ j <= LENGTH evs /\
  EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  request_cut k s /\ ~in_static_abort_prefix fn s ==>
  code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s) C
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac request_cut_trace_visit_raw >>
  fs[code_end_offset_ok_def] >>
  rpt strip_tac >> gvs[] >>
  first_x_assum irule >>
  qexistsl_tac [`dst`,`fn`,`inst`,`s`,`sz`,`x`] >> simp[]
QED

fun finish_recording source_fn =
  `LENGTH s7.vs_requests = k /\ k < LENGTH u.vs_requests /\
   t9.vs_outcomes = s7.vs_outcomes /\ u9.vs_requests = u.vs_requests` by
    (map_every (fn pat => qpat_assum pat mp_tac)
      [`s7.vs_requests = t8.vs_requests`, `LENGTH t8.vs_requests = k`,
       `u.vs_requests = u8.vs_requests`, `u8.vs_requests = u9.vs_requests`,
       `s7.vs_outcomes = t8.vs_outcomes`, `t8.vs_outcomes = t9.vs_outcomes`,
       `k < LENGTH u9.vs_requests`] >>
     POP_ASSUM_LIST (K all_tac) >> simp_tac (srw_ss()) []) >>
  `!fn i t. raw_reachable vs0 (stage 8) fn i t /\ LENGTH t.vs_requests <= k /\
    ~in_static_abort_prefix fn t ==> ?p d. ev_reachable orc vs0 (stage 8) p d fn i
      (t with vs_gas_readings := vs0.vs_gas_readings)` by
    (qpat_assum `!fn i s. raw_reachable vs0 (stage 8) fn i s /\ LENGTH s.vs_requests <= k ==> _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  `clip = (vs with vs_outcomes := TAKE (k - LENGTH vs.vs_requests) vs.vs_outcomes) /\
   clip7 = (v7 with vs_outcomes := TAKE (k - LENGTH v7.vs_requests) v7.vs_outcomes)` by
    (map_every (fn pat => qpat_assum pat (fn eq => PURE_REWRITE_TAC [eq]))
      [`clip = (vs with vs_outcomes := short)`,
       `clip7 = (v7 with vs_outcomes := short)`,
       `short = TAKE (k - LENGTH vs0.vs_requests) vs0.vs_outcomes`,
       `vs = _`, `v7 = _`] >>
     simp_tac (srw_ss()) []) >>
  `EVERY wf_function (stage 9).ctx_functions` by
    (qpat_assum `!i. i <= 9 ==> EVERY wf_function (stage i).ctx_functions`
      (qspec_then `9` mp_tac) >> simp_tac (srw_ss()) []) >>
  `max_live_eom (stage 9) = SOME eom` by
    (qpat_assum `max_live_eom (stage 9) = max_live_eom (stage 7)`
       (fn eq => PURE_REWRITE_TAC [eq]) >>
     first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`rp` |-> `rpolicy`, `supply` |-> `t`, `entry` |-> `nm`,
    `filling` |-> `raw ++ [0w]`, `vi` |-> `vs`, `i` |-> `inst`, `u` |-> `post`,
    `f7` |-> source_fn, `i7` |-> `i8`, `fuel7` |-> `0`, `u7` |-> `u`,
    `s9` |-> `t9`, `fuel9` |-> `record_fuel`]
    (PURE_REWRITE_RULE [IMP_CLAUSES]
      (Q.INST [`guarded` |-> `T`] request_cut_recording_through_o1))) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq => PURE_REWRITE_TAC [eq]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  `EVERY wf_function out.po_unit.cu_context.ctx_functions` by
    (qpat_assum `stage 9 = out.po_unit.cu_context`
       (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
     first_assum ACCEPT_TAC) >>
  `o1_ctx_shape (stage 9)` by
    (qpat_assum `!i. i <= 9 ==> o1_ctx_shape (stage i) /\ _`
      (fn th => simp_tac (srw_ss()) [Q.SPEC `9` th])) >>
  `generate_context_plan (stage 9) = SOME cpl` by
    (qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq => PURE_REWRITE_TAC [eq]) >>
     first_assum ACCEPT_TAC) >>
  `!m. m < LENGTH evs9 ==>
    case EL m (q90::qs9) of JointConfig fs pg gl tn f i u os om hs hist =>
      lowered_mem_ok eom (w2n u.vs_initial_fmp) (stage 9) f i u` by
    (mp_tac (Q.INST [`C` |-> `stage 9`, `q0` |-> `q90`, `evs` |-> `evs9`,
        `qs` |-> `qs9`, `n` |-> `LENGTH (evs9:origin_event option list)`,
        `q` |-> `JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9`]
       joint_trace_lowered_mem_ok_before) >>
     impl_tac >-
       (asm_simp_tac (srw_ss()) [] >> qx_gen_tac `m` >> strip_tac >>
        qpat_assum `!m. m < LENGTH evs9 ==> align m <= j /\ _`
          (qspec_then `m` (drule_then mp_tac)) >>
        Cases_on `EL (align m) (q80::qs8)` >>
        Cases_on `EL m (q90::qs9)` >>
        simp[] >> strip_tac >> asm_rewrite_tac[]) >>
     disch_then ACCEPT_TAC) >>
  qexists_tac `eom` >> conj_tac
  >- (qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
      first_assum ACCEPT_TAC) >>
  let
    val introduce_visit =
      qx_genl_tac [`qt`,`et`,`ct`,`visit_last`,`ji`,`stkT`,`visit_guards`,`visit_global`,`visit_taint`,
                   `fnT`,`instT`,`sT`,`omsT`,`omT`,`hsT`,`histT`] >>
      disch_then (map_every assume_tac o CONJUNCTS)
  in
    conj_tac
    >- (qpat_assum `stage 9 = out.po_unit.cu_context`
          (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
        introduce_visit >> disj1_tac >>
        `ji < LENGTH evs9` by
          (mp_tac (Q.INST [`C` |-> `stage 9`, `q0` |-> `q90`, `evs` |-> `evs9`,
            `qs` |-> `qs9`, `stk` |-> `stk9`, `PG` |-> `PG9`, `G` |-> `G9`,
            `tn` |-> `tn9`, `fn` |-> `fn9`, `inst` |-> `inst9`, `s` |-> `s9`,
            `oms` |-> `oms9`, `om` |-> `om9`, `hs` |-> `hs9`, `h` |-> `hist9`,
            `q1` |-> `qt`, `evs'` |-> `et`, `qs'` |-> `ct`, `q'` |-> `visit_last`,
            `j` |-> `ji:num`, `stk1` |-> `stkT`, `PG1` |-> `visit_guards`,
            `G1` |-> `visit_global`, `tn1` |-> `visit_taint`, `fn1` |-> `fnT`,
            `inst1` |-> `instT`, `s1` |-> `sT`, `oms1` |-> `omsT`, `om1` |-> `omT`,
            `hs1` |-> `hsT`, `h1` |-> `histT`] cut_index_before_recorded_stop) >>
           impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
           disch_then ACCEPT_TAC) >>
        qpat_assum `!m. m < LENGTH evs9 ==> case EL m (q90::qs9) of _ => _`
          (qspec_then `ji` mp_tac) >>
        mp_tac (Q.INST [`C` |-> `stage 9`]
          (Q.SPECL [`ji`,`q90`,`evs9`,`qs9`,
             `JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9`,
             `qt`,`et`,`ct`,`visit_last`] cut_joint_trace_execution_agrees)) >>
        impl_tac >- (asm_rewrite_tac [] >> decide_tac) >>
        Cases_on `EL ji (q90::qs9)` >> simp[]) >>
    introduce_visit >>
    mp_tac (Q.INST [`C` |-> `out.po_unit.cu_context`,
      `q0` |-> `qt`, `evs` |-> `et`, `qs` |-> `ct`, `qlast` |-> `visit_last`,
      `j` |-> `ji:num`, `stk` |-> `stkT`, `PG` |-> `visit_guards`, `G` |-> `visit_global`,
      `tn` |-> `visit_taint`, `fn` |-> `fnT`, `inst` |-> `instT`, `s` |-> `sT`,
      `oms` |-> `omsT`, `om` |-> `omT`, `hs` |-> `hsT`, `h` |-> `histT`]
      request_cut_plain_trace_guards) >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
    disch_then ACCEPT_TAC
  end

Theorem request_cut_joint_trace_raw[local]:
  EVERY wf_function C.ctx_functions /\
  joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs hist) ==>
  raw_reachable vs0 C fn inst s
Proof
  strip_tac >> drule_then strip_assume_tac joint_trace_reachable >>
  metis_tac[joint_config_raw]
QED

val request_cut_setup_own =
  mp_tac focus_own_finalizer_setup >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
    disch_tac >> qpat_assum `fin = asm_opt_finalizer ==> label_flow_own_ok _ /\ _`
      (drule_then (fn th =>
        ACCEPT_TAC (LIST_CONJ (List.take (CONJUNCTS th, 4))))))) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
    (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l))` by
    fs[codegen_asm_entry_rel_reloc_def] >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  `code_labels_agree prog (lo_reloc prog prog')` by simp[lo_reloc_code_labels_agree] >>
  `!l. MEM (AsmDataHeader l) prog ==> IS_SOME (FLOOKUP (lo_reloc prog prog') l)` by
    (`fin = K SOME \/ fin = asm_opt_finalizer` by fs[accepted_finalizers_def] >>
     pop_assum strip_assume_tac
     >- (`prog' = prog` by fs[combinTheory.K_THM] >>
         qpat_assum `prog' = prog` SUBST1_TAC >> rpt strip_tac >>
         simp[lo_reloc_refl, FLOOKUP_DEF, compute_label_offsets_def,
              asmToBytecodeProofsTheory.clo_step_eq] >>
         irule asmSymBridgeTheory.clo_FDOM >> simp[]) >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `fin = asm_opt_finalizer ==> focus_s7_symbolic_context_own _ _ _ /\ _`
       (drule_then (qspec_then `l` mp_tac o REWRITE_RULE [asm_data_env_lo_ok_def] o cj 3)) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >> simp[]) >>
  `fin = asm_opt_finalizer ==>
    focus_s7_symbolic_context_own T out.po_unit prog /\
    asm_data_env_lo_ok (lo_reloc prog prog') prog (asm_data_env prog' vs0.vs_code)
      vs0.vs_code` by
    (disch_tac >>
     qpat_assum `fin = asm_opt_finalizer ==> focus_s7_symbolic_context_own _ _ _ /\ _`
       (drule_then (fn th => ACCEPT_TAC (CONJ (cj 1 th) (cj 3 th))))) >>
  `fin = asm_opt_finalizer ==> focus_s7_symbolic_context_own T out.po_unit prog` by
    (disch_tac >> first_x_assum (drule_then (ACCEPT_TAC o cj 1))) >>
  mp_tac focus_own_prefix_budget >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (fn th => assume_tac th >> qx_choose_then `B` assume_tac th) >>
  `fin = asm_opt_finalizer ==>
    !j a. asm_steps (lo_reloc prog prog') (build_offset_to_pc prog)
      prog j (entry_asm_state vs0 es0) = AsmOK a /\
      (?sr. sym_steps_own prog (asm_data_env prog' vs0.vs_code) vs0.vs_code j
        (sym_init (entry_asm_state vs0 es0)) = SymOK sr) ==>
      j <= B /\
      (a.as_pc < LENGTH prog /\ EL a.as_pc prog = AsmOp "GAS" ==>
        a.as_gas_readings <> [])` by
    (disch_tac >> rpt gen_tac >> strip_tac >>
     qpat_assum `!n ast. _ ==> n <= B /\ _` (qspecl_then [`j`,`a`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`max_cost` |-> `B`] focus_own_gas_callback) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then assume_tac >>
  `fin = asm_opt_finalizer ==>
     (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
                ~MEM (Label "code_end") inst.inst_operands) /\
     EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                       ds.ds_items) unit.cu_data_segment /\
     ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                 MEM inst (fn_insts fn) /\
                 MEM (Label "runtime_begin") inst.inst_operands) ==>
      EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment) /\
     LENGTH vs0.vs_data_section < dimword (:256) DIV 2` by
    (disch_tac >>
     qpat_assum `fin = asm_opt_finalizer ==> label_flow_own_ok _ /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT2)));

val request_cut_symbolic_plan_own =
  `fin = asm_opt_finalizer ==>
    sym_steps_own prog (asm_data_env prog' vs0.vs_code) vs0.vs_code asm_fuel
      (sym_init (entry_asm_state vs0 es0)) = SymOK ss /\
    normal_frame_symbolic_plan_own T (lo_reloc prog prog')
      (asm_data_env prog' vs0.vs_code) vs0.vs_code rpolicy out.po_unit cpl prog vs0 es0
      (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) ast ss /\
    focus_s7_symbolic_context_own T out.po_unit prog /\
    asm_data_env_lo_ok (lo_reloc prog prog') prog (asm_data_env prog' vs0.vs_code)
      vs0.vs_code` by
    (qpat_assum `fin = asm_opt_finalizer ==> sym_steps_own _ _ _ _ _ = _ /\ _` mp_tac >>
     qpat_assum `fin = asm_opt_finalizer ==> focus_s7_symbolic_context_own T _ _ /\ asm_data_env_lo_ok _ _ _ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]);

fun own_steps th = PURE_REWRITE_RULE [sym_steps_mode_def, COND_CLAUSES] th;

val request_cut_replay_own =
  BETA_RULE (Q.INST
    [`asm_lo` |-> `lo_reloc prog prog'`,
     `symbolic` |-> `sym_steps_own prog (asm_data_env prog' vs0.vs_code) vs0.vs_code`,
     `frame` |-> `normal_frame_symbolic_plan_own T (lo_reloc prog prog')
       (asm_data_env prog' vs0.vs_code) vs0.vs_code rpolicy out.po_unit cpl prog vs0 es0`]
    focus_stopped_filling_replay_for);

val request_cut_frame_projection_own =
  let
    val projection = valOf (List.find (fn tm =>
      let val (arguments, implication) = strip_forall tm in
        length arguments = 13 andalso is_imp_only implication andalso
        is_exists (rand implication)
      end) (strip_conj (lhand (concl request_cut_replay_own))))
  in
    SUBGOAL_THEN projection assume_tac
    >- (rpt gen_tac >> strip_tac >> drule_all_then ACCEPT_TAC focus_own_frame_projection)
  end;

val discharge_replay_hypotheses =
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (disch_tac >> rpt conj_tac >> first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (qpat_assum `Abbrev (keys = _)`
    (fn eq => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
    first_assum ACCEPT_TAC >> NO_TAC) >>
  qx_gen_tac `gs` >>
  qpat_assum `!gs. ?D f extra. _` (qspec_then `gs` mp_tac) >>
  disch_then (qx_choosel_then [`Ds`, `source_fuel`, `extra`] strip_assume_tac) >>
  qexistsl_tac [`Ds`, `source_fuel`, `extra`] >> asm_rewrite_tac[];

val replay_select =
  disch_then (qx_choosel_then
    [`slots`, `runused`, `resv`, `raw_slots`, `sites`, `unused`, `N`, `root_sf`, `root_tf`, `root_entry`, `lbl7`,
     `q80`, `q90`, `evs8`, `qs8`, `evs9`, `qs9`, `schedules`, `current`, `saved`,
     `asm_fuel`, `ast`, `ss`, `j`, `obs`, `acts`, `blocks`, `calls`, `ms_tab`, `es_tab`, `ks_tab`,
     `rooted_eval`, `p`, `d`,
     `stk8`, `PG8`, `G8`, `tn8`, `fn8`, `inst8`, `s8`, `oms8`, `om8`, `hs8`, `hist8`,
     `stk9`, `PG9`, `G9`, `tn9`, `fn9`, `inst9`, `s9`, `oms9`, `om9`, `hs9`, `hist9`]
    (map_every assume_tac o CONJUNCTS));

val replay_packet_filling =
  qabbrev_tac `keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
      (FST (SND (SND (SND (SND (THE (FLOOKUP acts []))))))))` >>
  `keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
      (FST (SND (SND (SND (SND (THE (FLOOKUP acts []))))))))` by simp[Abbr `keys`] >>
  qexistsl_tac [`slots`, `sites`, `runused`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qx_gen_tac `raw` >> strip_tac >>
  qpat_x_assum `!raw. LIST_REL _ slots raw ==> _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  conj_tac >- (qpat_assum `!raw. LIST_REL _ raw_slots raw ==> _` drule >> simp[]) >>
  conj_tac >- suspend "exit" >>
  qx_genl_tac [`D`, `k`, `vs`, `fn`, `inst`, `s`, `fuel`, `post`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!rq rqs. record_request rq rqs = rqs ++ [rq]` by simp[record_request_def] >>
  `raw_variant fmp vs vs0` by simp[raw_variant_def, gas_variant_def, venom_state_component_equality] >>
  `unit_wf unit` by
    (qpat_assum `o1PipelineCorrect$o1_pipeline _ _ = _`
       (mp_tac o MATCH_MP o1_driver_runs o REWRITE_RULE [o1PipelineCorrectTheory.o1_pipeline_def]) >>
     simp[]) >>
  `EVERY wf_function unit.cu_context.ctx_functions` by
    (drule o1_source_unit_ok_ctx_shape >> simp[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
     metis_tac[]);

val replay_clipped =
  `LENGTH o1_fn_passes = 9` by simp[o1_fn_passes_def] >>
  `stage (LENGTH o1_fn_passes) = out.po_unit.cu_context` by
    (qpat_assum `LENGTH o1_fn_passes = 9` (fn eq => PURE_REWRITE_TAC [eq]) >>
     first_assum ACCEPT_TAC) >>
  `fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs0` by
    (qpat_assum `stage (LENGTH o1_fn_passes) = out.po_unit.cu_context`
       (fn eq => PURE_REWRITE_TAC [eq]) >>
     first_assum ACCEPT_TAC) >>
  `!i. i < LENGTH o1_fn_passes ==> ctx_pass_stage rpolicy (EL i o1_fn_passes)
      (o1_walk_view rpolicy i) (stage i) (stage (SUC i))` by simp[] >>
  `!i. i <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage i)` by
    (qpat_assum `LENGTH o1_fn_passes = 9` (fn eq => PURE_REWRITE_TAC [eq]) >>
     qpat_assum `!i. i <= 9 ==> o1_ctx_shape (stage i) /\ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  `!i. i <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row i) (stage i).ctx_functions` by
    (qpat_assum `LENGTH o1_fn_passes = 9` (fn eq => PURE_REWRITE_TAC [eq]) >>
     qpat_assum `!i. i <= 9 ==> o1_ctx_shape (stage i) /\ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  `v7 = vs0 with vs_gas_readings := raw ++ [0w]` by simp[Abbr `v7`] >>
  `vs = v7 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>` by
    (qpat_assum `vs = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     qpat_assum `v7 = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     simp_tac (srw_ss()) [venom_state_component_equality]) >>
  `o1_safe_upto Ds lo (MIN (LENGTH (markf (raw ++ [0w]))) (LENGTH (raw ++ [0w])))
    unit.cu_context vs` by
    (qpat_assum `vs = (vs0 with <|vs_gas_readings := raw ++ [0w];
      vs_fmp := fmp; vs_initial_fmp := fmp|>)` (fn eq => PURE_REWRITE_TAC [eq]) >>
     first_assum ACCEPT_TAC) >>
  `short = TAKE (k - LENGTH vs0.vs_requests) vs0.vs_outcomes /\
   clip = (vs with vs_outcomes := short) /\ clip7 = (v7 with vs_outcomes := short)` by
    simp[Abbr `short`, Abbr `clip`, Abbr `clip7`] >>
  mp_tac (Q.INST [`rp` |-> `rpolicy`, `supply` |-> `t`, `entry` |-> `nm`,
    `rds` |-> `raw ++ [0w]`, `w7` |-> `v7`, `w` |-> `vs`,
    `i` |-> `inst`, `vi` |-> `clip`, `v7` |-> `clip7`, `reserve` |-> `lo`,
    `n` |-> `MIN (LENGTH ((markf:256 word list -> 'a list) (raw ++ [0w]))) (LENGTH (raw ++ [0w]))`]
    (PURE_REWRITE_RULE [IMP_CLAUSES]
      (Q.INST [`guarded` |-> `T`] request_cut_pre_dft))) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 (qx_choose_then `eom` (map_every assume_tac o CONJUNCTS)) assume_tac))) >>
  qabbrev_tac `orc = focus_gas_oracle obs keys raw` >>
  qabbrev_tac `trace8 = trace_blocks [] 0 N (stage 8) root_tf root_entry` >>
  suspend "stopped";

val replay_stopped =
  `o1_ctx_shape (stage 7) /\ o1_ctx_shape (stage 8)` by
    (qpat_assum `!i. i <= 9 ==> o1_ctx_shape (stage i) /\ _`
      (fn th => simp_tac (srw_ss()) [Q.SPEC `7` th, Q.SPEC `8` th])) >>
  `EVERY wf_function (stage 7).ctx_functions /\
   EVERY wf_function (stage 8).ctx_functions /\ EVERY wf_function (stage 9).ctx_functions` by
    (qpat_assum `!i. i <= 9 ==> EVERY wf_function (stage i).ctx_functions`
       (fn wf => simp[Q.SPEC `7` wf, Q.SPEC `8` wf, Q.SPEC `9` wf])) >>
  qpat_x_assum `?align old_cursors old_asm old_sym costs. LENGTH costs = LENGTH evs9 /\ _`
    (qx_choosel_then [`align`, `old_cursors`, `old_asm`, `old_sym`, `costs`]
       (map_every assume_tac o CONJUNCTS)) >>
  `!h. h < LENGTH evs9 ==> align h <= LENGTH evs8 /\
      ?packet. cfg_norm_joint_cursors (stage 8) (stage 9) packet
        (EL (align h) (q80::qs8)) (EL h (q90::qs9))` by
    (qx_gen_tac `h` >> strip_tac >>
     qpat_assum `!k. k < LENGTH evs9 ==> _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     conj_tac >- (qpat_assum `j = LENGTH evs8` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
                  first_assum ACCEPT_TAC) >>
     qexists_tac `old_cursors h` >> first_assum ACCEPT_TAC) >>
  `keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
    (FST (SND (SND (SND (SND (THE (FLOOKUP acts []))))))))` by simp[Abbr `keys`] >>
  `ALL_DISTINCT (MAP FST obs)` by
    (drule_all request_cut_packet_mask_observations >>
     disch_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)) >>
  `trace8 = trace_context N (stage 8) vs0` by
    simp[Abbr `trace8`, trace_context_def, trace_function_def] >>
  `LENGTH evs8 < LENGTH trace8 /\
   obs = trace_gas (TAKE (LENGTH evs8) trace8)` by
    (qpat_assum `j = LENGTH evs8` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!i. i < LENGTH evs8 ==>
    ?p d f inst u stk PG G tn oms om hs hist.
      EL i trace8 = ((p,d,inst.inst_id),f,inst,u) /\
      EL i (q80::qs8) = JointConfig stk PG G tn f inst u oms om hs hist` by
    (qx_gen_tac `h_idx` >> strip_tac >>
     qpat_assum `j = LENGTH evs8` (fn eq =>
       qpat_assum `!h. h < j ==> ?a e tf inst visit_state stk PG G tn oms om hs hist. _`
         (mp_tac o Q.SPEC `h_idx` o PURE_REWRITE_RULE [eq])) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qx_choosel_then
       [`hh_p`, `hh_d`, `hh_f`, `hh_i`, `hh_u`, `hh_stk`, `hh_PG`, `hh_G`,
        `hh_tn`, `hh_oms`, `hh_om`, `hh_hs`, `hh_hist`]
       (map_every assume_tac o CONJUNCTS)) >>
     qexistsl_tac [`hh_p`, `hh_d`, `hh_f`, `hh_i`, `hh_u`, `hh_stk`, `hh_PG`,
       `hh_G`, `hh_tn`, `hh_oms`, `hh_om`, `hh_hs`, `hh_hist`] >>
     conj_tac >- (
       qpat_assum `EL h_idx (TAKE (LENGTH evs8) trace8) = _` mp_tac >>
       qpat_assum `h_idx < LENGTH evs8` mp_tac >>
       simp_tac (srw_ss()) [EL_TAKE]) >>
     first_assum ACCEPT_TAC) >>
  (fn (asms, goal) =>
    SUBGOAL_THEN ``k < LENGTH s9.vs_requests \/ ^goal``
      (DISJ_CASES_THEN2 assume_tac ACCEPT_TAC) (asms, goal))
  >- (Cases_on `?a post8. MEM inst8.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
      step_inst (N - d) (stage 8) inst8 s8 = Abort a post8`
     >- (qpat_x_assum `?a post8. MEM _ _ /\ _`
          (qx_choosel_then [`ab`, `post8`] strip_assume_tac) >>
         request_cut_symbolic_plan_own >>
         mp_tac (Q.INST [`rp` |-> `rpolicy`, `unit` |-> `out.po_unit`, `es` |-> `es0`,
           `C` |-> `unit.cu_context`, `C8` |-> `stage 8`, `n` |-> `asm_fuel`,
           `m` |-> `N - d`, `s8'` |-> `post8`, `fuel` |-> `fuel`,
           `q9` |-> `JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9`,
           `planner_base` |-> `vs0 with <|vs_call_entry_fmp := n2w cpl.cp_initial_fmp;
                                       vs_return_pc_token := 0w; vs_inst_idx := 0|>`]
           (own_steps request_cut_stopped_assert_crossed_own)) >>
         (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY REFL_TAC >>
            qpat_assum `stage 9 = out.po_unit.cu_context` (SUBST1_TAC o SYM) >>
            first_assum ACCEPT_TAC)) >>
         disch_then (fn th => disj1_tac >> ACCEPT_TAC th)) >>
     suspend "other_stop") >>
  `k < LENGTH s8.vs_requests` by
    (drule cfg_norm_joint_cursor_execution_frame >> strip_tac >>
     qpat_assum `execution_frame s8 = execution_frame s9`
       (mp_tac o Q.AP_TERM `\s. s.vs_requests`) >> simp[execution_frame_def]) >>
  mp_tac (Q.INST [`C8` |-> `stage 8`, `v` |-> `vs0`, `q0` |-> `q80`,
    `evs` |-> `evs8`, `qs` |-> `qs8`, `tr` |-> `trace8`, `end8` |-> `s8`,
    `f` |-> `fn8`, `inst` |-> `inst8`, `stk` |-> `stk8`, `PG` |-> `PG8`,
    `G` |-> `G8`, `tn` |-> `tn8`, `oms` |-> `oms8`, `om` |-> `om8`,
    `hs` |-> `hs8`, `hist` |-> `hist8`, `filling` |-> `ZIP (keys,raw)`]
    request_cut_observed_cover) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  qpat_assum `Abbrev (orc = _)` (fn eq =>
    PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def, focus_gas_oracle_def] eq)]) >>
  disch_then assume_tac >>
  mp_tac (Q.INST [`C8` |-> `stage 8`, `C9` |-> `stage 9`,
    `f8` |-> `fn8`, `i8` |-> `inst8`, `end8` |-> `s8`,
    `f9` |-> `fn9`, `i9` |-> `inst9`, `end9` |-> `s9`]
    request_cut_cfg_retained_row) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then
    [`cross`, `stk`, `PG`, `G`, `tn`, `f8`, `i8`, `t8`, `oms`, `om`, `hs`,
     `hist`, `record_fuel`, `u8`, `f9`, `i9`, `t9`, `u9`] strip_assume_tac) >>
  `align cross < j` by simp[] >>
  qpat_assum `!h. h < j ==> ?a e tf inst visit_state stk PG G tn oms om hs hist. _`
    (qspec_then `align cross` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`a`, `e`, `tf`, `visit_inst`, `visit_state`, `visit_stk`,
    `visit_PG`, `visit_G`, `visit_tn`, `visit_oms`, `visit_om`, `visit_hs`, `visit_hist`]
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (choose_named
        ["sf", "inc", "entry", "order", "res", "nrest", "bb", "bt", "ps", "xs", "ys",
         "retained_order", "in_state", "h0", "body_entry", "retained_count", "front", "closed", "brest"]
        (map_every assume_tac o CONJUNCTS))))) >>
  `tf = f8 /\ visit_inst = i8 /\ visit_state = t8` by
    (map_every (fn pat => qpat_assum pat mp_tac)
      [`EL (align cross) (q80::qs8) = JointConfig stk PG G tn f8 i8 t8 oms om hs hist`,
       `EL (align cross) (q80::qs8) =
        JointConfig visit_stk visit_PG visit_G visit_tn tf visit_inst visit_state
          visit_oms visit_om visit_hs visit_hist`] >>
     POP_ASSUM_LIST (K all_tac) >>
     simp_tac bool_ss [joint_config_11] >> metis_tac[]) >>
  `EL (align cross) trace8 =
    ((a,e,i8.inst_id),f8,i8,t8)` by
    (qpat_assum `EL (align cross) (TAKE j trace8) = _` mp_tac >>
     map_every (fn pat => qpat_assum pat mp_tac)
       [`align cross < j`, `tf = f8`, `visit_inst = i8`, `visit_state = t8`] >>
     POP_ASSUM_LIST (K all_tac) >> simp_tac (srw_ss()) [EL_TAKE]) >>
  `align cross < LENGTH trace8 /\ k < LENGTH u8.vs_requests` by
    (conj_tac >-
       (map_every (fn pat => qpat_assum pat mp_tac)
          [`align cross < j`, `j < LENGTH trace8`] >>
        POP_ASSUM_LIST (K all_tac) >> decide_tac) >>
     qpat_assum `u8.vs_requests = u9.vs_requests` (fn eq => PURE_REWRITE_TAC [eq]) >>
     first_assum ACCEPT_TAC) >>
  suspend "historical_root";

val replay_historical_root =
  qpat_x_assum `(inv_memory_observation visit_inst.inst_opcode \/ _) /\
    ~in_revert_forward tf visit_state ==> _` mp_tac >>
  (impl_tac >-
    (conj_tac >- (disj1_tac >> simp[]) >> simp[])) >>
  disch_then (qx_choosel_then [`q`, `z`, `src_inst`, `cuts`, `levels`, `Mcut`, `Ecut`,
    `Kcut`, `mr`, `er`, `kr`] (map_every assume_tac o CONJUNCTS)) >>
  `FLOOKUP acts a = SOME (sf,f8,inc,entry,order,res,nrest)` by
    (qpat_assum `tf = f8` (fn eq =>
      first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
  `visit_state <> s8` by
    (strip_tac >>
     map_every (fn pat => qpat_assum pat mp_tac)
      [`visit_state = t8`, `visit_state = s8`, `LENGTH t8.vs_requests = k`,
       `k < LENGTH s8.vs_requests`] >>
     POP_ASSUM_LIST (K all_tac) >> simp[] >> metis_tac[prim_recTheory.LESS_REFL]) >>
  `q < LENGTH xs /\ EL q xs = i8 /\
   z = DROP (phi_prefix_length bb.bb_instructions) ps ++ TAKE q xs` by
    (qpat_assum `(IS_SOME body_entry /\ _) \/ _`
       (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
     >- simp[] >>
     qpat_assum `visit_state <> s8` mp_tac >>
     qpat_assum `visit_state = s8` (fn eq => simp_tac bool_ss [eq])) >>
  `!cut_fuel gs tail u. N <= cut_fuel /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs /\
    rooted_eval cut_fuel (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail) = (Ecut,OK u) ==>
    ?before after.
      trace_blocks [] 0 cut_fuel (stage 7) root_sf (root_entry with vs_gas_readings := gs ++ tail) =
      before ++ [((a,e,(EL (LENGTH z)
        (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)).inst_id),sf,
        EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions),u)] ++ after /\
      trace_gas before = ZIP (Kcut,gs)` by
    (qx_genl_tac [`cut_fuel`, `gs`, `tail`, `u`] >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!cut_fuel gs tail. N <= cut_fuel /\ LIST_REL _ Mcut gs ==> _`
       (qspecl_then [`cut_fuel`, `gs`, `tail`] mp_tac) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     qpat_assum `rooted_eval cut_fuel _ _ _ = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     simp[NoAsms] >> metis_tac[]) >>
  Cases_on `?native_fuel u. N <= native_fuel /\
    rooted_eval native_fuel (stage 7) levels (root_entry with vs_gas_readings := raw ++ [0w]) = (Ecut,OK u)`
  >- (qpat_x_assum `?native_fuel u. N <= native_fuel /\ rooted_eval native_fuel _ _ _ = _`
       (qx_choosel_then [`native_fuel`, `s7`] strip_assume_tac) >>
      mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`,
        `stopped` |-> `j`, `initial` |-> `vs0`, `lbl` |-> `lbl7`,
        `h` |-> `(align:num -> num) (cross:num)`, `inst` |-> `i8`, `tf` |-> `f8`,
        `t` |-> `t8`, `post8` |-> `u8`, `fuel` |-> `record_fuel`,
        `fuel7` |-> `native_fuel`, `s` |-> `s7`,
        `v7` |-> `vs0 with vs_gas_readings := raw ++ [0w]`,
        `trace8` |-> `trace_blocks [] 0 N (stage 8) root_tf root_entry`,
        `q8` |-> `JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8`]
        (INST [mk_var ("row_order", ``:num list``) |-> mk_var ("retained_order", ``:num list``),
          mk_var ("hin", ``:venom_state``) |-> mk_var ("in_state", ``:venom_state``),
          mk_var ("nseen", ``:num``) |-> mk_var ("retained_count", ``:num``)]
          request_cut_historical_recording)) >>
      (impl_tac >- (
        qpat_assum `Abbrev (trace8 = _)` (fn eq =>
          PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
        qpat_assum `keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e)))) _)`
          (SUBST1_TAC o SYM) >>
        rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
        (REFL_TAC ORELSE (SIMP_TAC bool_ss [record_request_def] >> NO_TAC)))) >>
      disch_then (CONJUNCTS_THEN2 assume_tac
        (CONJUNCTS_THEN2 (qx_choose_then `u` (map_every assume_tac o CONJUNCTS)) assume_tac)) >>
      suspend "join_recording") >>
  suspend "earlier_native_stop";

val replay_join_recording =
  `raw_reachable v7 (stage 7) sf i8 s7` by
    (simp_tac bool_ss [Abbr `v7`] >> first_assum ACCEPT_TAC) >>
  `!p d fn i t. ev_reachable orc vs0 (stage 7) p d fn i t /\ LENGTH t.vs_requests <= k ==>
     ?ws. raw_reachable v7 (stage 7) fn i (t with vs_gas_readings := ws)` by
    (simp_tac bool_ss [Abbr `orc`, focus_gas_oracle_def, Abbr `v7`] >>
     qpat_assum `keys = Kcut ++ kr` (fn eq => PURE_REWRITE_TAC [eq]) >>
     first_assum ACCEPT_TAC) >>
  suspend "join_recording_finish";

val replay_earlier_native_stop =
  `IS_SOME body_entry /\ LENGTH ps <= visit_state.vs_inst_idx /\
   visit_state.vs_inst_idx - LENGTH ps < LENGTH (retained_order:num list) /\
   q = EL (visit_state.vs_inst_idx - LENGTH ps) (retained_order:num list)` by
    (qpat_assum `(IS_SOME body_entry /\ _) \/ _`
       (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
     >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `visit_state <> s8` mp_tac >>
     qpat_assum `visit_state = s8` (fn eq => simp_tac bool_ss [eq])) >>
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `R` |-> `trace8`,
    `stk` |-> `stk8`, `PG` |-> `PG8`, `G` |-> `G8`, `tn` |-> `tn8`,
    `fn` |-> `fn8`, `inst` |-> `inst8`, `st` |-> `s8`, `oms` |-> `oms8`,
    `om` |-> `om8`, `hs` |-> `hs8`, `hist` |-> `hist8`,
    `h` |-> `(align:num -> num) (cross:num)`, `i` |-> `i8`, `tf` |-> `f8`, `t` |-> `t8`]
    focus_packet_visit_row) >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `trace8`]))) >>
  disch_then (qx_choosel_then
    [`row_sf`, `row_inc`, `row_entry`, `row_order`, `row_res`, `row_nrest`, `row_bb`,
     `row_bt`, `row_ps`, `row_xs`, `row_ys`, `row_rho`, `row_in`, `row_h0`, `row_body`,
     `row_count`, `row_front`, `row_closed`, `row_rest`]
    (map_every assume_tac o CONJUNCTS)) >>
  `row_ps = ps /\ row_xs = xs /\ row_rho = (retained_order:num list) /\ row_count = retained_count` by
    (map_every (fn pat => qpat_assum pat mp_tac)
      [`FLOOKUP blocks (a,e) = SOME (bb,bt,ps,xs,ys,(retained_order:num list),in_state,h0,body_entry,retained_count,front,closed,brest)`,
       `FLOOKUP blocks (a,e) =
         SOME (row_bb,row_bt,row_ps,row_xs,row_ys,row_rho,row_in,row_h0,row_body,row_count,
           row_front,row_closed,row_rest)`] >>
     simp_tac (srw_ss()) [] >> metis_tac[]) >>
  qpat_x_assum `(inv_memory_observation i8.inst_opcode \/ _) ==> _` mp_tac >>
  (impl_tac >- (disj1_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`history_entry`, `history_entry_count`, `history_pos`, `retained_q`]
    (map_every assume_tac o CONJUNCTS)) >>
  `retained_q = EL (t8.vs_inst_idx - LENGTH row_ps) row_rho` by
    (qpat_assum `history_pos = t8.vs_inst_idx - LENGTH row_ps`
       (fn eq => PURE_REWRITE_TAC [GSYM eq]) >> first_assum ACCEPT_TAC) >>
  `EVERY (\x. ~is_terminator x.inst_opcode) (TAKE q xs) /\
   (!r. r < q /\ (EL r xs).inst_opcode = INVOKE ==> MEM r (TAKE retained_count (retained_order:num list)))` by
    (`retained_q = q` by
       (map_every (fn pat => qpat_assum pat mp_tac)
         [`row_rho = (retained_order:num list)`, `row_ps = ps`, `visit_state = t8`,
          `q = EL (visit_state.vs_inst_idx - LENGTH ps) (retained_order:num list)`,
          `retained_q = EL (t8.vs_inst_idx - LENGTH row_ps) row_rho`] >>
        POP_ASSUM_LIST (K all_tac) >> simp_tac (srw_ss()) []) >>
     map_every (fn pat => qpat_assum pat (fn eq => PURE_REWRITE_TAC [GSYM eq]))
       [`row_xs = xs`, `retained_q = q`, `row_count = retained_count`, `row_rho = (retained_order:num list)`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `LIST_REL _ raw_slots raw`
    (fn rel => qpat_assum `raw_slots = Mcut ++ mr`
       (fn eq => strip_assume_tac (REWRITE_RULE [eq, LIST_REL_SPLIT1] rel))) >>
  rename1 `raw = gs ++ gr` >>
  `gs ++ (gr ++ [0w]) = raw ++ [0w]` by
    (qpat_assum `raw = gs ++ gr` (fn eq => PURE_REWRITE_TAC [eq]) >>
     simp_tac (srw_ss()) [APPEND_ASSOC]) >>
  fixed_native_tape `a` `e` >>
  `align cross <= j /\ align cross < LENGTH trace8` by
    (map_every (fn pat => qpat_assum pat mp_tac)
      [`align cross < j`, `j < LENGTH trace8`] >>
     POP_ASSUM_LIST (K all_tac) >> decide_tac) >>
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`,
    `v` |-> `vs0`, `lbl` |-> `lbl7`, `tr` |-> `trace8`,
    `id` |-> `i8.inst_id`, `h` |-> `(align:num -> num) (cross:num)`, `fn` |-> `f8`,
    `q8` |-> `JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8`,
    `inst` |-> `i8`, `s` |-> `t8`] request_cut_packet_observed_visit) >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `keys`, Abbr `trace8`]))) >>
  qpat_assum `Abbrev (orc = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def, focus_gas_oracle_def] th)]) >>
  strip_tac >>
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `initial` |-> `vs0`,
    `fn8` |-> `f8`, `inst` |-> `i8`, `s8` |-> `t8`, `n` |-> `record_fuel`,
    `p` |-> `a`, `d` |-> `e`, `filling` |-> `raw ++ [0w]`]
    request_cut_recording_frontier) >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `orc`, focus_gas_oracle_def]))) >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`record_fn`, `s7`, `u`] strip_assume_tac)
    assume_tac) >>
  `raw_reachable v7 (stage 7) record_fn i8 s7` by
    (simp_tac bool_ss [Abbr `v7`] >> first_assum ACCEPT_TAC) >>
  `!p d fn i t. ev_reachable orc vs0 (stage 7) p d fn i t /\ LENGTH t.vs_requests <= k ==>
     ?ws. raw_reachable v7 (stage 7) fn i (t with vs_gas_readings := ws)` by
    (simp_tac bool_ss [Abbr `v7`] >>
     qpat_assum `!p d fn i t. ev_reachable orc vs0 (stage 7) p d fn i t ==> _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  finish_recording `record_fn`;

val replay_other_stop =
  `raw_reachable vs0 (stage 8) fn8 inst8 s8 /\
   raw_reachable vs0 (stage 9) fn9 inst9 s9` by
    (conj_tac
     >- (qpat_assum `EVERY wf_function (stage 8).ctx_functions` (fn wf =>
           qpat_assum `joint_trace vs0 (stage 8) _ _ _ _`
             (ACCEPT_TAC o MATCH_MP request_cut_joint_trace_raw o CONJ wf))) >>
     qpat_assum `EVERY wf_function (stage 9).ctx_functions` (fn wf =>
       qpat_assum `joint_trace vs0 (stage 9) _ _ _ _`
         (ACCEPT_TAC o MATCH_MP request_cut_joint_trace_raw o CONJ wf))) >>
  `MEM inst8 (fn_insts fn8) /\ MEM inst9 (fn_insts fn9)` by
    (conj_tac
     >- qpat_assum `raw_reachable vs0 (stage 8) fn8 inst8 s8`
        (ACCEPT_TAC o CONJUNCT2 o MATCH_MP (SPEC_ALL contextRawReachableTheory.raw_reachable_members)) >>
     qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
       (ACCEPT_TAC o CONJUNCT2 o MATCH_MP (SPEC_ALL contextRawReachableTheory.raw_reachable_members))) >>
  `MEM fn8 (stage 8).ctx_functions` by
    (qpat_assum `raw_reachable vs0 (stage 8) fn8 inst8 s8`
      (ACCEPT_TAC o CONJUNCT1 o MATCH_MP (SPEC_ALL contextRawReachableTheory.raw_reachable_members))) >>
  `inst_shape_ok inst8 /\ inst8.inst_opcode <> DRET` by
    (qpat_assum `!i. i <= 9 ==> o1_ctx_shape (stage i) /\ _`
       (qspec_then `8` mp_tac) >>
     simp[NoAsms, o1_ctx_shape_def, EVERY_MEM] >> strip_tac >>
     map_every (fn pat => qpat_assum pat mp_tac)
       [`!f. MEM f (stage 8).ctx_functions ==> o1_fn_shape (stage 8) f`,
        `MEM inst8 (fn_insts fn8)`, `MEM fn8 (stage 8).ctx_functions`] >>
     POP_ASSUM_LIST (K all_tac) >>
     simp_tac (srw_ss()) [o1_fn_shape_def,fn_shape_ok_def,no_dret_def,EVERY_MEM] >> metis_tac[]) >>
  `(inst9.inst_opcode <> PHI ==>
    !l. MEM (Label l) (compute_operands inst9) ==> IS_SOME (FLOOKUP s9.vs_labels l))` by
    (rpt strip_tac >>
     qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq =>
       qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
         (assume_tac o REWRITE_RULE [eq])) >>
     qpat_assum `!fn inst s i l. raw_reachable vs0 out.po_unit.cu_context fn inst s /\
          MEM i (fn_insts fn) /\ i.inst_opcode <> PHI /\
          MEM (Label l) (compute_operands i) ==> IS_SOME (FLOOKUP s.vs_labels l)`
        (drule_all_then ACCEPT_TAC)) >>
  `o1_ctx_shape out.po_unit.cu_context` by
    (qpat_assum `!i. i <= 9 ==> o1_ctx_shape (stage i) /\ _` (qspec_then `9` mp_tac) >>
     qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq =>
       simp_tac (srw_ss()) [eq])) >>
  request_cut_symbolic_plan_own >>
  (qpat_assum `fin = asm_opt_finalizer ==> sym_steps_own _ _ _ _ _ = _ /\ _`
       (fn plan =>
         qpat_assum `fin = asm_opt_finalizer ==> !j a. _ ==> j <= B /\ _`
           (fn bound =>
             let
               val enabled = ASSUME ``fin = asm_opt_finalizer``
             in
               assume_tac (DISCH (concl enabled)
                 (LIST_CONJ (CONJUNCTS (MP plan enabled) @ [MP bound enabled])))
             end))) >>
  PairCases_on `current` >>
  mp_tac (Q.INST [`C8` |-> `stage 8`, `unit` |-> `out.po_unit`, `rp` |-> `rpolicy`,
    `es` |-> `es0`, `n` |-> `asm_fuel`, `m` |-> `N - d`,
    `C` |-> `unit.cu_context`, `rounds` |-> `current0`, `cells` |-> `current1`,
    `q8` |-> `JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8`,
    `q9` |-> `JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9`]
    (own_steps (Q.INST [`max_cost` |-> `B`] request_cut_frontier_cases_own))) >>
  (impl_tac >- (rpt conj_tac >>
    TRY (REFL_TAC ORELSE first_assum ACCEPT_TAC) >>
    qpat_assum `stage 9 = out.po_unit.cu_context`
      (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
    TRY (first_assum ACCEPT_TAC) >>
    qpat_assum `(?r r8. step_inst (N-d) (stage 8) inst8 s8 = r /\ _) \/ _`
      (DISJ_CASES_THEN2 (qx_choosel_then [`stop8`,`root_stop8`]
                        (map_every assume_tac o CONJUNCTS)) assume_tac)
    >- (disj1_tac >> conj_tac >- first_assum ACCEPT_TAC >>
        qexists_tac `stop8` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
    disj2_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (DISJ_CASES_THEN2
    (fn th => disj1_tac >> ACCEPT_TAC th) (CONJUNCTS_THEN assume_tac)) >>
  Cases_on `k < LENGTH s9.vs_requests`
  >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `~(k < LENGTH s9.vs_requests)` (fn th => simp_tac bool_ss [th]) >>
  `LENGTH s9.vs_requests <= k` by decide_tac >>
  suspend "endpoint_observation";

val endpoint_create_halt = ``
  ~vs0.vs_call_ctx.cc_static /\
  (!a b f i u. ev_reachable orc vs0 (stage 7) a b f i u ==>
    ?ws. raw_reachable v7 (stage 7) f i (u with vs_gas_readings := ws)) /\
  ?fn7 bb create stop n ws.
    fn8 = dft_fn fn7 /\ stop.vs_current_bb = s8.vs_current_bb /\
    lookup_block stop.vs_current_bb fn7.fn_blocks = SOME bb /\
    get_instruction bb (SUC stop.vs_inst_idx + n) = SOME inst8 /\
    raw_reachable v7 (stage 7) fn7 create (stop with vs_gas_readings := ws) /\
    ev_reachable orc vs0 (stage 7) p d fn7 create stop /\
    MEM create.inst_opcode [CREATE; CREATE2] /\
    ev_step orc p d 0 (stage 7) create stop =
      Abort ExHalt_abort (halt_state (set_returndata [] stop))``;

val endpoint_source_cover = ``
  !a b f i u. ev_reachable orc vs0 (stage 7) a b f i u /\ LENGTH u.vs_requests <= k ==>
    ?ws. raw_reachable v7 (stage 7) f i (u with vs_gas_readings := ws)``;

val endpoint_pair_inside = ``
  !fn7 u. ev_reachable orc vs0 (stage 7) p d fn7 inst8 u ==> LENGTH u.vs_requests <= k``;

val replay_endpoint_observation =
  `!r. MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end ==>
       eom <= r.sr_spill_base /\ r.sr_spill_end <= w2n s9.vs_initial_fmp` by
    (drule generate_context_plan_spill_gap >> strip_tac >>
     `s9.vs_initial_fmp = vs0.vs_initial_fmp` by
       (qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
         (ACCEPT_TAC o MATCH_MP (SPEC_ALL ctxLookupAgreeTheory.raw_reachable_initial_fmp))) >>
     `vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp` by
       first_assum ACCEPT_TAC >>
     `cpl.cp_max_static_eom = eom` by
       (qpat_assum `max_live_eom (stage 7) = SOME eom` (fn cut_eom =>
        qpat_assum `max_live_eom (stage 9) = max_live_eom (stage 7)` (fn stages =>
        qpat_assum `stage 9 = out.po_unit.cu_context` (fn ctx =>
        qpat_assum `max_live_eom out.po_unit.cu_context = SOME cpl.cp_max_static_eom`
          (fn plan_eom => mp_tac (TRANS (SYM plan_eom)
            (PURE_REWRITE_RULE [ctx] (TRANS stages cut_eom))))))) >>
        simp_tac (srw_ss()) []) >>
     qpat_assum `!r. MEM r cpl.cp_regions ==> _` mp_tac >>
     map_every (fn pat => qpat_assum pat mp_tac)
       [`s9.vs_initial_fmp = vs0.vs_initial_fmp`,
        `vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp`,
        `cpl.cp_max_static_eom = eom`, `cpl.cp_initial_fmp < dimword (:256)`] >>
     POP_ASSUM_LIST (K all_tac) >>
     simp_tac (srw_ss()) [wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]) >>
  qpat_assum `mem_inv _ (stage 7) v7` (assume_tac o REWRITE_RULE [request_cut_def]) >>
  qpat_assum `code_end_offset_ok _ (stage 7)`
    (assume_tac o REWRITE_RULE [request_cut_def]) >>
  `inv_memory_observation inst8.inst_opcode /\ ~in_revert_forward fn8 s8 ==>
    (((?fn7 u ws. raw_reachable v7 (stage 7) fn7 inst8 (u with vs_gas_readings := ws) /\
      ~in_revert_forward fn7 u /\ fn8 = dft_fn fn7 /\
      u.vs_current_bb = s8.vs_current_bb /\ ev_reachable orc vs0 (stage 7) p d fn7 inst8 u) \/
     (in_static_abort_prefix fn8 s8 /\ !p d fn i t. ev_reachable orc vs0 (stage 7) p d fn i t ==>
       ?ws. raw_reachable v7 (stage 7) fn i (t with vs_gas_readings := ws))) \/
     ^endpoint_create_halt) /\
    ev_reachable orc vs0 (stage 8) p d fn8 inst8 (s8 with vs_gas_readings := vs0.vs_gas_readings) /\
    (^endpoint_source_cover \/ ^endpoint_pair_inside)` by
    suspend "endpoint_visit" >>
  suspend "endpoint_guard";

val replay_selected_memory =
  Q.INST [`C` |-> `stage 7`, `C'` |-> `stage 8`, `s` |-> `vs0`,
    `t` |-> `s8`, `fn'` |-> `fn8`, `inst` |-> `inst8`]
    (SPEC_ALL lowered_inv_under_requests);

val endpoint_selected_create =
  let
    val (_, invariant) = dest_imp (concl replay_selected_memory)
    val (block, result) = dest_exists (snd (dest_disj (snd (dest_disj invariant))))
  in
    subst [block |-> ``bb8:basic_block``] (rand (rand result))
  end;

val replay_endpoint_cfg_memory_fact =
  drule_all_then strip_assume_tac requestCutCfgFrontierGuardTheory.request_cut_cfg_guard_projection >>
  `decode_read_at fn8 inst8 s8 ==> decode_read_at fn9 inst9 s9` by
    (strip_tac >> drule_all cfg_norm_joint_cursor_decode_read >> simp[]) >>
  qpat_assum `lowered_mem_fact eom (stage 8) fn8 inst8 s8` mp_tac >>
  map_every (fn pat => qpat_assum pat mp_tac)
    [`~in_revert_forward fn8 s8`, `inst_mem_ranges inst8 s8 = inst_mem_ranges inst9 s9`,
     `s8.vs_initial_fmp = s9.vs_initial_fmp`,
     `decode_read_at fn8 inst8 s8 ==> decode_read_at fn9 inst9 s9`] >>
  POP_ASSUM_LIST (K all_tac) >>
  simp[lowered_mem_fact_def, lowered_mem_ok_def] >> metis_tac[];

val endpoint_local_memory = ``
  ~in_static_abort_prefix fn9 s9 ==>
    lowered_mem_ok eom (w2n s9.vs_initial_fmp) (stage 9) fn9 inst9 s9 \/
    (create_halt_exempt (lowered_mem_fact eom (stage 9)) fn9
      (s9 with <|vs_gas_readings := s9.vs_gas_readings ++
                    gas_pad orc (p:(num # num) list) (d:num) bb8 s8;
                 vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>) /\
     ^endpoint_selected_create /\ ^endpoint_source_cover)
``;

val replay_endpoint_memory_gas =
  `inv_memory_observation inst8.inst_opcode /\ ~in_revert_forward fn8 s8` by
    (mp_tac (Q.INST [`C8` |-> `stage 8`, `C9` |-> `stage 9`, `initial` |-> `vs0`,
       `h8` |-> `hist8`, `h9` |-> `hist9`,
       `current` |-> `(current0,current1)`] request_cut_stopped_observation) >>
     (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> simp[])) >>
     strip_tac >> simp[]) >>
  `!gas_bb. lookup_block s8.vs_current_bb fn8.fn_blocks = SOME gas_bb ==>
    gas_ahead_agree orc p d fn8
      (s8 with <|vs_gas_readings := s8.vs_gas_readings ++ gas_pad orc p d gas_bb s8;
                 vs_outcomes := TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes|>)` by
    (qx_gen_tac `gas_bb` >> strip_tac >>
     qpat_assum `!bb os. inv_memory_observation _ /\ _ ==> gas_ahead_agree _ _ _ _ _`
       (qspecl_then [`gas_bb`, `TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes`] mp_tac) >>
     simp_tac (srw_ss()) [Abbr `orc`, Abbr `keys`, focus_gas_oracle_def] >>
     disch_then irule >> asm_rewrite_tac[]);

val replay_endpoint_block =
  `?bb8. lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb8` by
    (`wf_function fn8` by
       (qpat_assum `raw_reachable vs0 (stage 8) fn8 inst8 s8`
          (mp_tac o MATCH_MP (SPEC_ALL raw_reachable_wf)) >>
        disch_then (fn th => qpat_assum `EVERY wf_function (stage 8).ctx_functions`
          (ACCEPT_TAC o MATCH_MP th))) >>
     `active_inst fn8 inst8 s8` by
       (qpat_assum `raw_reachable vs0 (stage 8) fn8 inst8 s8`
          (ACCEPT_TAC o MATCH_MP (SPEC_ALL contextRawReachableTheory.raw_reachable_active))) >>
     `ALL_DISTINCT (fn_labels fn8)` by
       (qpat_assum `wf_function fn8` mp_tac >> simp_tac (srw_ss()) [wf_function_def]) >>
     mp_tac (Q.SPECL [`fn8`, `inst8`, `s8`] active_inst_lookup_distinct) >>
     asm_simp_tac bool_ss [] >>
     disch_then (qx_choose_then `bb` (fn row =>
       qexists_tac `bb` >> ACCEPT_TAC (CONJUNCT1 row))));

val replay_endpoint_legacy_guard =
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `C9` |-> `stage 9`,
    `initial` |-> `vs0`, `p` |-> `p`, `d` |-> `d`,
    `h8` |-> `hist8`, `h9` |-> `hist9`, `current` |-> `(current0,current1)`]
    (Q.INST [`lo` |-> `lo_reloc prog prog'`,
       `pad` |-> `gas_pad orc (p:(num # num) list) (d:num) bb8 s8`] request_cut_frontier_guards_reloc)) >>
  (impl_tac >- (rpt conj_tac >>
    TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
    TRY (qpat_assum `inv_memory_observation inst8.inst_opcode /\ ~in_revert_forward fn8 s8 ==> _`
      (fn th =>
        let
          val evidence = UNDISCH th
          val observation = CONJUNCT1 evidence
          val (ordinary, halted) = dest_disj (concl observation)
          val halt = ASSUME halted
          val legacy_halt = CONJ (CONJUNCT1 halt) (CONJUNCT2 (CONJUNCT2 halt))
          val legacy_observation = DISJ_CASES observation
            (DISJ1 (ASSUME ordinary) (concl legacy_halt))
            (DISJ2 ordinary legacy_halt)
        in
          ACCEPT_TAC (DISCH (fst (dest_imp (concl th)))
            (CONJ legacy_observation (CONJUNCT1 (CONJUNCT2 evidence))))
        end) >> NO_TAC) >>
    TRY (rpt strip_tac >>
      qpat_assum `!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w _`
        (qspec_then `"code_end"` mp_tac) >> simp[] >> NO_TAC) >>
    TRY (disch_tac >> disj1_tac >>
      qpat_assum `~in_static_abort_prefix fn9 s9 ==> lowered_mem_ok _ _ _ _ _ _`
        (drule_then ACCEPT_TAC) >> NO_TAC) >>
    qpat_assum `(inst9 = inst8 /\ inst8.inst_opcode <> INVOKE /\ _) \/ _` mp_tac >>
    qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq => PURE_REWRITE_TAC [eq]) >>
    POP_ASSUM_LIST (K all_tac) >>
    simp_tac bool_ss [visit_memory_guard_def] >> metis_tac[])) >>
  disch_then (fn th =>
    let val (guard, _) = dest_disj (concl th)
    in
      SUBGOAL_THEN guard mp_tac >-
        (DISJ_CASES_THEN2 ACCEPT_TAC
           (qx_choose_then `other_pad` strip_assume_tac) th >>
         suspend "endpoint_other_pad")
    end) >>
  suspend "endpoint_guard_returned";

val replay_endpoint_guard_returned =
  disch_tac >>
  `F` suffices_by simp[] >>
  pop_assum mp_tac >>
  disch_then (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS)
    (CONJUNCTS_THEN2 assume_tac
      (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS)
        (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
          (qx_choose_then `terminal` assume_tac))))))
  >- suspend "static_crossing"
  >- suspend "decode_read_crossing" >>
  `active_inst fn9 inst9 s9` by
    (qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
      (ACCEPT_TAC o MATCH_MP (SPEC_ALL contextRawReachableTheory.raw_reachable_active))) >>
  request_cut_symbolic_plan_own >>
  mp_tac (Q.INST [`unit` |-> `out.po_unit`, `rp` |-> `rpolicy`, `es` |-> `es0`,
    `q9` |-> `JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9`,
    `stk` |-> `stk9`, `PG` |-> `PG9`, `G` |-> `G9`, `tn` |-> `tn9`,
    `oms` |-> `oms9`, `om` |-> `om9`, `hs` |-> `hs9`, `hist` |-> `hist9`,
    `planner_base` |-> `vs0 with <|vs_call_entry_fmp := n2w cpl.cp_initial_fmp;
       vs_return_pc_token := 0w; vs_inst_idx := 0|>`,
    `C` |-> `unit.cu_context`, `n` |-> `asm_fuel`, `m` |-> `0`, `post9` |-> `terminal`]
    (own_steps request_cut_stopped_terminal_crossed_own)) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY REFL_TAC >>
    qpat_assum `stage 9 = out.po_unit.cu_context`
      (fn eq => first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [eq])))) >>
  qpat_assum `~(k < LENGTH s9.vs_requests)` (fn no_cross => simp_tac bool_ss [no_cross]);

val replay_static_crossing =
  qpat_assum `code_end_offset_ok
    (\ctx fn i s. raw_reachable v7 ctx fn i s /\ LENGTH s.vs_requests <= k) (stage 7)`
    (assume_tac o DISCH ``fin = asm_opt_finalizer``) >>
  `ALL_DISTINCT (fn_labels fn8)` by
    (qpat_assum `EVERY wf_function (stage 8).ctx_functions` mp_tac >>
     qpat_assum `MEM fn8 (stage 8).ctx_functions` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[EVERY_MEM, wf_function_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`C8` |-> `stage 8`, `v` |-> `vs0`, `q0` |-> `q80`,
    `evs` |-> `evs8`, `qs` |-> `qs8`,
    `tr` |-> `trace8`,
    `stopfn` |-> `fn8`, `stopinst` |-> `inst8`, `end8` |-> `s8`,
    `stk` |-> `stk8`, `PG` |-> `PG8`, `G` |-> `G8`, `tn` |-> `tn8`,
    `oms` |-> `oms8`, `om` |-> `om8`, `hs` |-> `hs8`, `hist` |-> `hist8`,
    `filling` |-> `ZIP (keys,raw)`] request_cut_observed_cover_before_static) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  qpat_assum `Abbrev (orc = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def, focus_gas_oracle_def] th)]) >>
  disch_then assume_tac >>
  `!p d fn i t. ev_reachable orc vs0 (stage 7) p d fn i t /\ LENGTH t.vs_requests <= k ==>
     ?ws. raw_reachable v7 (stage 7) fn i (t with vs_gas_readings := ws)` by
    (qpat_assum `!p d fn i t. ev_reachable orc vs0 (stage 7) p d fn i t ==> _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  `max_live_eom (stage 9) = SOME eom` by
    (qpat_assum `max_live_eom (stage 9) = max_live_eom (stage 7)`
       (fn eq => PURE_REWRITE_TAC [eq]) >>
     first_assum ACCEPT_TAC) >>
  `fin = asm_opt_finalizer ==> label_flow_own_ok (stage 9) /\ sym_unit_static_ok out.po_unit` by
    (qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq => PURE_REWRITE_TAC [eq]) >>
     qpat_assum `fin = asm_opt_finalizer ==> focus_s7_symbolic_context_own T out.po_unit prog` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp_tac bool_ss [focus_s7_symbolic_context_own_def] >> metis_tac[]) >>
  `!i l. MEM i (fn_insts fn9) /\ i.inst_opcode <> PHI /\
    MEM (Label l) (compute_operands i) ==> IS_SOME (FLOOKUP s9.vs_labels l)` by
    (rpt strip_tac >>
     qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq =>
       qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
         (assume_tac o REWRITE_RULE [eq])) >>
     qpat_assum `!fn inst s i l. raw_reachable vs0 out.po_unit.cu_context fn inst s /\
          MEM i (fn_insts fn) /\ i.inst_opcode <> PHI /\
          MEM (Label l) (compute_operands i) ==> IS_SOME (FLOOKUP s.vs_labels l)`
        (drule_all_then ACCEPT_TAC)) >>
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `C9` |-> `stage 9`,
    `rp` |-> `rpolicy`, `src_unit` |-> `unit`, `unit` |-> `out.po_unit`, `es` |-> `es0`,
    `dft_view` |-> `o1_walk_view rpolicy 7`, `cfg_view` |-> `o1_walk_view rpolicy 8`,
    `source` |-> `v7`, `rounds` |-> `current0`, `cells` |-> `current1`,
    `h8` |-> `hist8`, `h9` |-> `hist9`] request_cut_static_crossing_own) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY REFL_TAC >>
    qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq => PURE_REWRITE_TAC [eq]) >>
    first_assum ACCEPT_TAC)) >>
  qpat_assum `~(k < LENGTH s9.vs_requests)` (fn no_cross => simp_tac bool_ss [no_cross]);

val replay_endpoint_visit =
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?sf inc entry order res nrest bb bt ps xs ys (retained_order:num list) in_state h0
      body_entry retained_count front closed brest. FLOOKUP acts p = SOME (sf,fn8,inc,entry,order,res,nrest) /\ _`
    (qx_choosel_then [`sf`, `inc`, `entry`, `order`, `res`, `nrest`, `bb`, `bt`, `ps`, `xs`,
      `ys`, `(retained_order:num list)`, `in_state`, `h0`, `body_entry`, `retained_count`, `front`, `closed`, `brest`]
      (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?q z src_inst cuts levels Mcut Ecut Kcut mr er kr. src_inst = _ /\ _`
    (qx_choosel_then [`q`, `z`, `src_inst`, `cuts`, `levels`, `Mcut`, `Ecut`, `Kcut`,
      `mr`, `er`, `kr`] (map_every assume_tac o CONJUNCTS)) >>
  `q < LENGTH xs /\ EL q xs = inst8 /\
   z = DROP (phi_prefix_length bb.bb_instructions) ps ++ TAKE q xs /\ src_inst = inst8 /\
   EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions) = inst8` by
    (mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `packet` |-> `(j,obs)`,
       `q8` |-> `JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8`,
       `a` |-> `p`, `e` |-> `d`, `tf` |-> `fn8`, `inst` |-> `inst8`, `t` |-> `s8`,
       `row_order` |-> `(retained_order:num list)`, `hin` |-> `in_state`, `nseen` |-> `retained_count`]
       request_cut_packet_observation_body) >>
     (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
       qpat_assum `(IS_SOME body_entry /\ _) \/ _`
         (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS)) >>
       simp[])) >> simp[]) >>
  `keys = Kcut ++ kr` by simp[Abbr `keys`] >>
  qpat_assum `LIST_REL _ raw_slots raw`
    (fn rel => qpat_assum `raw_slots = Mcut ++ mr`
      (fn eq => strip_assume_tac (REWRITE_RULE [eq, LIST_REL_SPLIT1] rel))) >>
  rename1 `raw = (gs:bytes32 list) ++ (gr:bytes32 list)` >>
  `LENGTH Kcut = LENGTH gs` by
    (qpat_assum `LIST_REL _ Mcut gs` (mp_tac o MATCH_MP LIST_REL_LENGTH) >>
     qpat_assum `LENGTH Mcut = LENGTH Kcut` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp_tac bool_ss []) >>
  `gs ++ (gr ++ [0w]) = raw ++ [0w]` by
    (qpat_assum `raw = gs ++ gr` (fn eq => PURE_REWRITE_TAC [eq]) >>
     simp_tac (srw_ss()) [APPEND_ASSOC]) >>
  Cases_on `?native_fuel u. N <= native_fuel /\
    rooted_eval native_fuel (stage 7) levels (root_entry with vs_gas_readings := raw ++ [0w]) = (Ecut,OK u)`
  >- suspend "endpoint_native_success" >>
  suspend "endpoint_native_stop";

val replay_endpoint_native_stop =
  `~is_pseudo inst8.inst_opcode` by
    (irule dftGasInvObservationSetupTheory.inv_memory_observation_nonpseudo >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `packet` |-> `(j,obs)`,
    `stk` |-> `stk8`, `PG` |-> `PG8`, `G` |-> `G8`, `tn` |-> `tn8`,
    `fn` |-> `fn8`, `inst` |-> `inst8`, `s` |-> `s8`, `oms` |-> `oms8`,
    `om` |-> `om8`, `hs` |-> `hs8`, `h` |-> `hist8`] dft_packet_return_data) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (choose_named
    ["ep_f","ep_inc","ep_ent","ep_order","ep_bb","ep_bt","ep_ps","ep_xs","ep_ys",
     "ep_rho","ep_in","ep_h0","ep_body","ep_at","ep_count"]
    (map_every assume_tac o CONJUNCTS)) >>
  `IS_SOME body_entry` by
    (map_every (fn pat => qpat_assum pat mp_tac)
      [`FLOOKUP blocks (p,d) = SOME (bb,bt,ps,xs,ys,(retained_order:num list),in_state,h0,body_entry,retained_count,front,closed,brest)`,
       `FLOOKUP blocks (p,d) =
         SOME (ep_bb,ep_bt,ep_ps,ep_xs,ep_ys,ep_rho,ep_in,ep_h0,SOME (ep_body,ep_at),
           ep_count,OK s8,F,NONE)`] >>
     POP_ASSUM_LIST (K all_tac) >> simp_tac (srw_ss()) [] >>
     rpt strip_tac >> gvs[]) >>
  `EVERY (\x. ~is_terminator x.inst_opcode) (TAKE q xs) /\
    (!r. r < q /\ (EL r xs).inst_opcode = INVOKE ==> MEM r (TAKE retained_count (retained_order:num list)))` by
    (qpat_assum `(IS_SOME body_entry /\ _) \/ _` (DISJ_CASES_THEN mp_tac) >>
     qpat_assum `IS_SOME body_entry` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp_tac (srw_ss()) [] >> metis_tac[]) >>
  fixed_native_tape `p` `d` >>
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `v` |-> `vs0`,
    `lbl` |-> `lbl7`, `tr` |-> `trace8`,
    `q8` |-> `JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8`,
    `a` |-> `p`, `e` |-> `d`, `h` |-> `j`, `id` |-> `inst8.inst_id`,
    `fn` |-> `fn8`, `inst` |-> `inst8`, `s` |-> `s8`] request_cut_packet_observed_visit) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    (REFL_TAC ORELSE (simp_tac (srw_ss()) [Abbr `trace8`] >> NO_TAC)))) >>
  qpat_assum `Abbrev (orc = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def, focus_gas_oracle_def] th)]) >>
  disch_then assume_tac >>
  conj_tac >- (
    mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `initial` |-> `vs0`,
      `inst` |-> `inst8`, `t` |-> `s8`, `v7` |-> `v7`, `filling` |-> `raw ++ [0w]`]
      request_cut_frontier_observation) >>
    (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      disj2_tac >> simp_tac bool_ss [Abbr `v7`] >> first_assum ACCEPT_TAC)) >>
    disch_then ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disj1_tac >>
  qx_genl_tac [`a`, `b`, `f`, `i`, `u`] >> strip_tac >>
  mp_tac (Q.INST [`success` |-> `F`, `v` |-> `vs0`, `C` |-> `stage 7`,
    `readings` |-> `raw ++ [0w]`, `p` |-> `a`, `d` |-> `b`, `fn` |-> `f`,
    `inst` |-> `i`, `t` |-> `u`] request_cut_native_frontier_visit) >>
  simp[Abbr `v7`];

val replay_endpoint_native_success =
  qpat_x_assum `?native_fuel u. N <= native_fuel /\ rooted_eval native_fuel _ _ _ = _`
    (qx_choosel_then [`native_fuel`, `u7`] strip_assume_tac) >>
  `rooted_eval native_fuel (stage 7) levels
    (root_entry with vs_gas_readings := gs ++ (gr ++ [0w])) = (Ecut,OK u7)` by
    (qpat_assum `gs ++ (gr ++ [0w]) = raw ++ [0w]`
       (fn eq => PURE_REWRITE_TAC [eq]) >> first_assum ACCEPT_TAC) >>
  qpat_assum `!F gs tail. N <= F /\ LIST_REL _ Mcut gs ==> _`
    (qspecl_then [`native_fuel`, `gs`, `gr ++ [0w]`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  map_every (fn pat => qpat_assum pat (fn th => PURE_REWRITE_TAC [th]))
    [`rooted_eval native_fuel (stage 7) levels
      (root_entry with vs_gas_readings := gs ++ (gr ++ [0w])) = (Ecut,OK u7)`,
     `gs ++ (gr ++ [0w]) = raw ++ [0w]`] >>
  simp_tac (srw_ss()) [NoAsms, APPEND] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?before after. trace_blocks [] 0 native_fuel _ _ _ = _ /\ _`
    (qx_choosel_then [`before`, `after`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions) = inst8`
    (fn row => qpat_assum `trace_blocks [] 0 native_fuel _ _ _ = _`
      (assume_tac o SIMP_RULE bool_ss [row,APPEND])) >>
  `EVERY (\fn. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
      fn.fn_blocks) (stage 7).ctx_functions` by
    (qpat_assum `EVERY wf_function (stage 7).ctx_functions` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[EVERY_MEM] >>
     metis_tac[wf_fn_block_inst_ids_distinct]) >>
  `j < LENGTH trace8 /\ EL j trace8 = ((p,d,inst8.inst_id),fn8,inst8,s8)`
    by simp[Abbr `trace8`] >>
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `v` |-> `vs0`,
    `lbl` |-> `lbl7`, `fuel7` |-> `native_fuel`, `h` |-> `j`, `t` |-> `s8`,
    `a` |-> `p`, `e` |-> `d`, `inst` |-> `inst8`, `fn7` |-> `sf`, `s` |-> `u7`,
    `pre` |-> `before`, `q8` |-> `JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8`]
    request_cut_packet_native_visit) >>
  (impl_tac >- (rpt conj_tac >>
    (first_assum ACCEPT_TAC ORELSE simp[Abbr `keys`, Abbr `orc`, focus_gas_oracle_def, Abbr `trace8`]))) >>
  strip_tac >>
  `raw_reachable v7 (stage 7) sf inst8 u7` by simp[Abbr `v7`] >>
  `active_inst sf inst8 u7 /\ active_inst fn8 inst8 s8` by
    (conj_tac
     >- qpat_assum `raw_reachable v7 (stage 7) sf inst8 u7`
          (ACCEPT_TAC o MATCH_MP (SPEC_ALL contextRawReachableTheory.raw_reachable_active)) >>
     qpat_assum `raw_reachable vs0 (stage 8) fn8 inst8 s8`
       (ACCEPT_TAC o MATCH_MP (SPEC_ALL contextRawReachableTheory.raw_reachable_active))) >>
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `packet` |-> `(j,obs)`,
    `a` |-> `p`, `e` |-> `d`, `tf` |-> `fn8`, `inst` |-> `inst8`,
    `t` |-> `s8`, `u` |-> `u7`, `row_order` |-> `(retained_order:num list)`, `hin` |-> `in_state`,
    `nseen` |-> `retained_count`, `q8` |-> `JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8`]
    request_cut_packet_visit_geometry) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  `MEM sf (stage 7).ctx_functions` by
    (qpat_assum `raw_reachable v7 (stage 7) sf inst8 u7`
      (ACCEPT_TAC o CONJUNCT1 o MATCH_MP (SPEC_ALL contextRawReachableTheory.raw_reachable_members))) >>
  `dft_fn_rel sf fn8` by
    (map_every (fn pat => qpat_assum pat mp_tac)
      [`MEM sf (stage 7).ctx_functions`, `fn8 = dft_fn sf`,
       `LIST_REL (\f g. g = dft_fn f) (stage 7).ctx_functions (stage 8).ctx_functions`,
       `LIST_REL dft_fn_rel (stage 7).ctx_functions (stage 8).ctx_functions`] >>
     POP_ASSUM_LIST (K all_tac) >> simp[LIST_REL_EL_EQN,MEM_EL] >> metis_tac[]) >>
  `~in_revert_forward sf u7` by
    (strip_tac >>
     mp_tac (Q.INST [`C` |-> `stage 7`, `fn` |-> `sf`, `inst` |-> `inst8`,
       `a` |-> `u7`, `b` |-> `s8`] inv_forward_active) >>
     qpat_assum `fn8 = dft_fn sf` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]) >>
  conj_tac
  >- (disj1_tac >> disj1_tac >>
      qexistsl_tac [`sf`, `u7 with vs_gas_readings := vs0.vs_gas_readings`, `u7.vs_gas_readings`] >>
      `(u7 with vs_gas_readings := vs0.vs_gas_readings)
          with vs_gas_readings := u7.vs_gas_readings = u7` by
        simp_tac (srw_ss()) [venom_state_component_equality] >>
      qpat_assum `(u7 with vs_gas_readings := _) with vs_gas_readings := _ = u7`
        (fn eq => PURE_REWRITE_TAC [eq]) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- (
        qpat_assum `~in_revert_forward sf u7` mp_tac >>
        simp_tac (srw_ss()) [in_revert_forward_def]) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      simp_tac (srw_ss()) [] >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `LENGTH u7.vs_requests <= k`
  >- (disj2_tac >>
      qx_genl_tac [`other_fn`, `other`] >> strip_tac >>
      `other_fn = sf /\ other = (u7 with vs_gas_readings := vs0.vs_gas_readings)` by
        (mp_tac (Q.INST [`C` |-> `stage 7`, `initial` |-> `vs0`,
           `fn` |-> `other_fn`, `fn'` |-> `sf`, `i` |-> `inst8`, `i'` |-> `inst8`,
           `s` |-> `other`, `s'` |-> `u7 with vs_gas_readings := vs0.vs_gas_readings`]
           request_cut_event_visit_unique) >>
         (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC))) >>
         simp_tac bool_ss []) >>
      simp[]) >>
  disj1_tac >> suspend "endpoint_native_beyond_cut";

val replay_endpoint_pending_asm =
  `entry_asm_state vs0 es0 with as_code := assemble prog' ++ vs0.vs_data_section =
    entry_asm_state vs0 es0` by simp[entry_asm_state_def, asm_state_component_equality] >>
  `k < LENGTH (call_requests es0)` by
    (mp_tac (Q.INST [`t` |-> `post`, `es` |-> `es0`, `C` |-> `unit.cu_context`]
       request_cut_entry_has_pending) >>
     qpat_assum `entry_asm_state vs0 es0 with as_code := _ = _`
       (PURE_REWRITE_TAC o single) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_then ACCEPT_TAC) >>
  `s.vs_outcomes <> []` by
    (mp_tac (Q.INST [`C` |-> `unit.cu_context`, `t` |-> `post`]
       recording_step_has_outcome) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE asm_rewrite_tac[])) >>
     disch_then ACCEPT_TAC) >>
  `vs0.vs_requests = [] /\ vs0.vs_outcomes = MAP SND (call_trace es0)` by
    (qpat_assum `asm_frame_rel_tail [] prog' vs0.vs_data_section es0 _ es0` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[asm_frame_rel_tail_nil, asm_frame_rel_def, entry_asm_state_def] >> strip_tac >> simp[]) >>
  `s.vs_outcomes = DROP k (MAP SND (call_trace es0))` by
    (qpat_assum `raw_reachable vs unit.cu_context fn inst s`
       (fn th => qpat_assum `!rq rqs. record_request rq rqs = _`
         (mp_tac o MATCH_MP raw_reachable_recorded_oracle_drop o C CONJ th)) >>
     map_every (fn pat => qpat_assum pat mp_tac)
       [`vs = _`, `v7 = _`, `LENGTH s.vs_requests = k`, `vs0.vs_requests = []`,
        `vs0.vs_outcomes = MAP SND (call_trace es0)`] >>
     POP_ASSUM_LIST (K all_tac) >> simp[]) >>
  `MEM (EL k (call_requests es0), HD s.vs_outcomes) (call_trace es0)` by
    (qpat_assum `k < LENGTH (call_requests es0)` mp_tac >>
     qpat_assum `s.vs_outcomes = DROP k _` (PURE_REWRITE_TAC o single) >>
     POP_ASSUM_LIST (K all_tac) >> simp[call_requests_def, HD_DROP, EL_MAP] >>
     strip_tac >>
     `EL k (call_trace es0) = (FST (EL k (call_trace es0)), SND (EL k (call_trace es0)))`
       by simp[] >>
     metis_tac[MEM_EL]);

Theorem focus_finalizer_selected_request_replay_own:
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
  code_layout_valid vs0 /\
  unit_shape_ok out.po_unit /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
             ~MEM (Label "code_end") inst.inst_operands) /\
  LENGTH vs0.vs_data_section < dimword (:256) DIV 2 /\
  (label_flow_own_ok unit.cu_context /\
     EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                       ds.ds_items) unit.cu_data_segment /\
     ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                 MEM inst (fn_insts fn) /\
                 MEM (Label "runtime_begin") inst.inst_operands) ==>
      EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment)) /\
  (vs0.vs_call_ctx.cc_static ==>
     !fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
               ~MEM (Label "runtime_begin") inst.inst_operands) /\
  vs0.vs_code = assemble prog' ++ vs0.vs_data_section /\
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
    (entry_asm_state vs0 es0) /\
  asm_frame_rel_tail [] prog' vs0.vs_data_section es0
    (entry_asm_state vs0 es0) es0 /\
  unit.cu_context.ctx_entry = SOME nm /\
  lookup_function nm unit.cu_context.ctx_functions = SOME entryfn /\
  fn_entry_label entryfn = SOME lbl /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
  w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  (!gs. ?D f extra.
    dead_wf D /\
    (!fn inst s.
       raw_reachable (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>)
         unit.cu_context fn inst s /\
       gas_cut (MIN (LENGTH (markf gs)) (LENGTH gs))
         (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) s ==>
       inst_dload_in_section inst s) /\
    o1_safe_upto D lo (MIN (LENGTH (markf gs)) (LENGTH gs))
      unit.cu_context (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    MAP project
      (gas_events_blocks f unit.cu_context entryfn
        (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp;
                    vs_prev_bb := NONE;
                    vs_current_bb := lbl; vs_inst_idx := 0|>)) =
      markf gs ++ extra) /\
  run_call es0 = SOME (result,final) /\
  ~frame_resource_starved es0 result final /\
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,t) /\
  pre.cu_context.ctx_entry = SOME nm /\
  run_callee_first rpolicy o1_fn_passes
    (fcg_postorder (fcg_analyze pre.cu_context) nm)
    (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)) t =
    SOME (out.po_unit,t') /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  stage 9 = out.po_unit.cu_context /\
  (!k. k < 9 ==> ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
    (stage k) (stage (SUC k))) /\
  (!k. k <= 9 ==> o1_ctx_shape (stage k) /\
    EVERY (o1_fn_row k) (stage k).ctx_functions) ==>
  ?raw_slots sites unused.
    LENGTH raw_slots = LENGTH sites /\
    PERM (MAP THE (FILTER IS_SOME raw_slots) ++ unused) (gas_readings es0) /\
    !raw.
      LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw ==>
      (?rest. MAP project sites = markf (raw ++ [0w]) ++ rest) /\
      (!D.
        (?fr. terminates (run_context fr unit.cu_context
           (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>))) /\
        dead_wf D /\
        o1_pre_walk_inv D unit.cu_context
          (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
        mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                  s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
          unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) ==>
        (((?orc.
          (!fuel. gas_res_rel (run_context fuel (stage 7)
            (vs0 with vs_gas_readings := raw ++ [0w]))
            (ev_context orc fuel (stage 7) vs0)) /\
          (!fuel. gas_res_rel (run_context fuel (stage 8) vs0)
            (ev_context orc fuel (stage 8) vs0)) /\
          (!p d fn inst s. ev_reachable orc vs0 (stage 7) p d fn inst s ==>
            ?ws. raw_reachable (vs0 with vs_gas_readings := raw ++ [0w])
                 (stage 7) fn inst (s with vs_gas_readings := ws)) /\
          (!fn inst s. raw_reachable vs0 (stage 8) fn inst s ==>
            ?p d. ev_reachable orc vs0 (stage 8) p d fn inst
              (s with vs_gas_readings := vs0.vs_gas_readings))) \/
         (vs0.vs_call_ctx.cc_static /\
          ctx_sim D unit.cu_context out.po_unit.cu_context
            (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
          ctx_abort_rq D unit.cu_context out.po_unit.cu_context
            (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
          (fin = asm_opt_finalizer ==>
             code_end_offset_ok
               (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
                 ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
          (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
            mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                      lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
              out.po_unit.cu_context vs0) /\
          (!fuel. terminates (run_context fuel unit.cu_context
                    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
                  ?u. run_context fuel unit.cu_context
                        (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
                      Abort ExHalt_abort u)) \/
         (~vs0.vs_call_ctx.cc_static /\
          (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
            max_live_eom out.po_unit.cu_context = SOME eom /\
            joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
            EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
            (!i stk PG G tn fn inst s oms om hs h.
               i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
               lowered_mem_fact eom out.po_unit.cu_context fn inst s /\ inst_create_size_ok inst s) /\
            (!i stk PG G tn fn inst s oms om hs h.
               i < j0 /\
               EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
               e2eRequestCutDefs$request_cut (LENGTH s0.vs_requests) s /\
               ~in_static_abort_prefix fn s ==>
               code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s)
                 out.po_unit.cu_context) /\
            ~lowered_mem_fact eom out.po_unit.cu_context fn0 inst0 s0 /\
            (?pad. create_halt_exempt
              (\fn' i u. lowered_mem_fact eom out.po_unit.cu_context fn' i u /\
                   ((?pre supply entry stage gs f j u.
                       run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
                         (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
                       stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
                       (!k. k < LENGTH o1_fn_passes ==>
                         ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
                       (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                       (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                       stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
                       raw_reachable (vs0 with vs_gas_readings := gs) (stage 7) f j u /\
                       MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u) \/
                    inst_create_size_ok i u))
              fn0 (s0 with vs_gas_readings := s0.vs_gas_readings ++ pad))) /\
          (!fuel. terminates (run_context fuel unit.cu_context
                    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
                  ?u. run_context fuel unit.cu_context
                        (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
                      Abort ExHalt_abort u))) /\
        ((!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
           ~MEM (Label "runtime_begin") inst.inst_operands) ==>
        (ctx_sim D unit.cu_context out.po_unit.cu_context
          (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
        (!fuel fuel' post tpost.
           run_context fuel unit.cu_context
             (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) = Abort Revert_abort post /\
           run_context fuel' out.po_unit.cu_context vs0 = Abort Revert_abort tpost ==>
           tpost.vs_returndata = post.vs_returndata) /\
        ctx_abort_rq D unit.cu_context out.po_unit.cu_context
          (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
        (fin = asm_opt_finalizer ==>
           code_end_offset_ok
             (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
               ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
        ((o1_lowered_inv out.po_unit.cu_context vs0 /\
          (fin = asm_opt_finalizer ==>
             code_end_offset_ok (raw_reachable vs0) out.po_unit.cu_context)) \/
         ((?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
            mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                      lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
              out.po_unit.cu_context vs0) /\
          !fuel. terminates (run_context fuel unit.cu_context
                    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
                 ?u. run_context fuel unit.cu_context
                       (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
                     Abort ExHalt_abort u))) \/
        ((?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
          max_live_eom out.po_unit.cu_context = SOME eom /\
          joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
          EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
          (!i stk PG G tn fn inst s oms om hs h.
             i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
             lowered_mem_fact eom out.po_unit.cu_context fn inst s /\ inst_create_size_ok inst s) /\
          (!i stk PG G tn fn inst s oms om hs h.
             i < j0 /\
             EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
             e2eRequestCutDefs$request_cut (LENGTH s0.vs_requests) s /\
             ~in_static_abort_prefix fn s ==>
             code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s)
               out.po_unit.cu_context) /\
          ~lowered_mem_fact eom out.po_unit.cu_context fn0 inst0 s0 /\
          (?pad. create_halt_exempt
            (\fn' i u. lowered_mem_fact eom out.po_unit.cu_context fn' i u /\
                 ((?pre supply entry stage gs f j u.
                     run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
                       (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
                     stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
                     (!k. k < LENGTH o1_fn_passes ==>
                       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
                     (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                     (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                     stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
                     raw_reachable (vs0 with vs_gas_readings := gs) (stage 7) f j u /\
                     MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u) \/
                  inst_create_size_ok i u))
            fn0 (s0 with vs_gas_readings := s0.vs_gas_readings ++ pad))) /\
        (!fuel. terminates (run_context fuel unit.cu_context
                  (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
                ?u. run_context fuel unit.cu_context
                      (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
                    Abort ExHalt_abort u))))) /\
      (!D k vs fn inst s fuel s'.
        (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
           ~MEM (Label "runtime_begin") inst.inst_operands) /\
        vs = (vs0 with <|vs_gas_readings := raw ++ [0w];
                         vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
        dead_wf D /\ raw_safe_rq_upto D 0 k unit.cu_context vs /\
        raw_reachable vs unit.cu_context fn inst s /\
        inst.inst_opcode <> INVOKE /\ LENGTH s.vs_requests = k /\
        step_inst fuel unit.cu_context inst s = OK s' /\
        k < LENGTH s'.vs_requests ==>
        ((?fn' inst' t fuel' t'.
           raw_reachable vs0 out.po_unit.cu_context fn' inst' t /\
           inst'.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
           step_inst fuel' out.po_unit.cu_context inst' t = OK t' /\
           k < LENGTH t'.vs_requests /\
           request_agree_except D (EL k s'.vs_requests) (EL k t'.vs_requests) /\
           t.vs_outcomes = s.vs_outcomes) \/
         k < LENGTH (call_requests es0) /\
         request_agree_except D (EL k s'.vs_requests) (EL k (call_requests es0)) /\
         s.vs_outcomes <> [] /\
         MEM (EL k (call_requests es0), HD s.vs_outcomes) (call_trace es0)) /\
        (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
          (!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
             joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\
             j <= LENGTH evs /\
             EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
             request_cut k s /\ ~in_static_abort_prefix fn s /\
             (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
                i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
                lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) ==>
             lowered_mem_ok eom (w2n s.vs_initial_fmp) out.po_unit.cu_context fn inst s \/
             ?pad. create_halt_exempt (lowered_mem_fact eom out.po_unit.cu_context) fn
               (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                         vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes|>)) /\
          (!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
             joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\
             j <= LENGTH evs /\
             EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
             request_cut k s /\ ~in_static_abort_prefix fn s /\
             (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
                i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
                lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) ==>
             code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s) out.po_unit.cu_context)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `w2n vs0.vs_initial_fmp <= w2n fmp` by fs[fmp_variant_room_def] >>
  drule_then assume_tac generate_context_plan_layout_wf >>
  `fin = asm_opt_finalizer ==>
     label_flow_own_ok unit.cu_context /\
     (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
                ~MEM (Label "code_end") inst.inst_operands) /\
     EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                       ds.ds_items) unit.cu_data_segment /\
     ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                 MEM inst (fn_insts fn) /\
                 MEM (Label "runtime_begin") inst.inst_operands) ==>
      EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment) /\
     LENGTH vs0.vs_data_section < dimword (:256) DIV 2` by
    (disch_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  request_cut_setup_own >>
  mp_tac focus_walk_stopped_selection_own >>
  (impl_tac >- discharge_replay_hypotheses) >>
  PURE_REWRITE_TAC [LET_THM] >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  replay_select >>
  replay_packet_filling >>
  drule_all_then strip_assume_tac request_cut_stage_facts >>
  mp_tac (Q.INST [`rp` |-> `rpolicy`, `v` |-> `vs0`, `es` |-> `es0`]
    request_cut_entry_facts_own) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH vs0.vs_requests <= k` by
    (qpat_assum `!rq rqs. record_request rq rqs = rqs ++ [rq]` (fn record =>
       qpat_assum `raw_reachable vs unit.cu_context fn inst s`
         (mp_tac o CONJUNCT1 o MATCH_MP raw_reachable_recorded_oracle_drop o CONJ record)) >>
     qpat_assum `vs = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     qpat_assum `LENGTH s.vs_requests = k` (fn eq => PURE_REWRITE_TAC [eq]) >>
     simp[NoAsms]) >>
  qabbrev_tac `v7 = vs0 with vs_gas_readings := raw ++ [0w]` >>
  qabbrev_tac `short = TAKE (k - LENGTH vs0.vs_requests) vs0.vs_outcomes` >>
  qabbrev_tac `clip = vs with vs_outcomes := short` >>
  qabbrev_tac `clip7 = v7 with vs_outcomes := short` >>
  qpat_assum `!gs. ?D f extra. _` (qspec_then `raw ++ [0w]` mp_tac) >>
  disch_then (qx_choosel_then [`Ds`, `source_fuel`, `extra`] strip_assume_tac) >>
  suspend "clipped"
QED

Resume focus_finalizer_selected_request_replay_own[clipped]:
  replay_clipped
QED

Resume focus_finalizer_selected_request_replay_own[stopped]:
  replay_stopped
QED

Resume focus_finalizer_selected_request_replay_own[other_stop]:
  replay_other_stop
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_observation]:
  replay_endpoint_observation
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_guard]:
  replay_endpoint_block >>
  Cases_on `~in_static_abort_prefix fn9 s9 /\
            ~lowered_mem_ok eom (w2n s9.vs_initial_fmp) (stage 9) fn9 inst9 s9`
  >- suspend "endpoint_failing_memory" >>
  `~in_static_abort_prefix fn9 s9 ==>
    lowered_mem_ok eom (w2n s9.vs_initial_fmp) (stage 9) fn9 inst9 s9` by
    (disch_tac >>
     qpat_assum `~(~in_static_abort_prefix fn9 s9 /\ _)` mp_tac >>
     asm_simp_tac bool_ss []) >>
  replay_endpoint_legacy_guard
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_failing_memory]:
  qpat_x_assum `~in_static_abort_prefix fn9 s9 /\ ~lowered_mem_ok _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS) >>
  `inst_mem_ranges inst9 s9 <> []` by
    (strip_tac >>
     qpat_assum `~lowered_mem_ok _ _ _ fn9 inst9 s9` mp_tac >>
     qpat_assum `inst_mem_ranges inst9 s9 = []` (fn ranges =>
       simp_tac bool_ss [lowered_mem_ok_def, ranges, EVERY_DEF])) >>
  replay_endpoint_memory_gas >>
  replay_endpoint_pending_asm >>
  Q.SUBGOAL_THEN `^endpoint_local_memory` assume_tac
  >- suspend "endpoint_memory" >>
  conj_tac
  >- (disj2_tac >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      suspend "endpoint_canonical_exemption") >>
  suspend "endpoint_local_invariants"
QED

val replay_endpoint_bounded_source =
  qpat_assum `mem_inv _ (stage 7) v7`
    (assume_tac o CONJUNCT2 o BETA_RULE o REWRITE_RULE [mem_inv_raw_reachable]) >>
  `!a b f i u. ev_reachable orc vs0 (stage 7) a b f i u /\ LENGTH u.vs_requests <= k ==>
    in_static_abort_prefix f u \/ lowered_mem_fact eom (stage 7) f i u` by
    (rpt strip_tac >> disj2_tac >>
     qpat_assum `^endpoint_source_cover`
       (drule_all_then (qx_choose_then `ws` assume_tac)) >>
     qpat_assum `raw_reachable v7 (stage 7) f i (u with vs_gas_readings := ws)` (fn reach =>
       qpat_assum `!fn i u. raw_reachable _ (stage 7) _ _ _ ==> _`
         (mp_tac o SIMP_RULE (srw_ss()) [lowered_mem_fact_gas_readings] o C MATCH_MP reach)) >>
     qpat_assum `LENGTH u.vs_requests <= k` (fn bound =>
       disch_then (ACCEPT_TAC o C MATCH_MP bound))) >>
  `!bb' m.
     lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb' /\
     s8.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - s8.vs_inst_idx) (DROP s8.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - s8.vs_inst_idx) (DROP s8.vs_inst_idx bb'.bb_instructions))) <
       LENGTH s8.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - s8.vs_inst_idx) (DROP s8.vs_inst_idx bb'.bb_instructions))))
               s8.vs_gas_readings of
       [] => 0w
     | r :: _ => r` by
    (rpt gen_tac >> strip_tac >>
     `bb' = bb8` by
       (qpat_assum `lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb'` mp_tac >>
        qpat_assum `lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb8`
          (fn lookup => PURE_REWRITE_TAC [lookup, optionTheory.SOME_11]) >>
        disch_then (ACCEPT_TAC o SYM)) >>
     pop_assum SUBST_ALL_TAC >>
     qpat_assum `lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb8` (fn lookup =>
       qpat_assum `!bb. lookup_block _ _ = SOME bb ==> gas_ahead_agree _ _ _ _ _`
         (mp_tac o Q.SPECL [`bb8`, `m`] o PURE_REWRITE_RULE [gas_ahead_agree_def]
           o C MATCH_MP lookup o Q.SPEC `bb8`)) >>
     simp[DROP_APPEND1] >>
     qabbrev_tac `ng = LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - s8.vs_inst_idx) (DROP s8.vs_inst_idx bb8.bb_instructions)))` >>
     Cases_on `DROP ng s8.vs_gas_readings`
     >- (`F` suffices_by simp_tac bool_ss [] >>
         qpat_assum `DROP ng s8.vs_gas_readings = []`
           (mp_tac o REWRITE_RULE [DROP_EQ_NIL]) >>
         qpat_assum `ng < LENGTH s8.vs_gas_readings` mp_tac >>
         decide_tac) >>
     simp_tac (srw_ss()) []) >>
  mp_tac replay_selected_memory >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> simp[])) >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (DISJ_CASES_THEN2 assume_tac
      (qx_choose_then `selected_bb` (map_every assume_tac o CONJUNCTS)))) >>
  disch_tac
  >- (qpat_assum `cfg_norm_joint_cursors _ _ _ _ _` mp_tac >>
      qpat_assum `in_static_abort_prefix fn8 s8` mp_tac >>
      qpat_assum `~in_static_abort_prefix fn9 s9` mp_tac >>
      POP_ASSUM_LIST (K all_tac) >> metis_tac[request_cut_cfg_static_prefix])
  >- (disj1_tac >> replay_endpoint_cfg_memory_fact) >>
  `selected_bb = bb8` by
    (qpat_assum `lookup_block s8.vs_current_bb fn8.fn_blocks = SOME selected_bb` mp_tac >>
     qpat_assum `lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb8`
       (fn eq => PURE_REWRITE_TAC [eq, optionTheory.SOME_11]) >>
     disch_then (ACCEPT_TAC o SYM)) >>
  pop_assum SUBST_ALL_TAC >>
  `fn_inst_wf fn8` by
    (qpat_assum `raw_reachable vs0 (stage 8) fn8 inst8 s8`
       (mp_tac o CONJUNCT1 o MATCH_MP contextRawReachableTheory.raw_reachable_members) >>
     qpat_assum `o1_ctx_shape (stage 8)`
       (mp_tac o Q.SPEC `fn8` o REWRITE_RULE [EVERY_MEM] o
        cj 3 o REWRITE_RULE [o1_ctx_shape_def]) >>
     POP_ASSUM_LIST (K all_tac) >> simp[o1_fn_shape_def]) >>
  mp_tac (Q.INST [`C8` |-> `stage 8`, `C9` |-> `stage 9`,
    `h8` |-> `hist8`, `h9` |-> `hist9`, `view` |-> `o1_walk_view rpolicy 8`,
    `current` |-> `(current0,current1)`, `X` |-> `T`,
    `pad` |-> `gas_pad orc (p:(num # num) list) (d:num) bb8 s8`] request_cut_window_evidence_cfg_norm) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
      disch_tac >> disj2_tac >>
      irule createHaltRunTheory.create_halt_exempt_mono >>
      conj_tac >-
        (qpat_assum `fn_inst_wf fn8` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >>
         simp[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
      qpat_assum `create_halt_exempt _ fn8 _`
        (EXISTS_TAC o hd o snd o strip_comb o concl) >>
      asm_simp_tac (srw_ss()) [venom_state_fupdcanon])) >>
  qpat_assum `~in_static_abort_prefix fn9 s9` (fn outside =>
    disch_then (DISJ_CASES_THEN2 (fn fact => DISJ1_TAC >> ACCEPT_TAC fact)
      assume_tac o C MATCH_MP outside)) >>
  disj2_tac >> conj_tac
  >- (irule createHaltRunTheory.create_halt_exempt_mono >>
      conj_tac >-
        (qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
           (mp_tac o CONJUNCT1 o MATCH_MP contextRawReachableTheory.raw_reachable_members) >>
         qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq => PURE_REWRITE_TAC [eq]) >>
         qpat_assum `o1_ctx_shape out.po_unit.cu_context`
           (mp_tac o Q.SPEC `fn9` o REWRITE_RULE [EVERY_MEM] o
            cj 3 o REWRITE_RULE [o1_ctx_shape_def]) >>
         POP_ASSUM_LIST (K all_tac) >>
         simp[o1_fn_shape_def, fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
      qpat_assum `create_halt_exempt (\f i u. lowered_mem_fact eom (stage 9) f i u /\
                               (T \/ inst_create_size_ok i u)) fn9 _`
        (EXISTS_TAC o hd o snd o strip_comb o concl) >>
      asm_simp_tac (srw_ss()) [venom_state_fupdcanon]) >>
  conj_tac >> first_assum ACCEPT_TAC;

Resume focus_finalizer_selected_request_replay_own[endpoint_memory]:
  `EVERY wf_ssa (stage 8).ctx_functions` by
    (mp_tac (Q.INST [`C` |-> `stage 7`, `C'` |-> `stage 8`, `view` |-> `o1_walk_view rpolicy 7`] dft_stage_wf_ssa) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `LENGTH s8.vs_requests <= k` by
    (drule cfg_norm_joint_cursor_execution_frame >>
     disch_then (mp_tac o Q.AP_TERM `\s. s.vs_requests`) >> simp[execution_frame_def]) >>
  qpat_assum `inv_memory_observation inst8.inst_opcode /\ ~in_revert_forward fn8 s8 ==> _`
    (drule_all_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  qpat_x_assum `((_ \/ in_static_abort_prefix fn8 s8 /\ _) \/ ^endpoint_create_halt)`
    (DISJ_CASES_THEN2 assume_tac (fn halt =>
      assume_tac halt >> suspend "endpoint_create_halt")) >>
  qpat_x_assum `^endpoint_source_cover \/ ^endpoint_pair_inside`
    (DISJ_CASES_THEN2 assume_tac assume_tac)
  >- replay_endpoint_bounded_source >>
  qpat_x_assum `(_ \/ in_static_abort_prefix fn8 s8 /\ _)`
    (DISJ_CASES_THEN2 strip_assume_tac (fn static =>
      qpat_assum `cfg_norm_joint_cursors _ _ _ _ _` mp_tac >>
      mp_tac (CONJUNCT1 static) >>
      POP_ASSUM_LIST (K all_tac) >> metis_tac[request_cut_cfg_static_prefix])) >>
  suspend "endpoint_paired_inside"
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_paired_inside]:
  rename1 `raw_reachable v7 (stage 7) fn7 inst8 (u with vs_gas_readings := ws)` >>
  `LENGTH u.vs_requests <= k` by
    (qpat_assum `^endpoint_pair_inside` (drule_then ACCEPT_TAC)) >>
  `lowered_mem_fact eom (stage 7) fn7 inst8 u` by
    (qpat_assum `mem_inv _ (stage 7) v7`
       (assume_tac o CONJUNCT2 o BETA_RULE o REWRITE_RULE [mem_inv_raw_reachable]) >>
     qpat_assum `raw_reachable v7 (stage 7) fn7 inst8 (u with vs_gas_readings := ws)` (fn reach =>
       qpat_assum `!fn i u. raw_reachable _ (stage 7) _ _ _ ==> _`
         (mp_tac o SIMP_RULE (srw_ss()) [lowered_mem_fact_gas_readings] o C MATCH_MP reach)) >>
     qpat_assum `LENGTH u.vs_requests <= k` (fn bound =>
       disch_then (ACCEPT_TAC o C MATCH_MP bound))) >>
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `initial` |-> `vs0`,
    `src` |-> `fn7`, `dst` |-> `fn8`, `inst` |-> `inst8`, `u` |-> `u`,
    `t` |-> `s8 with vs_gas_readings := vs0.vs_gas_readings`]
      requestCutAbortObservationTheory.request_cut_retained_observation_decode) >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[]))) >>
  simp_tac (srw_ss()) [decode_read_at_gas_readings] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst_mem_ranges inst8 u = inst_mem_ranges inst8 s8` by
    (irule inv_non_dret_ranges_cong >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `lowered_mem_fact eom (stage 8) fn8 inst8 s8` by
    (qpat_assum `lowered_mem_fact eom (stage 7) fn7 inst8 u` mp_tac >>
     map_every (fn pat => qpat_assum pat mp_tac)
       [`~in_revert_forward fn7 u`, `~in_revert_forward fn8 s8`,
        `inst_mem_ranges inst8 u = inst_mem_ranges inst8 s8`,
        `u.vs_initial_fmp = s8.vs_initial_fmp`,
        `decode_read_at fn7 inst8 u ==> decode_read_at fn8 inst8 s8`] >>
     POP_ASSUM_LIST (K all_tac) >> simp[lowered_mem_fact_def, lowered_mem_ok_def] >>
     metis_tac[]) >>
  disch_tac >> disj1_tac >> replay_endpoint_cfg_memory_fact
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_create_halt]:
  qpat_x_assum `^endpoint_create_halt`
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (qx_choosel_then [`src_fn`, `src_bb`, `create`, `stop`, `offset`, `ws`]
        (map_every assume_tac o CONJUNCTS)))) >>
  `s8.vs_requests = s9.vs_requests` by
    (drule cfg_norm_joint_cursor_execution_frame >> strip_tac >>
     qpat_assum `execution_frame s8 = execution_frame s9`
       (mp_tac o Q.AP_TERM `\s. s.vs_requests`) >> simp[execution_frame_def]) >>
  Cases_on `LENGTH stop.vs_requests <= k`
  >- replay_create_abort_before_cut ``src_fn:ir_function`` ``create:instruction`` ``stop:venom_state`` >>
  `^endpoint_source_cover` by
    (qx_genl_tac [`a`, `b`, `f`, `i`, `u`] >> strip_tac >>
     qpat_assum `!a b f i u. ev_reachable orc vs0 (stage 7) a b f i u ==> _`
       drule >> simp_tac bool_ss []) >>
  qpat_x_assum `fn8 = dft_fn src_fn` (K all_tac) >>
  replay_endpoint_bounded_source
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_canonical_exemption]:
  qpat_assum `~in_static_abort_prefix fn9 s9` (fn outside =>
    qpat_assum `^endpoint_local_memory`
      (DISJ_CASES_THEN2
        (fn ok => qpat_assum `~lowered_mem_ok _ _ _ fn9 inst9 s9`
          (fn bad => CONTR_TAC (MP (NOT_ELIM bad) ok)))
        (map_every assume_tac o CONJUNCTS) o C MATCH_MP outside)) >>
  qpat_assum `!gas_bb. lookup_block _ _ = SOME gas_bb ==> gas_ahead_agree _ _ _ _ _`
    (qspec_then `bb8` (drule_then assume_tac)) >>
  suspend "endpoint_local_exemption"
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_guard_returned]:
  replay_endpoint_guard_returned
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_other_pad]:
  `lowered_mem_ok eom (w2n s9.vs_initial_fmp) (stage 9) fn9 inst9 s9` by
    (qpat_assum `~(~in_static_abort_prefix fn9 s9 /\ _)` mp_tac >> simp[]) >>
  `context_source_memory_writes_disjoint cpl inst9 s9` by
    drule_all_then ACCEPT_TAC lowered_writes_disjoint >>
  disj2_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `source_memory_reads_disjoint cpl inst9 s9`
  >- suspend "endpoint_other_pad_terminal" >>
  disj1_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  disj2_tac >> CCONTR_TAC >>
  drule_all_then (fn reads => qpat_assum `~source_memory_reads_disjoint cpl inst9 s9`
    (CONTR_TAC o C MATCH_MP reads)) lowered_reads_disjoint
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_other_pad_terminal]:
  disj2_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  `?bb9. lookup_block s9.vs_current_bb fn9.fn_blocks = SOME bb9 /\
          get_instruction bb9 s9.vs_inst_idx = SOME inst9` by
    (`wf_function fn9` by
       (qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
          (mp_tac o MATCH_MP (SPEC_ALL raw_reachable_wf)) >>
        disch_then (fn th => qpat_assum `EVERY wf_function (stage 9).ctx_functions`
          (ACCEPT_TAC o MATCH_MP th))) >>
     `active_inst fn9 inst9 s9` by
       (qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
          (ACCEPT_TAC o MATCH_MP (SPEC_ALL contextRawReachableTheory.raw_reachable_active))) >>
     drule_all_then ACCEPT_TAC wf_active_lookup) >>
  `Eff_MEMORY NOTIN write_effects inst9.inst_opcode` by
    (mp_tac (Q.INST [`M` |-> `lowered_mem_fact eom (stage 9)`, `fn` |-> `fn9`,
       `bb` |-> `bb9`, `inst` |-> `inst9`,
       `s` |-> `s9 with <|vs_gas_readings := s9.vs_gas_readings ++ other_pad;
                          vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>`]
      createHaltRunTheory.create_halt_exempt_no_memory_write) >>
     simp[venom_state_fupdcanon]) >>
  `inst9.inst_opcode <> CODECOPY` by
    (strip_tac >> qpat_assum `Eff_MEMORY NOTIN write_effects inst9.inst_opcode` mp_tac >>
     qpat_assum `inst9.inst_opcode = CODECOPY` (fn opcode =>
       simp_tac (srw_ss()) [opcode, venomEffectsTheory.write_effects_def,
         venomEffectsTheory.empty_effects_def])) >>
  qpat_assum `(inst9 = inst8 /\ inst8.inst_opcode <> INVOKE /\ _) \/ _` mp_tac >>
  qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq => PURE_REWRITE_TAC [eq]) >>
  qpat_assum `source_memory_reads_disjoint cpl inst9 s9` (fn reads =>
    qpat_assum `context_source_memory_writes_disjoint cpl inst9 s9` (fn writes =>
      qpat_assum `inst9.inst_opcode <> CODECOPY` (fn opcode =>
        simp_tac (srw_ss()) [visit_memory_guard_def, reads, writes, opcode]))) >>
  disch_then (CONJUNCTS_THEN2 SUBST_ALL_TAC ACCEPT_TAC)
QED

Resume focus_finalizer_selected_request_replay_own[static_crossing]:
  replay_static_crossing
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_visit]:
  replay_endpoint_visit
QED

val replay_v7_entry_facts =
  map_every (fn pat => qpat_assum pat mp_tac)
    [`code_layout_valid vs0`, `fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs0`,
     `o1_initial_state_ok vs0`, `vs0.vs_fmp = vs0.vs_initial_fmp`] >>
  qpat_assum `v7 = _` SUBST1_TAC >>
  simp[NoAsms, o1_initial_state_ok_def, lowerDloadDefsTheory.code_layout_valid_def,
    fmp_variant_room_def];

Resume focus_finalizer_selected_request_replay_own[endpoint_native_stop]:
  replay_endpoint_native_stop
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_native_success]:
  replay_endpoint_native_success
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_native_beyond_cut]:
  `trace_context native_fuel (stage 7) v7 =
    trace_blocks [] 0 native_fuel (stage 7) root_sf
      (root_entry with vs_gas_readings := raw ++ [0w])` by
    (map_every (fn pat => qpat_assum pat mp_tac)
       [`(stage 7).ctx_entry = SOME nm`, `lookup_function nm (stage 7).ctx_functions = SOME root_sf`,
        `fn_entry_label root_sf = SOME lbl7`, `root_entry = _`, `Abbrev (v7 = _)`] >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[markerTheory.Abbrev_def, trace_context_def, trace_function_def, venom_state_fupdcanon] >>
     metis_tac[]) >>
  `trace_context native_fuel (stage 7) v7 =
    before ++ ((p,d,inst8.inst_id),sf,inst8,u7)::after` by
    (qpat_assum `trace_context native_fuel (stage 7) v7 = trace_blocks _ _ _ _ _ _`
       (PURE_REWRITE_TAC o single) >>
     qpat_assum `trace_blocks [] 0 native_fuel _ _ _ =
       before ++ [((p,d,inst8.inst_id),sf,inst8,u7)] ++ after`
       (ACCEPT_TAC o PURE_REWRITE_RULE [APPEND, GSYM APPEND_ASSOC])) >>
  `trace_agrees orc before` by
    (mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `tr` |-> `before`,
       `q8` |-> `JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8`,
       `n` |-> `LENGTH (Kcut:((num # num) list # num # num) list)`]
       request_cut_packet_mask_prefix_agree) >>
     (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
        TRY (qpat_assum `keys = Kcut ++ kr` (fn eq => PURE_REWRITE_TAC [eq])) >>
        simp_tac (srw_ss()) [TAKE_LENGTH_APPEND] >>
        map_every (fn pat => qpat_assum pat (fn eq => PURE_REWRITE_TAC [eq]))
          [`LENGTH Kcut = LENGTH gs`, `raw = gs ++ gr`, `trace_gas before = ZIP (Kcut,gs)`] >>
        simp_tac (srw_ss()) [TAKE_LENGTH_APPEND])) >>
     simp_tac bool_ss [Abbr `orc`, focus_gas_oracle_def]) >>
  `inst8.inst_opcode <> GAS` by
    (qpat_assum `inv_memory_observation inst8.inst_opcode` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `inst8.inst_opcode` >>
     simp[inv_memory_observation_def]) >>
  `k < LENGTH u7.vs_requests` by decide_tac >>
  qx_genl_tac [`a`, `b`, `f`, `i`, `u`] >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `stage 7`, `initial` |-> `vs0`, `fuel` |-> `native_fuel`,
    `filling` |-> `raw ++ [0w]`, `pre` |-> `before`, `fn` |-> `sf`,
    `i` |-> `inst8`, `s` |-> `u7`, `a` |-> `a`, `e` |-> `b`, `g` |-> `f`,
    `inst` |-> `i`, `t` |-> `u`] request_cut_native_event_cover_before_count) >>
  qpat_assum `Abbrev (v7 = _)`
    (fn eq => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_local_exemption]:
  qpat_assum `create_halt_exempt (lowered_mem_fact eom (stage 9)) _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [create_halt_exempt_def]) >>
  `fn_inst_wf fn9` by
    (qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
       (mp_tac o CONJUNCT1 o MATCH_MP contextRawReachableTheory.raw_reachable_members) >>
     qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq => PURE_REWRITE_TAC [eq]) >>
     qpat_assum `o1_ctx_shape out.po_unit.cu_context`
       (mp_tac o Q.SPEC `fn9` o REWRITE_RULE [EVERY_MEM] o
        cj 3 o REWRITE_RULE [o1_ctx_shape_def]) >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[o1_fn_shape_def]) >>
  `EVERY inst_wf bb.bb_instructions` by
    (qpat_assum `lookup_block s9.vs_current_bb fn9.fn_blocks = SOME bb`
       (mp_tac o MATCH_MP lookup_block_MEM) >>
     qpat_assum `fn_inst_wf fn9`
       (mp_tac o Q.SPEC `bb` o REWRITE_RULE [fn_inst_wf_def]) >>
     POP_ASSUM_LIST (K all_tac) >> simp[EVERY_MEM]) >>
  qpat_assum `EVERY inst_wf bb.bb_instructions`
    (fn wf => qpat_assum `create_halt_run (lowered_mem_fact eom (stage 9)) fn9 bb _ {} _`
      (mp_tac o MATCH_MP createHaltRunPinTheory.create_halt_run_pin o CONJ wf)) >>
  disch_then (qx_choosel_then [`pin_RQ`, `pin_SZ`, `pin_rq`, `pin_RD`] strip_assume_tac) >>
  suspend "endpoint_local_request_agreement"
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_local_request_agreement]:
  qpat_x_assum `^endpoint_selected_create`
    (qx_choosel_then [`sel_j`, `sel_fn7`, `sel_bb7`, `sel_create`, `sel_src`, `sel_offset`]
      (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `ev_step orc p d 0 (stage 7) sel_create sel_src = Abort _ _ \/ _`
    (DISJ_CASES_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac
        (qx_choose_then `sel_post` (map_every assume_tac o CONJUNCTS))))
  >- suspend "endpoint_local_create_abort" >>
  qpat_assum `^endpoint_source_cover`
    (qspecl_then [`p`, `d`, `sel_fn7`, `sel_create`, `sel_src`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `sel_tape` assume_tac) >>
  `sel_create.inst_opcode <> GAS /\ sel_create.inst_opcode <> INVOKE` by
    (qpat_assum `MEM sel_create.inst_opcode [CREATE; CREATE2]`
      (strip_assume_tac o REWRITE_RULE [MEM]) >> asm_simp_tac (srw_ss()) []) >>
  `step_inst 0 (stage 7) sel_create sel_src = OK sel_post` by
    (qpat_assum `sel_create.inst_opcode <> GAS` (fn ng =>
      qpat_assum `sel_create.inst_opcode <> INVOKE` (fn ni =>
        qpat_assum `ev_step orc p d 0 (stage 7) sel_create sel_src = OK sel_post`
          (ACCEPT_TAC o REWRITE_RULE [MATCH_MP ev_step_ordinary (CONJ ng ni)])))) >>
  `step_inst 0 (stage 7) sel_create (sel_src with vs_gas_readings := sel_tape) =
    OK (sel_post with vs_gas_readings := sel_tape)` by
    (mp_tac (Q.SPECL [`0`, `stage 7`, `sel_create`, `sel_src`, `sel_tape`]
      (CONJUNCT1 frame_read_free_replay)) >>
     qpat_assum `step_inst 0 (stage 7) sel_create sel_src = OK sel_post`
       (fn step => asm_simp_tac bool_ss [Once gas_count_step_def, step, instIdxIndepTheory.exec_result_map_def])) >>
  `o1_initial_state_ok v7 /\ v7.vs_fmp = v7.vs_initial_fmp /\
   code_layout_valid v7 /\ fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) v7`
    by replay_v7_entry_facts >>
  `LENGTH (sel_src with vs_gas_readings := sel_tape).vs_requests = k` by
    (qpat_assum `LENGTH sel_src.vs_requests = k` mp_tac >> simp[NoAsms]) >>
  `k < LENGTH (sel_post with vs_gas_readings := sel_tape).vs_requests` by
    (qpat_assum `k < LENGTH sel_post.vs_requests` mp_tac >> simp[NoAsms]) >>
  `clip = (vs with vs_outcomes := TAKE (k - LENGTH vs.vs_requests) vs.vs_outcomes) /\
   clip7 = (v7 with vs_outcomes := TAKE (k - LENGTH v7.vs_requests) v7.vs_outcomes)` by
    (map_every (fn pat => qpat_assum pat (PURE_REWRITE_TAC o single))
      [`clip = (vs with vs_outcomes := short)`,
       `clip7 = (v7 with vs_outcomes := short)`,
       `short = TAKE (k - LENGTH vs0.vs_requests) vs0.vs_outcomes`,
       `vs = _`, `v7 = _`] >>
     simp[NoAsms]) >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  mp_tac (INST [mk_var ("supply", ``:ir_supply``) |-> mk_var ("t", ``:ir_supply``)]
    (Q.INST [`rp` |-> `rpolicy`, `entry` |-> `nm`, `vi` |-> `vs`, `i` |-> `inst`, `u` |-> `post`,
    `gn` |-> `sel_fn7`, `j` |-> `sel_create`, `fuel'` |-> `0`,
    `t` |-> `sel_src with vs_gas_readings := sel_tape`,
    `z` |-> `sel_post with vs_gas_readings := sel_tape`] request_cut_pre_dft_recording)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (assume_tac o cj 2) >>
  suspend "endpoint_local_window_agreement"
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_local_create_abort]:
  `~vs0.vs_call_ctx.cc_static` by
    (qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
       (mp_tac o MATCH_MP (SPEC_ALL dftGasInvOracleFrameTheory.raw_reachable_call_ctx)) >>
     disch_then (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  qpat_assum `^endpoint_source_cover`
    (qspecl_then [`p`, `d`, `sel_fn7`, `sel_create`, `sel_src`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `ws` assume_tac) >>
  replay_create_abort_before_cut ``sel_fn7:ir_function`` ``sel_create:instruction`` ``sel_src:venom_state``
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_local_window_agreement]:
  qabbrev_tac `pad8 = gas_pad orc p d bb8 s8` >>
  qabbrev_tac `at8 = s8 with <|vs_gas_readings := s8.vs_gas_readings ++ pad8;
                       vs_outcomes := TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes|>` >>
  qabbrev_tac `at9 = s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad8;
                       vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>` >>
  `(s9 with <|vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes;
              vs_gas_readings := s9.vs_gas_readings ++ pad8|>) = at9` by
    simp[Abbr `at9`, venom_state_fupdcanon] >>
  pop_assum (fn eq => RULE_ASSUM_TAC (PURE_REWRITE_RULE [eq])) >>
  `EVERY inst_wf bb8.bb_instructions` by
    (qpat_assum `o1_ctx_shape (stage 8)` mp_tac >>
     qpat_assum `MEM fn8 (stage 8).ctx_functions` mp_tac >>
     qpat_assum `lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb8`
       (mp_tac o MATCH_MP lookup_block_MEM) >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[o1_ctx_shape_def, o1_fn_shape_def, fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  `LENGTH s8.vs_requests <= k /\ ~s8.vs_call_ctx.cc_static` by
    (drule cfg_norm_joint_cursor_execution_frame >>
     disch_then (fn frame => map_every (fn fld => mp_tac (Q.AP_TERM fld frame))
       [`\s. s.vs_requests`, `\s. s.vs_call_ctx`]) >>
     qpat_assum `LENGTH s9.vs_requests <= k` mp_tac >>
     qpat_assum `~s9.vs_call_ctx.cc_static` mp_tac >>
     simp[NoAsms, execution_frame_def]) >>
  `EVERY wf_ssa (stage 8).ctx_functions` by drule_all_then ACCEPT_TAC dft_stage_wf_ssa >>
  qpat_assum `create_halt_run _ fn8 bb8 sel_j {} at8` (fn run =>
    qpat_assum `EVERY inst_wf bb8.bb_instructions`
      (mp_tac o MATCH_MP createHaltRunPinTheory.create_halt_run_pin o C CONJ run)) >>
  disch_then (qx_choosel_then [`stage8_RQ`, `stage8_SZ`, `stage8_rq`, `stage8_RD`]
    (map_every assume_tac o CONJUNCTS)) >>
  `create_halt_run (\f i st. lowered_mem_fact eom (stage 8) f i st /\
      (st.vs_inst_idx = sel_j ==> st.vs_requests = stage8_RQ /\
        eval_operand (EL 2 i.inst_operands) st = SOME stage8_SZ))
    fn8 bb8 sel_j {} at8` by
    (irule createHaltRunTheory.create_halt_run_mono >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `create_halt_run _ fn8 bb8 sel_j {} at8` (fn pin =>
       let val fields = hd (snd (strip_comb (concl pin))) in
         qexistsl_tac [`^fields`, `{}:string set`] >>
         simp[NoAsms, pin]
       end)) >>
  mp_tac (Q.INST [`C8` |-> `stage 8`, `C9` |-> `stage 9`,
    `h8` |-> `hist8`, `h9` |-> `hist9`, `view` |-> `o1_walk_view rpolicy 8`,
    `current` |-> `(current0,current1)`, `j` |-> `sel_j`, `pad` |-> `pad8`,
    `RQ` |-> `stage8_RQ`, `SZ` |-> `stage8_SZ`] request_cut_pinned_window_cfg_norm) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
    qpat_assum `Abbrev (at8 = _)` (fn eq => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
    first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (at9 = _)` (fn eq => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
  disch_then (qx_choose_then `image_bb` (map_every assume_tac o (fn th => CONJUNCTS (CONJUNCT1 th) @ [CONJUNCT2 th]))) >>
  `image_bb = bb` by
    (qpat_assum `lookup_block s9.vs_current_bb fn9.fn_blocks = SOME image_bb` mp_tac >>
     qpat_assum `lookup_block s9.vs_current_bb fn9.fn_blocks = SOME bb`
       (fn eq => PURE_REWRITE_TAC [eq, optionTheory.SOME_11]) >>
     disch_then (ACCEPT_TAC o SYM)) >>
  pop_assum SUBST_ALL_TAC >>
  `sel_j = j'` by
    (qpat_assum `create_halt_run _ fn9 bb sel_j {} at9` (fn sel =>
     qpat_assum `create_halt_run (lowered_mem_fact eom (stage 9)) fn9 bb j' {} at9`
        (ACCEPT_TAC o MATCH_MP createHaltRunTheory.create_halt_run_end_unique o CONJ sel))) >>
  `j' < LENGTH bb.bb_instructions /\ EL j' bb.bb_instructions = sel_create` by
    (qpat_assum `!c. get_instruction bb8 sel_j = SOME c /\ _ ==> _`
      (qspec_then `sel_create` mp_tac) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `sel_j = j'` (fn eq => PURE_REWRITE_TAC [eq, get_instruction_def]) >>
     Cases_on `j' < LENGTH bb.bb_instructions` >> simp[]) >>
  `gas_ahead_agree_upto orc p d fn8 at8 (k - LENGTH s8.vs_requests)` by
    (irule gas_ahead_agree_upto_bridge >> first_assum ACCEPT_TAC) >>
  qpat_assum `inv_memory_observation inst8.inst_opcode` (fn obs =>
    qpat_assum `~in_revert_forward fn8 s8` (fn outside =>
      qpat_assum `inv_memory_observation inst8.inst_opcode /\ ~in_revert_forward fn8 s8 ==> _`
        (assume_tac o CONJUNCT1 o CONJUNCT2 o C MATCH_MP (CONJ obs outside)))) >>
  qspecl_then [`rpolicy`, `o1_walk_view rpolicy 8`, `stage 7`, `stage 8`, `stage 9`,
    `orc`, `vs0`, `p`, `d`, `sel_fn7`, `sel_bb7`, `sel_create`, `sel_src`,
    `sel_post`, `sel_offset`, `k`, `(schedules,(current0,current1),saved)`,
    `stk8`, `PG8`, `G8`, `tn8`, `fn8`, `inst8`, `s8`, `oms8`, `om8`, `hs8`, `hist8`,
    `stk9`, `PG9`, `G9`, `tn9`, `fn9`, `inst9`, `s9`, `oms9`, `om9`, `hs9`, `hist9`,
    `lowered_mem_fact eom (stage 9)`, `bb`, `j'`, `pad8`, `pin_RQ`, `pin_SZ`,
    `pin_rq`, `pin_RD`] mp_tac window_exit_request_eq >>
  impl_tac >-
    (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     map_every (fn pat => qpat_assum pat (fn eq =>
       PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]))
        [`Abbrev (at8 = _)`, `Abbrev (at9 = _)`] >>
     (first_assum ACCEPT_TAC ORELSE
       qpat_assum `EL j' bb.bb_instructions = sel_create` (fn eq =>
         ACCEPT_TAC (BETA_RULE (Q.AP_TERM `\i. i.inst_id` eq))))) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `pin_rq = EL k (call_requests es0)` suffices_by
    (disch_then (PURE_REWRITE_TAC o single o SYM) >>
     qpat_assum `EL k sel_post.vs_requests = pin_rq` (fn eq =>
       PURE_REWRITE_TAC [GSYM eq]) >>
     qpat_assum `request_agree_except D (EL k post.vs_requests) _` mp_tac >>
     simp[NoAsms]) >>
  suspend "endpoint_local_recording_exit"
QED

val endpoint_window_gas_covered = ``
  LENGTH (FILTER (\i. i.inst_opcode = GAS)
    (TAKE (j' - s9.vs_inst_idx) (DROP s9.vs_inst_idx bb.bb_instructions))) <=
  LENGTH s9.vs_gas_readings``;

val endpoint_symbolic_prefix = ``
  ?n a sym.
    sym_steps_own prog (asm_data_env prog' vs0.vs_code) vs0.vs_code n
      (sym_init (entry_asm_state vs0 es0)) = SymOK sym /\
    normal_frame_symbolic_plan_own T (lo_reloc prog prog')
      (asm_data_env prog' vs0.vs_code) vs0.vs_code rpolicy out.po_unit cpl
      prog vs0 es0 (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) a sym
``;

val endpoint_symbolic_setup = ``
  focus_s7_symbolic_context_own T out.po_unit prog /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM (asm_data_env prog' vs0.vs_code)) /\
  asm_data_env_lo_ok (lo_reloc prog prog') prog (asm_data_env prog' vs0.vs_code)
    vs0.vs_code
``;

Resume focus_finalizer_selected_request_replay_own[endpoint_local_recording_exit]:
  `codegen_context_obligations (\_ _ _ _. F) out.po_unit.cu_context cpl` by
    (irule o1_pipeline_codegen_obligations >>
     simp[codegen_memory_obligations_def] >> qexistsl_tac [`rpolicy`, `unit`] >>
     first_assum ACCEPT_TAC) >>
  Q.SUBGOAL_THEN `^endpoint_symbolic_setup /\ ^endpoint_symbolic_prefix`
    (CONJUNCTS_THEN2 (map_every assume_tac o CONJUNCTS)
      (qx_choosel_then [`window_fuel`,`window_ast`,`window_ss`]
         (map_every assume_tac o CONJUNCTS)))
  >- (Cases_on `fin = asm_opt_finalizer`
      >- suspend "endpoint_local_optimized_exit" >>
      suspend "endpoint_local_identity_exit") >>
  suspend "endpoint_local_window_exit"
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_local_optimized_exit]:
  conj_tac >- (qpat_assum `fin = asm_opt_finalizer ==> ^endpoint_symbolic_setup`
    (drule_then ACCEPT_TAC)) >>
  qpat_assum `fin = asm_opt_finalizer ==> sym_steps_own _ _ _ asm_fuel _ = SymOK ss /\
      _ /\ focus_s7_symbolic_context_own T _ _ /\ asm_data_env_lo_ok _ _ _ _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`asm_fuel`,`ast`,`ss`] >> asm_rewrite_tac[]
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_local_identity_exit]:
  `fin = K SOME` by
    (qpat_assum `fin IN accepted_finalizers` mp_tac >>
     qpat_assum `fin <> asm_opt_finalizer` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[accepted_finalizers_def]) >>
  `prog' = prog` by
    (qpat_assum `fin = K SOME ==> prog' = prog /\ _` (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  `label_flow_own_ok out.po_unit.cu_context` by
    (mp_tac (Q.INST [`rp` |-> `rpolicy`] focus_opt_label_flow_own) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `sym_unit_static_ok out.po_unit /\ asm_static_wf prog` by
    (mp_tac (Q.INST [`rp` |-> `rpolicy`] focus_opt_static_assembly) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `^endpoint_symbolic_setup` by
    (mp_tac (Q.INST [`p` |-> `prog`, `q` |-> `prog'`, `code` |-> `vs0.vs_code`]
      lo_reloc_data_env) >>
     simp[focus_s7_symbolic_context_own_def]) >>
  conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `joint_trace vs0 out.po_unit.cu_context q90 evs9 qs9
       (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9)` by
    (qpat_assum `stage 9 = out.po_unit.cu_context` (PURE_REWRITE_TAC o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  `EL (LENGTH evs9) (q90::qs9) =
    JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9` by
    (qpat_assum `joint_trace vs0 (stage 9) q90 evs9 qs9 _`
      (ACCEPT_TAC o MATCH_MP joint_trace_endpoint)) >>
  mp_tac (Q.INST [`unit` |-> `out.po_unit`, `q0` |-> `q90`, `evs` |-> `evs9`,
      `qs` |-> `qs9`, `qlast` |->
        `JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9`,
      `env` |-> `asm_data_env prog' vs0.vs_code`]
      (Q.SPECL [`T`,`lo_reloc prog prog'`,`vs0.vs_code`,
          `LENGTH (evs9:origin_event option list)`]
        normal_frame_symbolic_trace_prefix_own)) >>
  impl_tac >-
    (asm_simp_tac (srw_ss()) [] >>
     qx_genl_tac [`m`,`framesR`,`guardsR`,`globalR`,`taintR`,`fnR`,`instR`,
       `sR`,`originsR`,`originR`,`shapesR`,`histR`] >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!m. m < LENGTH evs9 ==> align m <= j /\ _`
       (qspec_then `m` (drule_then mp_tac)) >>
     Cases_on `EL (align m) (q80::qs8)` >>
     simp[focus_s7_symbolic_guard_own_def] >> strip_tac >> asm_rewrite_tac []) >>
  disch_then (qx_choosel_then [`n`,`a`,`sr`] strip_assume_tac) >>
  qexistsl_tac [`n`,`a`,`sr`] >>
  conj_tac >-
    (qpat_assum `sym_steps_mode T _ _ _ n _ = SymOK sr`
      (ACCEPT_TAC o SIMP_RULE (srw_ss()) [sym_steps_mode_def])) >>
  qpat_assum `EL (LENGTH evs9) (q90::qs9) = JointConfig _ _ _ _ _ _ _ _ _ _ _`
    (fn visit => qpat_assum
      `normal_frame_symbolic_plan_own T _ _ _ _ _ _ _ _ _ (EL (LENGTH evs9) (q90::qs9)) a sr`
      (ACCEPT_TAC o REWRITE_RULE [visit]))
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_local_window_exit]:
  `joint_config_reachable vs0 out.po_unit.cu_context
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9)` by
    (qpat_assum `stage 9 = out.po_unit.cu_context` (PURE_REWRITE_TAC o single o SYM) >>
     qpat_assum `joint_trace vs0 (stage 9) q90 evs9 qs9 _`
       (ACCEPT_TAC o MATCH_MP joint_trace_reachable)) >>
  `s9.vs_initial_fmp = vs0.vs_initial_fmp` by
    (qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
       (ACCEPT_TAC o MATCH_MP (SPEC_ALL ctxLookupAgreeTheory.raw_reachable_initial_fmp))) >>
  `create_halt_run (\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint cpl i u)
    fn9 bb j' {} at9` by
    (irule createHaltRunTheory.create_halt_run_mono >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`lowered_mem_fact eom (stage 9)`, `{}:string set`] >>
     simp[] >> rpt gen_tac >> simp[Abbr `at9`] >> strip_tac >>
     Cases_on `decode_read_at fn9 i u` >> simp[] >>
     `~in_revert_forward fn9 u` by
       (map_every (fn pat => qpat_assum pat mp_tac)
          [`lookup_block s9.vs_current_bb fn9.fn_blocks = SOME bb`,
           `u.vs_current_bb = s9.vs_current_bb`,
           `get_instruction bb u.vs_inst_idx = SOME i`,
           `i.inst_opcode <> RETURNDATACOPY`, `i.inst_opcode <> REVERT`] >>
        POP_ASSUM_LIST (K all_tac) >>
        simp[in_revert_forward_def, revert_forward_at_def, revert_forward_pair_def] >>
        metis_tac[]) >>
     mp_tac (INST [mk_var ("cp", ``:context_plan``) |-> ``cpl:context_plan``]
       (Q.INST [`ctx` |-> `out.po_unit.cu_context`, `eom` |-> `eom`,
         `fmp` |-> `w2n u.vs_initial_fmp`, `fn` |-> `fn9`,
         `inst` |-> `i`, `s` |-> `u`] lowered_reads_disjoint)) >>
     impl_tac >- (conj_tac >-
         (qpat_assum `lowered_mem_fact eom out.po_unit.cu_context fn9 i u`
            (ACCEPT_TAC o REWRITE_RULE [lowered_mem_fact_def])) >>
       conj_tac >- first_assum ACCEPT_TAC >>
       conj_tac >- first_assum ACCEPT_TAC >>
       map_every (fn pat => qpat_assum pat mp_tac)
         [`!r. MEM r cpl.cp_regions /\ _ ==> _`, `u.vs_initial_fmp = _`,
          `s9.vs_initial_fmp = _`, `vs0.vs_initial_fmp = _`] >>
       simp[NoAsms]) >>
     disch_then ACCEPT_TAC) >>
  `k - LENGTH s9.vs_requests <= LENGTH s9.vs_outcomes` by
    (qpat_assum `!rq rqs. record_request rq rqs = _` (fn record =>
      qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
        (strip_assume_tac o MATCH_MP (SPEC_ALL raw_reachable_recorded_oracle_drop) o CONJ record)) >>
     map_every (fn pat => qpat_assum pat mp_tac)
       [`k < LENGTH (call_requests es0)`, `vs0.vs_requests = []`,
        `vs0.vs_outcomes = MAP SND (call_trace es0)`, `s9.vs_outcomes = DROP _ _`] >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[call_requests_def, LENGTH_DROP] >> decide_tac) >>
  `asm_static_wf prog` by
    (qpat_assum `focus_s7_symbolic_context_own T out.po_unit prog` mp_tac >>
     simp[NoAsms, focus_s7_symbolic_context_own_def]) >>
  `asm_static_wf prog'` by
    (qspecl_then [`fin`, `rpolicy`, `prog`, `prog'`, `vs0.vs_data_section`]
       mp_tac finalizer_prefix_static >> simp[]) >>
  `asm_frame_rel prog' vs0.vs_data_section es0 (entry_asm_state vs0 es0) es0` by
    simp[GSYM asm_frame_rel_tail_nil] >>
  `(entry_asm_state vs0 es0).as_code = vs0.vs_code /\
   (entry_asm_state vs0 es0).as_pc = 0` by simp[entry_asm_state_def] >>
  `asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog'
    (asm_data_env prog' vs0.vs_code) vs0.vs_code` by
    simp[asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env] >>
  qspecl_then [`rpolicy`, `out.po_unit`, `cpl`, `prog`, `lo_reloc prog prog'`,
    `asm_data_env prog' vs0.vs_code`, `vs0`, `es0`, `stk9`, `PG9`, `G9`,
    `tn9`, `fn9`, `inst9`, `s9`, `oms9`, `om9`, `hs9`, `hist9`, `window_ast`, `window_ss`,
    `bb`, `j'`, `k - LENGTH s9.vs_requests`, `pad8`] mp_tac create_window_general >>
  qpat_assum `Abbrev (at9 = _)` (fn eq =>
    PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (strip_assume_tac o CONJUNCT1) >>
  Cases_on `^endpoint_window_gas_covered`
  >- suspend "endpoint_window_gas_covered" >>
  suspend "endpoint_window_gas_exhausted"
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_window_gas_covered]:
  qpat_assum `^endpoint_window_gas_covered ==> _`
    (drule_then (qx_choosel_then [`ht`, `RQ`, `SZ`, `rq`, `RD`] strip_assume_tac)) >>
  `RQ = pin_RQ /\ SZ = pin_SZ /\ rq = pin_rq /\ RD ++ pad8 = pin_RD` by
    (mp_tac (BETA_RULE (Q.INST
      [`M1` |-> `\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint cpl i u`,
       `M2` |-> `lowered_mem_fact eom (stage 9)`,
       `fn` |-> `fn9`, `bb` |-> `bb`, `j` |-> `j'`,
       `tv1` |-> `{}:string set`, `tv2` |-> `{}:string set`, `s` |-> `at9`, `t` |-> `at9`,
       `rq1` |-> `RQ`, `sz1` |-> `SZ`, `req1` |-> `rq`, `rd1` |-> `RD ++ pad8`,
       `rq2` |-> `pin_RQ`, `sz2` |-> `pin_SZ`, `req2` |-> `pin_rq`, `rd2` |-> `pin_RD`]
       (INST_TYPE [alpha |-> ``:ir_function``] createHaltRunPinTheory.pin_runs_agree))) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
     disch_then ACCEPT_TAC) >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  qspecl_then [`final`, `result`, `ht`, `rq`, `RD`, `SZ`, `RQ`, `es0`,
    `vs0.vs_data_section`, `asm_data_env prog' vs0.vs_code`, `entry_asm_state vs0 es0`,
    `prog'`, `prog`, `rpolicy`, `fin`] mp_tac accepted_finalizer_read_trace_general_exit >>
  (impl_tac >-
    (qpat_assum `(entry_asm_state vs0 es0).as_code = _` (PURE_REWRITE_TAC o single) >>
     rpt conj_tac >> TRY (REFL_TAC ORELSE first_assum ACCEPT_TAC) >>
     irule asm_own_read_trace_prepend >>
     qexistsl_tac [`window_fuel`, `window_ss`] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  `LENGTH RQ = k` by simp[] >>
  disch_then (DISJ_CASES_THEN2
    (fn starved => qpat_assum `~frame_resource_starved es0 result final`
      (fn no => CONTR_TAC (MP (NOT_ELIM no) starved)))
    (DISJ_CASES_THEN2
      (qx_choosel_then [`n`, `outcome`] (map_every assume_tac o CONJUNCTS))
      strip_assume_tac))
  >- (`F` suffices_by simp_tac bool_ss [] >>
      qpat_assum `call_requests es0 <<= outcome.as_requests`
        (mp_tac o MATCH_MP rich_listTheory.IS_PREFIX_LENGTH) >>
      qpat_assum `outcome.as_requests <<= RQ`
        (mp_tac o MATCH_MP rich_listTheory.IS_PREFIX_LENGTH) >>
      map_every (fn pat => qpat_assum pat mp_tac)
        [`LENGTH RQ = k`, `k < LENGTH (call_requests es0)`] >>
      POP_ASSUM_LIST (K all_tac) >> decide_tac) >>
  qpat_assum `_.as_requests = RQ ++ [rq]` (fn eq =>
    qpat_assum `_.as_requests <<= call_requests es0`
      (mp_tac o REWRITE_RULE [eq, rich_listTheory.IS_PREFIX_APPEND])) >>
  disch_then (qx_choose_then `tail` SUBST1_TAC) >>
  qpat_assum `LENGTH RQ = k` (PURE_REWRITE_TAC o single o SYM) >>
  simp[EL_APPEND_EQN]
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_window_gas_exhausted]:
  qpat_assum `~(^endpoint_window_gas_covered) ==> _`
    (drule_then (qx_choosel_then [`ht`, `RQ`] strip_assume_tac)) >>
  `LENGTH RQ <= k` by decide_tac >>
  `!req. ?m c. asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
      prog' m (entry_asm_state vs0 es0) = AsmOK c /\ c.as_requests = RQ ++ [req]` by
    (gen_tac >>
     qspecl_then [`result`, `final`, `fin`, `rpolicy`, `prog`, `prog'`, `entry_asm_state vs0 es0`,
       `asm_data_env prog' vs0.vs_code`, `vs0.vs_data_section`, `es0`, `ht`, `k`,
       `RQ`, `pin_SZ`, `req`, `[]:bytes32 list`] mp_tac
       (Q.GENL [`r0`, `final`] accepted_finalizer_read_trace_recording_exit) >>
     (impl_tac >-
       (qpat_assum `(entry_asm_state vs0 es0).as_code = _` (PURE_REWRITE_TAC o single) >>
        rpt conj_tac >> TRY (REFL_TAC ORELSE first_assum ACCEPT_TAC) >>
        qpat_assum `!SZ rq RD. asm_own_read_trace _ _ _ _ _ _ _`
          (qspecl_then [`pin_SZ`, `req`, `[]:bytes32 list`] assume_tac) >>
        irule asm_own_read_trace_prepend >>
        qexistsl_tac [`window_fuel`, `window_ss`] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (qx_choosel_then [`m`, `cb`, `cb'`] strip_assume_tac) >>
     qexistsl_tac [`m + 1`, `cb'`] >> simp[]) >>
  qpat_x_assum `!req. ?m c. _` (fn th =>
    qspec_then `(ARB:call_request) with cr_gas := NONE`
      (qx_choosel_then [`n1`, `rec1`] (map_every assume_tac o CONJUNCTS)) th >>
    qspec_then `(ARB:call_request) with cr_gas := SOME 0`
      (qx_choosel_then [`n2`, `rec2`] (map_every assume_tac o CONJUNCTS)) th) >>
  mp_tac (Q.INST [`lo` |-> `SND (compute_label_offsets prog')`,
    `o2pc` |-> `build_offset_to_pc prog'`, `prog` |-> `prog'`,
    `n` |-> `n1`, `m` |-> `n2`, `E` |-> `entry_asm_state vs0 es0`,
    `a` |-> `rec1`, `b` |-> `rec2`,
    `rq1` |-> `(ARB:call_request) with cr_gas := NONE`,
    `rq2` |-> `(ARB:call_request) with cr_gas := SOME 0`]
    request_cut_recorded_requests_unique) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (mp_tac o AP_TERM ``call_request_cr_gas``) >> simp_tac (srw_ss()) []
QED

Resume focus_finalizer_selected_request_replay_own[historical_root]:
  replay_historical_root
QED

Resume focus_finalizer_selected_request_replay_own[join_recording]:
  replay_join_recording
QED

Resume focus_finalizer_selected_request_replay_own[join_recording_finish]:
  finish_recording `sf`
QED

Resume focus_finalizer_selected_request_replay_own[earlier_native_stop]:
  replay_earlier_native_stop
QED

Resume focus_finalizer_selected_request_replay_own[exit]:
  qx_gen_tac `D` >> disch_then (map_every assume_tac o CONJUNCTS) >>
  request_cut_frame_projection_own >>
  mp_tac (BETA_RULE (PURE_REWRITE_RULE [LET_THM] request_cut_replay_own)) >>
  (impl_tac >- discharge_replay_hypotheses) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choose_then `orc` (map_every assume_tac o CONJUNCTS))
    (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS) (fn create =>
      conj_tac >- (disj2_tac >> disj2_tac >> ACCEPT_TAC create) >>
      disch_tac >> disj2_tac >> ACCEPT_TAC (CONJUNCT2 create))))
  >- (conj_tac
      >- (disj1_tac >> qexists_tac `orc` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_tac >>
      `fin = asm_opt_finalizer ==>
        (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
          ~MEM (Label "code_end") inst.inst_operands) /\
        LENGTH vs0.vs_data_section < dimword (:256) DIV 2` by
        (qpat_assum `fin = asm_opt_finalizer ==> label_flow_own_ok unit.cu_context /\ _` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
      mp_tac focus_static_replay_exit_for >>
      (impl_tac >- (rpt conj_tac >>
        (first_assum ACCEPT_TAC ORELSE (disch_tac >> first_assum ACCEPT_TAC)))) >>
      disch_then (fn exit => disj1_tac >> ACCEPT_TAC exit)) >>
  conj_tac >- (disj2_tac >> disj1_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_tac >> disj1_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (rpt gen_tac >>
    disch_then (CONJUNCTS_THEN2 (mk_asm "source_revert") kall_tac) >>
    qpat_assum `!fuel. terminates _ ==> ?u. _ = Abort ExHalt_abort u`
      (qspec_then `fuel` mp_tac) >>
    asm "source_revert" (fn th =>
      pure_rewrite_tac[th, passSimulationDefsTheory.terminates_def]) >>
    simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disj2_tac >> conj_tac >> first_assum ACCEPT_TAC
QED

Resume focus_finalizer_selected_request_replay_own[decode_read_crossing]:
  `decode_read_at fn9 inst9 s9` suffices_by
    (strip_tac >>
     `active_inst fn9 inst9 s9 /\ ~is_param_opcode inst9.inst_opcode` by
       (qpat_assum `decode_read_at fn9 inst9 s9` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >>
        simp[decode_read_at_def, active_inst_def, get_instruction_def, AllCaseEqs()] >>
        disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
        conj_tac
        >- (qexists_tac `bb` >> simp[] >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
        Cases_on `inst9.inst_opcode` >> fs[is_param_opcode_def]) >>
     `?steps out. asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
          prog' steps (entry_asm_state vs0 es0) = AsmRevert out /\
        out.as_requests = s9.vs_requests` by
       (Cases_on `fin = asm_opt_finalizer`
        >- suspend "decode_read_optimized"
        >> suspend "decode_read_identity") >>
     rename1 `asm_steps _ _ prog' steps (entry_asm_state vs0 es0) = AsmRevert out_asm` >>
     `call_requests es0 <<= s9.vs_requests` by
       (qspecl_then [`steps`, `prog'`, `vs0.vs_data_section`, `es0`,
         `entry_asm_state vs0 es0`, `es0`, `out_asm`] mp_tac asm_frame_run_requests >>
        simp[GSYM asm_frame_rel_tail_nil]) >>
     `entry_asm_state vs0 es0 with as_code := assemble prog' ++ vs0.vs_data_section =
       entry_asm_state vs0 es0` by simp[entry_asm_state_def, asm_state_component_equality] >>
     `k < LENGTH (call_requests es0)` by
       (mp_tac (Q.INST [`t` |-> `post`, `C` |-> `unit.cu_context`, `es` |-> `es0`]
         request_cut_entry_has_pending) >>
        (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[]))) >> simp[]) >>
     drule rich_listTheory.IS_PREFIX_LENGTH >> decide_tac) >>
  qpat_x_assum `(?fn7 u ws.
      raw_reachable v7 (stage 7) fn7 inst8 (u with vs_gas_readings := ws) /\
      ~in_revert_forward fn7 u /\ fn8 = dft_fn fn7 /\
      u.vs_current_bb = s8.vs_current_bb /\ ev_reachable orc vs0 (stage 7) p d fn7 inst8 u /\
      decode_read_at fn7 inst8 u) \/ decode_read_at fn9 inst9 s9`
    (DISJ_CASES_THEN2
       (choose_named ["fn7","u","ws"] (map_every assume_tac o CONJUNCTS))
       ACCEPT_TAC) >>
  `decode_read_at fn8 inst8 s8` suffices_by
    (strip_tac >> drule_all_then (ACCEPT_TAC o CONJUNCT2) cfg_norm_joint_cursor_decode_read) >>
  `inv_memory_observation inst8.inst_opcode /\ inst8.inst_opcode <> DRET` by
    (qpat_assum `decode_read_at fn7 inst8 u`
       (mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [decode_read_at_def]) >>
     POP_ASSUM_LIST (K all_tac) >>
     simp_tac bool_ss [inv_memory_observation_def, listTheory.MEM] >>
     Cases_on `inst8.inst_opcode` >> simp[]) >>
  `inst_mem_ranges inst9 s9 <> []` by
    (qpat_assum `~source_memory_reads_disjoint cpl inst9 s9` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[inst_mem_ranges_def, source_memory_reads_disjoint_def] >>
     strip_tac >> strip_tac >> fs[]) >>
  drule_all_then strip_assume_tac request_cut_cfg_guard_projection >>
  qpat_assum `inv_memory_observation inst8.inst_opcode /\ ~in_revert_forward fn8 s8 ==> _`
    (drule_all_then (assume_tac o CONJUNCT1 o CONJUNCT2)) >>
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `initial` |-> `vs0`,
    `src` |-> `fn7`, `t` |-> `s8 with vs_gas_readings := vs0.vs_gas_readings`,
    `dst` |-> `fn8`, `inst` |-> `inst8`]
      requestCutAbortObservationTheory.request_cut_retained_observation_decode) >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[]))) >>
  simp[decode_read_at_gas_readings]
QED

Resume focus_finalizer_selected_request_replay_own[decode_read_optimized]:
  qpat_assum `fin = asm_opt_finalizer ==>
    sym_steps_own _ _ _ _ _ = SymOK ss /\ _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  `code_labels_agree prog (lo_reloc prog prog')` by simp[lo_reloc_code_labels_agree] >>
  drule_all normal_frame_symbolic_plan_active_own >>
  disch_then (qx_choosel_then [`m`, `ready`, `rss`, `ra`, `rest`, `mem0`,
    `ret`, `srest`, `labs0`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `active_frame_symbolic_plan_own _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [active_frame_symbolic_plan_own_def]) >>
  qpat_assum `focus_s7_symbolic_context_own T out.po_unit prog`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE
      [focus_s7_symbolic_context_own_def, COND_CLAUSES]) >>
  qpat_assum `fin = asm_opt_finalizer ==> focus_s7_symbolic_context_own T _ _ /\
      (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM (asm_data_env prog' vs0.vs_code)) /\ _`
    (drule_then (assume_tac o CONJUNCT1 o CONJUNCT2)) >>
  `asm_own_protected_trace prog (asm_data_env prog' vs0.vs_code) vs0.vs_code
    s9.vs_requests 1 rss` by
    (drule_all (SIMP_RULE bool_ss [COND_CLAUSES] (Q.INST
      [`allow_own` |-> `T`, `own` |-> `vs0.vs_code`, `target_code` |-> `vs0.vs_code`]
        decode_active_protected_suffix)) >> simp[]) >>
  qpat_assum `sym_steps_mode T prog _ _ m ss = SymOK rss`
    (assume_tac o own_steps) >>
  drule_all_then assume_tac (Q.INST [`t` |-> `rss`] asm_own_protected_trace_prepend) >>
  `asm_own_protected_trace prog (asm_data_env prog' vs0.vs_code) vs0.vs_code
    s9.vs_requests 1 (sym_init (entry_asm_state vs0 es0))` by
    (irule asm_own_protected_trace_prepend >>
     qexistsl_tac [`asm_fuel`, `ss`] >> simp[]) >>
  `asm_opt_finalizer rpolicy prog = SOME prog'` by
    (qpat_assum `fin = asm_opt_finalizer` (fn eq =>
       qpat_assum `fin rpolicy prog = SOME prog'`
         (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
  `(entry_asm_state vs0 es0).as_code = vs0.vs_code` by
    simp_tac (srw_ss()) [entry_asm_state_def] >>
  mp_tac (Q.INST [`rp` |-> `rpolicy`, `p` |-> `prog`, `q` |-> `prog'`,
    `req` |-> `s9.vs_requests`, `start` |-> `entry_asm_state vs0 es0`,
    `env` |-> `asm_data_env prog' vs0.vs_code`] asm_opt_finalizer_protected_abort) >>
  (impl_tac >-
    (qpat_assum `(entry_asm_state vs0 es0).as_code = _`
       (pure_once_rewrite_tac o single) >> rpt conj_tac >>
     (first_assum ACCEPT_TAC ORELSE simp_tac (srw_ss()) [entry_asm_state_def]))) >>
  disch_then (qx_choosel_then [`n`, `exit_asm`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`n`, `exit_asm`] >> simp[]
QED

Resume focus_finalizer_selected_request_replay_own[decode_read_identity]:
  `fin = K SOME` by
    (qpat_assum `fin IN accepted_finalizers` mp_tac >>
     qpat_assum `fin <> asm_opt_finalizer` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[accepted_finalizers_def]) >>
  qpat_assum `fin = K SOME ==> normal_frame_plan _ _ _ _ _ _ _ _`
    (drule_then assume_tac) >>
  `prog' = prog` by
    (qpat_assum `fin = K SOME` (fn eq =>
       qpat_assum `fin rpolicy prog = SOME prog'`
         (mp_tac o PURE_REWRITE_RULE [eq, combinTheory.K_THM])) >> simp[]) >>
  qpat_x_assum `prog' = prog` SUBST_ALL_TAC >>
  rule_assum_tac (PURE_REWRITE_RULE [lo_reloc_refl]) >>
  drule_all normal_frame_plan_active >>
  disch_then (choose_named ["m","ready","saved_stack","ra","rest","mem0"]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `active_frame_plan _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE
      [GSYM active_frame_plan_reloc_specialize, active_frame_plan_reloc_def]) >>
  drule_all body_plan_active_inst_reloc >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `EL decode_index bb.bb_instructions = inst9` >>
  `get_instruction bb decode_index = SOME inst9` by simp[get_instruction_def] >>
  qhdtm_assum `body_plan_inv_reloc`
    (strip_assume_tac o PURE_REWRITE_RULE [body_plan_inv_reloc_def]) >>
  drule_all (SIMP_RULE bool_ss [optionTheory.OPTION_MAP_DEF, fnSimSpecTheory.cost_le_def]
    (Q.INST [`k` |-> `decode_index`, `bb` |-> `bb`,
      `d` |-> `LENGTH bb.bb_instructions - decode_index`, `q` |-> `NONE`,
      `fuel` |-> `0`] body_decode_read_revert_requests_reloc)) >>
  disch_then (choose_named ["exit_state","steps","exit_asm"]
    (map_every assume_tac o CONJUNCTS)) >>
  `exit_asm.as_requests = s9.vs_requests` by
    (qpat_assum `exit_state.vs_requests = s9.vs_requests` (SUBST1_TAC o SYM) >>
     qpat_assum `venom_asm_terminal_rel exit_state exit_asm`
       (ACCEPT_TAC o cj 6 o REWRITE_RULE [venom_asm_terminal_rel_def])) >>
  qexistsl_tac [`asm_fuel + (m + steps)`, `exit_asm`] >>
  conj_tac
  >- (irule asm_steps_compose_revert >> qexists_tac `ast` >>
      conj_tac >- first_assum ACCEPT_TAC >>
      irule asm_steps_compose_revert >> qexists_tac `ready` >> simp[]) >>
  first_assum ACCEPT_TAC
QED

val endpoint_trace_visit =
  let
    fun align_trace index =
      mp_tac (Q.INST [`C` |-> `stage 9`]
        (Q.SPECL [index,`q90`,`evs9`,`qs9`,
           `JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9`,
           `rq0`,`revs`,`rqs`,`rlast`] cut_joint_trace_execution_agrees)) >>
      impl_tac >-
        (asm_rewrite_tac [] >> decide_tac)
  in
    qx_genl_tac [`rq0`,`revs`,`rqs`,`rlast`,`ix`,`framesR`,`guardsR`,
      `globalR`,`taintR`,`fnR`,`instR`,`sR`,`originsR`,`originR`,
      `shapesR`,`histR`] >>
    disch_then (map_every assume_tac o CONJUNCTS) >>
    `ix <= LENGTH evs9` by
      (mp_tac (Q.INST [`C` |-> `stage 9`, `q0` |-> `q90`, `evs` |-> `evs9`,
          `qs` |-> `qs9`, `stk` |-> `stk9`, `PG` |-> `PG9`, `G` |-> `G9`,
          `tn` |-> `tn9`, `fn` |-> `fn9`, `inst` |-> `inst9`, `s` |-> `s9`,
          `oms` |-> `oms9`, `om` |-> `om9`, `hs` |-> `hs9`, `h` |-> `hist9`,
          `q1` |-> `rq0`, `evs'` |-> `revs`, `qs'` |-> `rqs`, `q'` |-> `rlast`,
          `j` |-> `ix`] request_cut_trace_before_memory_failure) >>
       impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
       disch_then ACCEPT_TAC) >>
    Q.SUBGOAL_THEN
      `?mframes mguards mglobal mtaint mos mo mhs mh.
         EL ix (q90::qs9) =
         JointConfig mframes mguards mglobal mtaint fnR instR sR mos mo mhs mh`
      (qx_choosel_then [`mframes`,`mguards`,`mglobal`,`mtaint`,`mos`,`mo`,`mhs`,`mh`]
         assume_tac)
    >- (align_trace `ix` >> Cases_on `EL ix (q90::qs9)` >> simp[])
  end;

val endpoint_trace_at_stop =
  `ix = LENGTH evs9` by decide_tac >>
  qpat_assum `EL ix (q90::qs9) = JointConfig mframes _ _ _ _ _ _ _ _ _ _`
    (fn visit => qpat_assum `ix = LENGTH evs9` (fn index =>
      qpat_assum `EL (LENGTH evs9) (q90::qs9) = JointConfig stk9 _ _ _ _ _ _ _ _ _ _`
        (fn stop => map_every assume_tac (CONJUNCTS
          (SIMP_RULE (srw_ss()) [index,stop] visit))))) >>
  map_every (fn pat => qpat_x_assum pat (SUBST_ALL_TAC o SYM))
    [`fn9 = fnR`,`inst9 = instR`,`s9 = sR`];

Resume focus_finalizer_selected_request_replay_own[endpoint_local_invariants]:
  `!dst x sz src off.
     inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
     code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
     FLOOKUP (lo_reloc prog prog') "code_end" = SOME off ==>
     in_static_abort_prefix fn9 s9 \/ w2n (src - n2w off) < dimword (:256) DIV 2` by
    (rpt strip_tac >>
     `s9.vs_labels = vs0.vs_labels` by
       (qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
         (ACCEPT_TAC o MATCH_MP raw_reachable_labels)) >>
     `FLOOKUP s9.vs_labels "code_end" = SOME (n2w off)` by simp[] >>
     `code_end_offset_ok
       (\ctx fn i u. raw_reachable v7 ctx fn i u /\ request_cut k u) (stage 7)` by
       simp[request_cut_def] >>
     `^endpoint_source_cover` by
       (qpat_assum `~in_static_abort_prefix fn9 s9` (fn outside =>
          qpat_assum `^endpoint_local_memory`
            (DISJ_CASES_THEN2
              (fn ok => qpat_assum `~lowered_mem_ok _ _ _ fn9 inst9 s9`
                (fn bad => CONTR_TAC (MP (NOT_ELIM bad) ok)))
              (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2) o C MATCH_MP outside))) >>
     qpat_assum `inv_memory_observation inst8.inst_opcode /\ ~in_revert_forward fn8 s8 ==> _`
       (drule_all_then (assume_tac o CONJUNCT1 o CONJUNCT2)) >>
     mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `C9` |-> `stage 9`,
       `h8` |-> `hist8`, `h9` |-> `hist9`, `current` |-> `(current0,current1)`,
       `w` |-> `src`, `bword` |-> `n2w off`]
       requestCutRetainedCodeEndTheory.selected_stop_codecopy) >>
     impl_tac >-
       (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> disj2_tac >> rpt conj_tac >>
          (first_assum ACCEPT_TAC ORELSE
           (qpat_assum `!i. i <= 9 ==> o1_ctx_shape (stage i) /\ _`
              (qspec_then `7` mp_tac) >> simp[]))) >>
     disch_then (DISJ_CASES_THEN2
       (fn th => disj1_tac >> ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 th)))
       (fn th => disj2_tac >> ACCEPT_TAC th)))
  >> `o1_ctx_shape (stage 9) /\
      max_live_eom (stage 9) = SOME eom /\
      generate_context_plan (stage 9) = SOME cpl` by
    (qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq =>
       PURE_REWRITE_TAC [eq] >>
       qpat_assum `max_live_eom (stage 9) = max_live_eom (stage 7)`
         (assume_tac o REWRITE_RULE [eq])) >>
     asm_rewrite_tac[]) >>
  `!m. m < LENGTH evs9 ==>
    case EL m (q90::qs9) of JointConfig fs pg gl tn f i u os om hs hist =>
      lowered_mem_ok eom (w2n u.vs_initial_fmp) (stage 9) f i u` by
    (mp_tac (Q.INST [`C` |-> `stage 9`, `q0` |-> `q90`, `evs` |-> `evs9`,
        `qs` |-> `qs9`, `n` |-> `LENGTH (evs9:origin_event option list)`,
        `q` |-> `JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9`]
       joint_trace_lowered_mem_ok_before) >>
     impl_tac >-
       (asm_simp_tac (srw_ss()) [] >> qx_gen_tac `m` >> strip_tac >>
        qpat_assum `!m. m < LENGTH evs9 ==> align m <= j /\ _`
          (qspec_then `m` (drule_then mp_tac)) >>
        Cases_on `EL (align m) (q80::qs8)` >>
        Cases_on `EL m (q90::qs9)` >>
        simp[] >> strip_tac >> asm_rewrite_tac[]) >>
     disch_then ACCEPT_TAC) >>
  qpat_assum
    `joint_trace vs0 (stage 9) q90 evs9 qs9
       (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9)`
    (assume_tac o MATCH_MP joint_trace_endpoint) >>
  qexists_tac `eom` >>
  conj_tac >-
    (qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq =>
       PURE_REWRITE_TAC [GSYM eq]) >> first_assum ACCEPT_TAC) >>
  qpat_assum `stage 9 = out.po_unit.cu_context` (fn eq =>
    PURE_REWRITE_TAC [GSYM eq]) >>
  conj_tac
  >- suspend "endpoint_trace_memory" >>
  suspend "endpoint_trace_code_end"
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_trace_memory]:
  endpoint_trace_visit >>
  Cases_on `ix < LENGTH evs9`
  >- (disj1_tac >>
      qpat_assum `!m. m < LENGTH evs9 ==>
           case EL m (q90::qs9) of JointConfig fs pg gl tn f i u os om hs hist =>
             lowered_mem_ok eom (w2n u.vs_initial_fmp) (stage 9) f i u`
        (qspec_then `ix` (fn guarded =>
          qpat_assum `ix < LENGTH evs9` (fn before_stop =>
            qpat_assum `EL ix (q90::qs9) = JointConfig mframes _ _ _ _ _ _ _ _ _ _`
              (fn at_visit => ACCEPT_TAC
                (SIMP_RULE (srw_ss()) [at_visit] (MP guarded before_stop))))))) >>
  endpoint_trace_at_stop >>
  qpat_assum `^endpoint_local_memory`
    (drule_then (DISJ_CASES_THEN2
      (fn ok => disj1_tac >> ACCEPT_TAC ok)
      (fn exc => disj2_tac >> qexists_tac `gas_pad orc p d bb8 s8` >>
         ACCEPT_TAC (CONJUNCT1 exc))))
QED

Resume focus_finalizer_selected_request_replay_own[endpoint_trace_code_end]:
  endpoint_trace_visit >>
  simp_tac (srw_ss()) [code_end_offset_ok_def] >>
  qx_genl_tac [`dstR`,`xR`,`szR`,`srcR`,`baseR`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `sR.vs_labels = vs0.vs_labels` by
    (mp_tac (Q.INST [`C` |-> `stage 9`, `q0` |-> `rq0`, `evs` |-> `revs`,
        `qs` |-> `rqs`, `qlast` |-> `rlast`, `j` |-> `ix`, `stk` |-> `framesR`,
        `PG` |-> `guardsR`, `G` |-> `globalR`, `tn` |-> `taintR`,
        `fn` |-> `fnR`, `inst` |-> `instR`, `s` |-> `sR`, `oms` |-> `originsR`,
        `om` |-> `originR`, `hs` |-> `shapesR`, `h` |-> `histR`]
       request_cut_trace_visit_raw) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (ACCEPT_TAC o MATCH_MP raw_reachable_labels)) >>
  Q.SUBGOAL_THEN
    `?offR. FLOOKUP (lo_reloc prog prog') "code_end" = SOME offR /\ baseR = n2w offR`
    (qx_choose_then `offR` strip_assume_tac)
  >- (map_every (fn pat => qpat_assum pat mp_tac)
       [`FLOOKUP sR.vs_labels "code_end" = SOME baseR`,`sR.vs_labels = vs0.vs_labels`] >>
     qpat_assum `!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l)`
       (qspec_then `"code_end"` mp_tac) >>
     POP_ASSUM_LIST (K all_tac) >>
     Cases_on `FLOOKUP (lo_reloc prog prog') "code_end"` >> simp[]) >>
  Cases_on `ix < LENGTH evs9`
  >- (qpat_assum `!m. m < LENGTH evs9 ==> align m <= j /\ _`
        (qspec_then `ix` (drule_then mp_tac)) >>
      Cases_on `EL (align ix) (q80::qs8)` >>
      simp[] >> strip_tac >>
      qpat_assum `!dst x sz src off. instR.inst_opcode = CODECOPY /\
           instR.inst_operands = [dst; Var x; sz] /\ code_end_var fnR x /\
           eval_operand (Var x) sR = SOME src /\
           FLOOKUP (lo_reloc prog prog') "code_end" = SOME off ==>
           w2n (src - n2w off) < dimword (:256) DIV 2`
        (qspecl_then [`dstR`,`xR`,`szR`,`srcR`,`offR`] mp_tac) >> simp[]) >>
  endpoint_trace_at_stop >>
  qpat_assum `!dst x sz src off. inst9.inst_opcode = CODECOPY /\
       inst9.inst_operands = [dst; Var x; sz] /\ code_end_var fn9 x /\
       eval_operand (Var x) s9 = SOME src /\
       FLOOKUP (lo_reloc prog prog') "code_end" = SOME off ==>
       in_static_abort_prefix fn9 s9 \/ w2n (src - n2w off) < dimword (:256) DIV 2`
    (qspecl_then [`dstR`,`xR`,`szR`,`srcR`,`offR`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2
    (fn static => qpat_assum `~in_static_abort_prefix fn9 s9`
      (fn outside => CONTR_TAC (MP (NOT_ELIM outside) static)))
    (fn bound => qpat_assum `baseR = n2w offR`
      (fn eq => PURE_REWRITE_TAC [eq] >> ACCEPT_TAC bound)))
QED

Finalise focus_finalizer_selected_request_replay_own
