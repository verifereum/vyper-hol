Theory createSelectedReplayTexts
Ancestors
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

(* h4, h5 of the second change set: focus_finalizer_selected_request_replay_own
   with the selected replay's third-case arm and its exit's off-static
   code-end fact without the finaliser switch, as at 9949f12382.  Old text:
   byte copy of 5b60fa8958; new text: the printed term of the derivation in
   focusCallerThirdCaseTextsScript.sml at 9949f12382.  The ancestors are
   those of the theory holding the theorem, so this file loads before and
   after the restatement; the aconv against the stored theorem runs where
   that theory is an ancestor. *)

fun changed c c' = if aconv c c' then raise Fail "substitution left the text unchanged" else c';

(* Rewrites each subterm satisfying p, also under binders. *)
fun map_matching p f t =
  if p t then f t
  else if is_comb t then mk_comb (map_matching p f (rator t), map_matching p f (rand t))
  else if is_abs t then
    let val (v, b) = dest_abs t in mk_abs (v, map_matching p f b) end
  else t;

fun the_one label p t =
  case find_terms p t of
      [u] => u
    | us => raise Fail (label ^ ": " ^ Int.toString (length us) ^ " matches");

fun var_named vs n =
  case List.find (fn v => fst (dest_var v) = n) vs of
      SOME v => v
    | NONE => raise Fail ("no variable " ^ n);

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else if not (null (free_vars t)) then raise Fail ("free variables in " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");

fun close_tm t = list_mk_forall (free_vars t, t);

fun body t = snd (strip_forall t);

fun which label stored old new =
  if aconv (body stored) (body old) then print ("STORED " ^ label ^ " IS THE OLD TEXT\n")
  else if aconv (body stored) (body new) then print ("STORED " ^ label ^ " IS THE NEW TEXT\n")
  else raise Fail ("stored " ^ label ^ " is neither text");

(* lowering/e2e/requestCutSelectedReplayScript.sml:1388-1568 at 5b60fa8958. *)
val selected_replay_old = ``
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
                      Abort ExHalt_abort u))) /\
        ((!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
           ~MEM (Label "runtime_begin") inst.inst_operands) ==>
        ctx_sim D unit.cu_context out.po_unit.cu_context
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
``;
val selected_replay_new = ``
∀stage t' t pre final result project lo markf fmp lbl entryfn nm es0 prog'
    fin prog cpl vs0 out unit rpolicy.
  o1_pipeline rpolicy unit = SOME out ∧ o1_source_unit_ok unit ∧
  unit_entry_no_params unit ∧ unit_defs_reach_uses unit ∧
  unit_fmp_unsealed unit ∧ o1_initial_state_ok vs0 ∧
  vs0.vs_fmp = vs0.vs_initial_fmp ∧ code_layout_valid vs0 ∧
  unit_shape_ok out.po_unit ∧
  generate_context_plan out.po_unit.cu_context = SOME cpl ∧
  codegen_assembly rpolicy out.po_unit = SOME prog ∧
  fin ∈ accepted_finalizers ∧ fin rpolicy prog = SOME prog' ∧
  (∀fn inst.
     MEM fn unit.cu_context.ctx_functions ∧ MEM inst (fn_insts fn) ⇒
     ¬MEM (Label "code_end") inst.inst_operands) ∧
  LENGTH vs0.vs_data_section < dimword (:256) DIV 2 ∧
  (label_flow_own_ok unit.cu_context ∧
   EVERY
     (λds.
        EVERY (λdi. case di of DataBytes v => T | DataLabel v1 => F)
          ds.ds_items) unit.cu_data_segment ∧
   ((∃fn inst.
       MEM fn unit.cu_context.ctx_functions ∧ MEM inst (fn_insts fn) ∧
       MEM (Label "runtime_begin") inst.inst_operands) ⇒
    EXISTS (λds. ds.ds_label = "runtime_begin") unit.cu_data_segment)) ∧
  (vs0.vs_call_ctx.cc_static ⇒
   ∀fn inst.
     MEM fn unit.cu_context.ctx_functions ∧ MEM inst (fn_insts fn) ⇒
     ¬MEM (Label "runtime_begin") inst.inst_operands) ∧
  vs0.vs_code = assemble prog' ⧺ vs0.vs_data_section ∧
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
    (entry_asm_state vs0 es0) ∧
  asm_frame_rel_tail [] prog' vs0.vs_data_section es0
    (entry_asm_state vs0 es0) es0 ∧ unit.cu_context.ctx_entry = SOME nm ∧
  lookup_function nm unit.cu_context.ctx_functions = SOME entryfn ∧
  fn_entry_label entryfn = SOME lbl ∧
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 ∧
  w2n fmp < 2 ** 254 ∧
  unit_alloca_budget unit.cu_context + 32 * ctx_dload_count unit.cu_context ≤
  w2n fmp ∧
  (∀gs. ∃D f extra.
     dead_wf D ∧
     (∀fn inst s.
        raw_reachable
          (vs0 with
           <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>)
          unit.cu_context fn inst s ∧
        gas_cut (MIN (LENGTH (markf gs)) (LENGTH gs))
          (vs0 with
           <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) s ⇒
        inst_dload_in_section inst s) ∧
     o1_safe_upto D lo (MIN (LENGTH (markf gs)) (LENGTH gs)) unit.cu_context
       (vs0 with
        <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) ∧
     MAP project
       (gas_events_blocks f unit.cu_context entryfn
          (vs0 with
           <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp;
             vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) =
     markf gs ⧺ extra) ∧ run_call es0 = SOME (result,final) ∧
  ¬frame_resource_starved es0 result final ∧
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,t) ∧
  pre.cu_context.ctx_entry = SOME nm ∧
  run_callee_first rpolicy o1_fn_passes
    (fcg_postorder (fcg_analyze pre.cu_context) nm)
    (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)) t =
  SOME (out.po_unit,t') ∧
  stage 0 =
  (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context ∧
  stage 9 = out.po_unit.cu_context ∧
  (∀k. k < 9 ⇒
       ctx_pass_stage rpolicy o1_fn_passes❲k❳ (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) ∧
  (∀k. k ≤ 9 ⇒
       o1_ctx_shape (stage k) ∧ EVERY (o1_fn_row k) (stage k).ctx_functions) ⇒
  ∃raw_slots sites unused.
    LENGTH raw_slots = LENGTH sites ∧
    PERM (MAP THE (FILTER IS_SOME raw_slots) ⧺ unused) (gas_readings es0) ∧
    ∀raw.
      LIST_REL (λslot w. slot = NONE ∨ slot = SOME w) raw_slots raw ⇒
      (∃rest. MAP project sites = markf (raw ⧺ [0w]) ⧺ rest) ∧
      (∀D. (∃fr.
              terminates
                (run_context fr unit.cu_context
                   (vs0 with
                    <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                      vs_initial_fmp := fmp|>))) ∧ dead_wf D ∧
           o1_pre_walk_inv D unit.cu_context
             (vs0 with
              <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                vs_initial_fmp := fmp|>) ∧
           mem_inv
             (λctx fn inst s.
                inst_dload_in_section inst s ∧ s.vs_code = vs0.vs_code ∧
                s.vs_data_section = vs0.vs_data_section) unit.cu_context
             (vs0 with
              <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                vs_initial_fmp := fmp|>) ⇒
           ((∃orc.
               (∀fuel.
                  gas_res_rel
                    (run_context fuel (stage 7)
                       (vs0 with vs_gas_readings := raw ⧺ [0w]))
                    (ev_context orc fuel (stage 7) vs0)) ∧
               (∀fuel.
                  gas_res_rel (run_context fuel (stage 8) vs0)
                    (ev_context orc fuel (stage 8) vs0)) ∧
               (∀p d fn inst s.
                  ev_reachable orc vs0 (stage 7) p d fn inst s ⇒
                  ∃ws.
                    raw_reachable (vs0 with vs_gas_readings := raw ⧺ [0w])
                      (stage 7) fn inst (s with vs_gas_readings := ws)) ∧
               ∀fn inst s.
                 raw_reachable vs0 (stage 8) fn inst s ⇒
                 ∃p d.
                   ev_reachable orc vs0 (stage 8) p d fn inst
                     (s with vs_gas_readings := vs0.vs_gas_readings)) ∨
            vs0.vs_call_ctx.cc_static ∧
            ctx_sim D unit.cu_context out.po_unit.cu_context
              (vs0 with
               <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                 vs_initial_fmp := fmp|>) vs0 ∧
            ctx_abort_rq D unit.cu_context out.po_unit.cu_context
              (vs0 with
               <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                 vs_initial_fmp := fmp|>) vs0 ∧
            (fin = asm_opt_finalizer ⇒
             code_end_offset_ok
               (λctx fn inst s.
                  raw_reachable vs0 ctx fn inst s ∧
                  ¬in_static_abort_prefix fn s) out.po_unit.cu_context) ∧
            (∃eom.
               max_live_eom out.po_unit.cu_context = SOME eom ∧
               mem_inv
                 (λctx fn inst s.
                    in_static_abort_prefix fn s ∨
                    lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
                 out.po_unit.cu_context vs0) ∧
            (∀fuel.
               terminates
                 (run_context fuel unit.cu_context
                    (vs0 with
                     <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                       vs_initial_fmp := fmp|>)) ⇒
               ∃u. run_context fuel unit.cu_context
                     (vs0 with
                      <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                        vs_initial_fmp := fmp|>) = Abort ExHalt_abort u) ∨
            ¬vs0.vs_call_ctx.cc_static ∧
            (fin = asm_opt_finalizer ⇒
             code_end_offset_ok
               (λctx fn inst s.
                  raw_reachable vs0 ctx fn inst s ∧
                  ¬in_static_abort_prefix fn s) out.po_unit.cu_context) ∧
            (∃eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0
                 hs0 h0.
               max_live_eom out.po_unit.cu_context = SOME eom ∧
               joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast ∧
               j0 ≤ LENGTH evs ∧
               (q0::qs)❲j0❳ =
               JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 ∧
               (∀i stk PG G tn fn inst s oms om hs h.
                  i < j0 ∧
                  (q0::qs)❲i❳ = JointConfig stk PG G tn fn inst s oms om hs h ⇒
                  lowered_mem_fact eom out.po_unit.cu_context fn inst s ∧
                  inst_create_size_ok inst s) ∧
               ¬lowered_mem_fact eom out.po_unit.cu_context fn0 inst0 s0 ∧
               create_halt_exempt
                 (λfn' i u.
                    lowered_mem_fact eom out.po_unit.cu_context fn' i u ∧
                    ((∃pre supply entry stage gs f j u.
                        run_pipeline_stages rpolicy
                          o1_pipeline_spec.ps_pre_walk_stages unit
                          (init_ir_supply unit) = SOME (pre,supply) ∧
                        pre.cu_context.ctx_entry = SOME entry ∧
                        stage 0 =
                        (prune_unit_fcg_unreachable pre
                           (fcg_analyze pre.cu_context)).cu_context ∧
                        (∀k. k < LENGTH o1_fn_passes ⇒
                             ctx_pass_stage rpolicy o1_fn_passes❲k❳
                               (o1_walk_view rpolicy k) (stage k)
                               (stage (SUC k))) ∧
                        (∀k. k ≤ LENGTH o1_fn_passes ⇒ o1_ctx_shape (stage k)) ∧
                        (∀k. k ≤ LENGTH o1_fn_passes ⇒
                             EVERY (o1_fn_row k) (stage k).ctx_functions) ∧
                        stage (LENGTH o1_fn_passes) = out.po_unit.cu_context ∧
                        raw_reachable (vs0 with vs_gas_readings := gs)
                          (stage 7) f j u ∧
                        MEM j.inst_opcode [CREATE; CREATE2] ∧
                        ¬inst_create_size_ok j u) ∨ inst_create_size_ok i u))
                 fn0 s0) ∧
            ∀fuel.
              terminates
                (run_context fuel unit.cu_context
                   (vs0 with
                    <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                      vs_initial_fmp := fmp|>)) ⇒
              ∃u. run_context fuel unit.cu_context
                    (vs0 with
                     <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                       vs_initial_fmp := fmp|>) = Abort ExHalt_abort u) ∧
           ((∀fn inst.
               MEM fn unit.cu_context.ctx_functions ∧ MEM inst (fn_insts fn) ⇒
               ¬MEM (Label "runtime_begin") inst.inst_operands) ⇒
            code_end_offset_ok
              (λctx fn inst s.
                 raw_reachable vs0 ctx fn inst s ∧
                 ¬in_static_abort_prefix fn s) out.po_unit.cu_context ∧
            (ctx_sim D unit.cu_context out.po_unit.cu_context
               (vs0 with
                <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                  vs_initial_fmp := fmp|>) vs0 ∧
             (∀fuel fuel' post tpost.
                run_context fuel unit.cu_context
                  (vs0 with
                   <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                     vs_initial_fmp := fmp|>) = Abort Revert_abort post ∧
                run_context fuel' out.po_unit.cu_context vs0 =
                Abort Revert_abort tpost ⇒
                tpost.vs_returndata = post.vs_returndata) ∧
             ctx_abort_rq D unit.cu_context out.po_unit.cu_context
               (vs0 with
                <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                  vs_initial_fmp := fmp|>) vs0 ∧
             (o1_lowered_inv out.po_unit.cu_context vs0 ∧
              (fin = asm_opt_finalizer ⇒
               code_end_offset_ok (raw_reachable vs0) out.po_unit.cu_context) ∨
              (∃eom.
                 max_live_eom out.po_unit.cu_context = SOME eom ∧
                 mem_inv
                   (λctx fn inst s.
                      in_static_abort_prefix fn s ∨
                      lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
                   out.po_unit.cu_context vs0) ∧
              ∀fuel.
                terminates
                  (run_context fuel unit.cu_context
                     (vs0 with
                      <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                        vs_initial_fmp := fmp|>)) ⇒
                ∃u. run_context fuel unit.cu_context
                      (vs0 with
                       <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                         vs_initial_fmp := fmp|>) = Abort ExHalt_abort u) ∨
             (∃eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0
                  hs0 h0.
                max_live_eom out.po_unit.cu_context = SOME eom ∧
                joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast ∧
                j0 ≤ LENGTH evs ∧
                (q0::qs)❲j0❳ =
                JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 ∧
                (∀i stk PG G tn fn inst s oms om hs h.
                   i < j0 ∧
                   (q0::qs)❲i❳ =
                   JointConfig stk PG G tn fn inst s oms om hs h ⇒
                   lowered_mem_fact eom out.po_unit.cu_context fn inst s ∧
                   inst_create_size_ok inst s) ∧
                ¬lowered_mem_fact eom out.po_unit.cu_context fn0 inst0 s0 ∧
                create_halt_exempt
                  (λfn' i u.
                     lowered_mem_fact eom out.po_unit.cu_context fn' i u ∧
                     ((∃pre supply entry stage gs f j u.
                         run_pipeline_stages rpolicy
                           o1_pipeline_spec.ps_pre_walk_stages unit
                           (init_ir_supply unit) = SOME (pre,supply) ∧
                         pre.cu_context.ctx_entry = SOME entry ∧
                         stage 0 =
                         (prune_unit_fcg_unreachable pre
                            (fcg_analyze pre.cu_context)).cu_context ∧
                         (∀k. k < LENGTH o1_fn_passes ⇒
                              ctx_pass_stage rpolicy o1_fn_passes❲k❳
                                (o1_walk_view rpolicy k) (stage k)
                                (stage (SUC k))) ∧
                         (∀k. k ≤ LENGTH o1_fn_passes ⇒
                              o1_ctx_shape (stage k)) ∧
                         (∀k. k ≤ LENGTH o1_fn_passes ⇒
                              EVERY (o1_fn_row k) (stage k).ctx_functions) ∧
                         stage (LENGTH o1_fn_passes) = out.po_unit.cu_context ∧
                         raw_reachable (vs0 with vs_gas_readings := gs)
                           (stage 7) f j u ∧
                         MEM j.inst_opcode [CREATE; CREATE2] ∧
                         ¬inst_create_size_ok j u) ∨ inst_create_size_ok i u))
                  fn0 s0) ∧
             (∀n. terminates
                    (run_context n unit.cu_context
                       (vs0 with
                        <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                          vs_initial_fmp := fmp|>)) ⇒
                  ∃u. run_context n unit.cu_context
                        (vs0 with
                         <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                           vs_initial_fmp := fmp|>) = Abort ExHalt_abort u) ∧
             ∀fuel.
               terminates
                 (run_context fuel unit.cu_context
                    (vs0 with
                     <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
                       vs_initial_fmp := fmp|>)) ⇒
               terminates
                 (run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
                    out.po_unit.cu_context vs0)))) ∧
      ∀D k vs fn inst s fuel s'.
        (∀fn inst.
           MEM fn unit.cu_context.ctx_functions ∧ MEM inst (fn_insts fn) ⇒
           ¬MEM (Label "runtime_begin") inst.inst_operands) ∧
        vs =
        vs0 with
        <|vs_gas_readings := raw ⧺ [0w]; vs_fmp := fmp;
          vs_initial_fmp := fmp|> ∧ dead_wf D ∧
        raw_safe_rq_upto D 0 k unit.cu_context vs ∧
        raw_reachable vs unit.cu_context fn inst s ∧
        inst.inst_opcode ≠ INVOKE ∧ LENGTH s.vs_requests = k ∧
        step_inst fuel unit.cu_context inst s = OK s' ∧
        k < LENGTH s'.vs_requests ⇒
        ((∃fn' inst' t fuel' t'.
            raw_reachable vs0 out.po_unit.cu_context fn' inst' t ∧
            inst'.inst_opcode ≠ INVOKE ∧ LENGTH t.vs_requests = k ∧
            step_inst fuel' out.po_unit.cu_context inst' t = OK t' ∧
            k < LENGTH t'.vs_requests ∧
            request_agree_except D s'.vs_requests❲k❳ t'.vs_requests❲k❳ ∧
            t.vs_outcomes = s.vs_outcomes) ∨
         k < LENGTH (call_requests es0) ∧
         request_agree_except D s'.vs_requests❲k❳ (call_requests es0)❲k❳ ∧
         s.vs_outcomes ≠ [] ∧
         MEM ((call_requests es0)❲k❳,HD s.vs_outcomes) (call_trace es0)) ∧
        ∃eom.
          max_live_eom out.po_unit.cu_context = SOME eom ∧
          (∀q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
             joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast ∧
             j ≤ LENGTH evs ∧
             (q0::qs)❲j❳ = JointConfig stk PG G tn fn inst s oms om hs h ∧
             request_cut k s ∧ ¬in_static_abort_prefix fn s ∧
             (∀i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
                i < j ∧
                (q0::qs)❲i❳ =
                JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ⇒
                lowered_mem_ok eom (w2n s1.vs_initial_fmp)
                  out.po_unit.cu_context fn1 inst1 s1) ⇒
             lowered_mem_ok eom (w2n s.vs_initial_fmp) out.po_unit.cu_context
               fn inst s ∨
             ∃pad.
               create_halt_exempt
                 (lowered_mem_fact eom out.po_unit.cu_context) fn
                 (s with
                  <|vs_gas_readings := s.vs_gas_readings ⧺ pad;
                    vs_outcomes :=
                      TAKE (k − LENGTH s.vs_requests) s.vs_outcomes|>)) ∧
          ∀q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
            joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast ∧
            j ≤ LENGTH evs ∧
            (q0::qs)❲j❳ = JointConfig stk PG G tn fn inst s oms om hs h ∧
            request_cut k s ∧ ¬in_static_abort_prefix fn s ∧
            (∀i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
               i < j ∧
               (q0::qs)❲i❳ =
               JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ⇒
               lowered_mem_ok eom (w2n s1.vs_initial_fmp)
                 out.po_unit.cu_context fn1 inst1 s1) ⇒
            code_end_offset_ok
              (λc fn' inst' u. fn' = fn ∧ inst' = inst ∧ u = s)
              out.po_unit.cu_context
``;
val () = print_text "h4, h5: focus_finalizer_selected_request_replay_own, OLD" (close_tm selected_replay_old);
val () = print_text "h4, h5: focus_finalizer_selected_request_replay_own, NEW" selected_replay_new;

fun tyvars_line label t =
  print (label ^ ": " ^ (case type_vars_in_term t of
      [] => "NO TYPE VARIABLES"
    | tvs => "TYPE VARIABLES " ^ String.concatWith " " (map type_to_string tvs) ^ " AT " ^
             String.concatWith ", " (map (fn v => fst (dest_var v) ^ " : " ^ type_to_string (type_of v))
               (filter (fn v => not (null (type_vars (type_of v))))
                 (op_mk_set aconv (find_terms is_var t))))) ^ "\n");
val () = List.app (uncurry tyvars_line)
  [("selected_replay_old", selected_replay_old), ("selected_replay_new", selected_replay_new)];
