Theory createMergedFocusTexts
Ancestors
  requestCutAbortObservation[qualified] requestCutRetainedCodeEnd[qualified]
  gasFocusWalkInventoryReplay gasFocusJointProgress gasFocusOptLabelFlow
  gasFocusStaticReplay requestCutStoppedAssert requestCutHistoricalRecording
  requestCutFrontierCases requestCutFrontierGuards
  requestCutFrontierObservation frameRawProjection stepWriteFootprintBase
  jointRequestCut stateFrame jointTraceMemory requestCutEntryFacts
  requestCutReplayJoin requestCutClippedPipeline requestCutStageFacts
  requestCutPacketOracle requestCutPacketFrontierKeys requestCutRootOracle
  requestCutPacketNativeVisit requestCutRecordingFrontier
  requestCutRetainedRow requestCutPacketVisitGeometry
  requestCutDftPacketVisit requestCutReplaySuffix requestCutStaticFrontier
  contextPlanLayoutProps stackPlanTypes lowerDloadOracleCallAssembly
  dretDesugarDefs dftGasInvForwardActive dftGasInvMemoryObservation dftWf
  dftDefs dftRunRel requestCutStaticCrossing requestCutStoppedTerminal
  requestCutTerminalPrefix e2eRequestCutDefs o1PipelineCorrect o1SafeUpto
  o1PassContract o1PassLift o1RequestContract unitTransformDefs
  o1ComposeSupport o1PipelineCompose dftFinitePacket dftGasFromListTraceDefs
  dftGasOracleDefs contextCodegenRel fnFramePrefixDriver
  fnFrameSymbolicPrefix frameJointTrace frameJointTransition
  o1ContractCfgNormJointCursors codegenEntryRel codegenEntrySim unitMemInv
  venomPipelineRunner venomPassSchedule venomState venomInst venomWf
  unitShapeDefs venomExecSemantics venomCompilerWf asmSem asmSymSem
  asmFrameRel asmOptimizer codegenSymRel asmIR extCallOracle vfmExecution
  finite_map words list alist gasFocusOwnSetup gasFocusPrefixDriver
  gasFocusUniformStop gasFocusOptStaticAssembly cfgNormCursorDecodeRead
  decodeReadProtected decodeAbortReplay decodeAbortBlock asmOptProtectedAbort
  asmOwnProtectedTrace fnFrameSymbolicReady codegenRequestPrefix
  dftDecodePairedRead dftGasInvPairedHistory dftGasInvPairedPrefix
  dftGasInvReachSlice dftGasInvPrefixRun dftGasInvFlexibleTrace
  dftGasInvReachAvailability dftContractGas requestCutNativeEventCover
  requestCutCfgFrontierGuard decodeAbortProps decodeAbortDefs
  dftGasToListReachBoundary dftGasInvCrossingProbe fnFramePrefix
  fnBlockBodySteps blockSimHelpers codegenRel dftGasInvTerminalReach
  venomExecProps rich_list fnPlanPlaceRevertPostamble asmRelocDataEnv
  asmSpliceOwn asmSymBridge codegenLabelDisciplined symbolResolve
  createHaltDefs callTrace dftGasAheadDefs requestCutStoppedObservation
  requestCutCfgWindowEvidence dftWaveStaticMemoryInv
  createHaltRunPin[qualified] dftGasFromListLookup o1DftStageSsa
  dftGasInvMemoryRanges requestCutFrontierCover requestCutEventCoverUpto
  requestCutEventAbort requestCutCfgStatic o1CreateSizeTransport
  requestCutAbortBound dftCreateHaltGasPredicates dftGasInvOracleFrame
  dftGasSimLocalBoundary genBlockSim simplifyCfgAvailability
  contextRawReachable[qualified] venomRunBounded[qualified]
  o1ContractSimplifyCfgSrcFrame concretizePtrCoverageStaticMemReachability
  frameReadFreeReplay requestCutPreDftReplay gasCount createWindowExitRequest
  createHaltRun[qualified] createHaltWindowInduction asmOwnReadTrace
  asmOptOwnReadTraceRecordingExit asmWf asmDataEnv asmSymOwnStep
  asmFinalizerPrefixStatic e2eProducers gasFocusStaticPrefixDriver
  createExcuseWindowTrace createExitCorrectness requestCutGasCount
  gasFocusCutGuards gasFocusSourceProvider gasFocusPacketCoverage

(* On the merged head bf1a09d9a9: the selected replay's text with the focus
   third case, built from its stored statement there, and the proved T4 and
   T5 checked against the texts released at e4832f3ed1.  The focus callers'
   create case carries no compiled run's termination at the mapped fuel.  T4, T5 and T6 take their third case from one term,
   focus_third_case: the padded excuse trace and the source halting line.
   shared_third_case stays as it was, for the pipeline roots.  Statements
   read at f298c8acb9. *)

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else if not (null (free_vars t)) then raise Fail ("free variables in " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");

fun close_tm t = list_mk_forall (free_vars t, t);
fun body t = snd (strip_forall t);

(* Byte copies from createCodeEndInsideTextsScript.sml at 8c5ccf61ff:
   oversize_cause, excuse_trace, shared_third_case, third_case, focus_vs_in,
   the arm and exit rewrites and the padding of the exemption. *)
fun oversize_cause C vs = ``
  ?pre supply entry stage gs f j u.
    run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
    stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
    (!k. k < LENGTH o1_fn_passes ==>
      ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
    (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
    (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
    stage (LENGTH o1_fn_passes) = ^C /\
    raw_reachable (^vs with vs_gas_readings := gs) (stage 7) f j u /\
    MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u``;

fun excuse_trace C vs = ``
  ?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
    max_live_eom ^C = SOME eom /\
    joint_trace ^vs ^C q0 evs qs qlast /\ j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
    (!i stk PG G tn fn inst s oms om hs h.
       i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
       lowered_mem_fact eom ^C fn inst s /\ inst_create_size_ok inst s) /\
    ~lowered_mem_fact eom ^C fn0 inst0 s0 /\
    create_halt_exempt (\fn' i u. lowered_mem_fact eom ^C fn' i u /\
                                   (^(oversize_cause C vs) \/ inst_create_size_ok i u))
      fn0 s0``;

val shared_third_case = list_mk_conj [
  excuse_trace ``out.po_unit.cu_context`` ``vs_out:venom_state``,
  ``!n. terminates (run_context n unit.cu_context vs_in) ==>
        ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u``,
  ``!fuel. terminates (run_context fuel unit.cu_context vs_in) ==>
      terminates (run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
                    out.po_unit.cu_context vs_out)``];

fun third_case vs_in vs_out =
  subst [``vs_in:venom_state`` |-> vs_in, ``vs_out:venom_state`` |-> vs_out]
    shared_third_case;

val focus_vs_in =
  ``vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>``;

val static_v = ``vs0.vs_call_ctx.cc_static``;
fun is_static_branch t =
  let val parts = strip_conj t
  in length parts = 6 andalso aconv (hd parts) static_v end;
fun create_with_ce excuse S =
  let val parts = strip_conj S
  in list_mk_conj [mk_neg static_v, List.nth (parts, 3), excuse, List.nth (parts, 5)] end;
fun create_without_ce excuse S =
  let val parts = strip_conj S
  in list_mk_conj [mk_neg static_v, excuse, List.nth (parts, 5)] end;
fun is_code_end t =
  let val c = if is_imp t then snd (dest_imp t) else t
  in (fst (dest_const (fst (strip_comb c))) = "code_end_offset_ok") handle HOL_ERR _ => false end;
val arms = ref 0;
fun arm_rw create t =
  if is_disj t andalso is_static_branch (snd (dest_disj t)) then
    (arms := !arms + 1;
     mk_disj (fst (dest_disj t), mk_disj (snd (dest_disj t), create (snd (dest_disj t)))))
  else if is_comb t then mk_comb (arm_rw create (rator t), arm_rw create (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, arm_rw create b) end
  else t;
fun arm_count label create t n =
  let val () = arms := 0
      val r = arm_rw create t
  in if !arms = n then r else raise Fail (label ^ ": " ^ Int.toString (!arms) ^ " arms") end;
fun dropped label with_ce without =
  if not (aconv with_ce without) andalso
     length (strip_conj with_ce) = length (strip_conj without) + 1 andalso
     is_code_end (List.nth (strip_conj with_ce, 1))
  then print (label ^ ": THE ONLY CHANGE IS THE CODE-END CONJUNCT DROPPED\n")
  else raise Fail (label ^ ": change not as read");

fun is_ctx_sim t = (fst (dest_const (fst (strip_comb t))) = "ctx_sim") handle HOL_ERR _ => false;
val exits = ref 0;
fun exit_rw third t =
  if is_conj t andalso is_ctx_sim (fst (dest_conj t)) then
    (exits := !exits + 1; mk_disj (t, third))
  else if is_comb t then mk_comb (exit_rw third (rator t), exit_rw third (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, exit_rw third b) end
  else t;
fun selected_rw third create t =
  if is_disj t andalso is_static_branch (snd (dest_disj t)) then arm_rw create t
  else if is_conj t andalso is_ctx_sim (fst (dest_conj t)) then exit_rw third t
  else if is_comb t then mk_comb (selected_rw third create (rator t), selected_rw third create (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, selected_rw third create b) end
  else t;

fun pad_exemption t =
  let val (M, args) = strip_comb t
      val st = List.nth (args, 2)
      val pad = mk_var ("pad", ``:bytes32 list``)
      val padded = ``^st with vs_gas_readings := ^st.vs_gas_readings ++ ^pad``
  in mk_exists (pad, list_mk_comb (M, [hd args, hd (tl args), padded])) end;
fun is_exemption x = length (snd (strip_comb x)) = 3 andalso
  (fst (dest_const (fst (strip_comb x))) = "create_halt_exempt" handle HOL_ERR _ => false);
val pads = ref 0;
fun pad_map t =
  if is_exemption t then (pads := !pads + 1; pad_exemption t)
  else if is_comb t then mk_comb (pad_map (rator t), pad_map (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, pad_map b) end
  else t;
fun is_excuse_trace t =
  is_exists t andalso
  (case map (fst o dest_var) (fst (strip_exists t)) of
       "eom" :: "q0" :: _ => true
     | _ => false);
fun pad_excuses t =
  if is_excuse_trace t then pad_map t
  else if is_comb t then mk_comb (pad_excuses (rator t), pad_excuses (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, pad_excuses b) end
  else t;
fun pad_n label n t =
  let val () = pads := 0
      val r = pad_excuses t
  in if !pads = n then r
     else raise Fail (label ^ ": " ^ Int.toString (!pads) ^ " exemptions padded") end;

(* The focus third case: the padded excuse trace and the source halting
   line, nothing else.  shared_third_case above is unchanged and stays the
   pipeline roots' third case; the focus texts below all use this one term. *)
val focus_third_case = pad_n "focus third case" 1
  (list_mk_conj [excuse_trace ``out.po_unit.cu_context`` ``vs0:venom_state``,
                 List.nth (strip_conj (third_case focus_vs_in ``vs0:venom_state``), 1)]);
val released_third_case = pad_n "released third case" 1 (third_case focus_vs_in ``vs0:venom_state``);
val termination_line = List.nth (strip_conj released_third_case, 2);
val () =
  if length (strip_conj shared_third_case) = 3 andalso
     aconv released_third_case (list_mk_conj (strip_conj focus_third_case @ [termination_line])) andalso
     can (find_term (fn x => is_const x andalso fst (dest_const x) = "cfg_norm_fuel")) termination_line andalso
     not (can (find_term (fn x => is_const x andalso fst (dest_const x) = "cfg_norm_fuel")) focus_third_case)
  then print "focus_third_case IS THE RELEASED (PADDED) THIRD CASE WITH ITS LAST CONJUNCT, THE MAPPED-FUEL TERMINATION LINE, REMOVED; NOTHING ELSE\n"
  else raise Fail "focus third case not as derived";
val () = print_text "focus_third_case" (close_tm focus_third_case);
val () = print_text "the removed conjunct" (close_tm termination_line);

(* T4 and T5: byte copies of their stored statements at f298c8acb9, before the
   proofs, from which e4832f3ed1 derived t4_focus_new and t5_focus_new.  T6:
   byte copy of its stored statement at bf1a09d9a9, where its theory does not
   build. *)

(* venom/codegen/proofs/gasFocusPrefixDriverScript.sml:802-883, focus_producer_finalizer_own_exit *)
val t4_stored = ``
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  o1_run_state_ok vs0 /\ unit_shape_ok out.po_unit /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  (label_flow_own_ok unit.cu_context /\
     (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
                ~MEM (Label "code_end") inst.inst_operands) /\
     EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                       ds.ds_items) unit.cu_data_segment /\
     ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                 MEM inst (fn_insts fn) /\
                 MEM (Label "runtime_begin") inst.inst_operands) ==>
      EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment) /\
     LENGTH vs0.vs_data_section < dimword (:256) DIV 2) /\
  vs0.vs_code = assemble prog' ++ vs0.vs_data_section /\
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
    (entry_asm_state vs0 es0) /\
  asm_frame_rel_tail [] prog' vs0.vs_data_section es0
    (entry_asm_state vs0 es0) es0 /\
  unit.cu_context.ctx_entry = SOME nm /\
  lookup_function nm unit.cu_context.ctx_functions = SOME entryfn /\
  fn_entry_label entryfn = SOME lbl /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\ w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  (!gs. ?D f extra.
    dead_wf D /\
    (fin = asm_opt_finalizer ==>
       !fn inst s.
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
  ~frame_resource_starved es0 result final ==>
  ?raw_slots sites unused.
    LENGTH raw_slots = LENGTH sites /\
    PERM (MAP THE (FILTER IS_SOME raw_slots) ++ unused) (gas_readings es0) /\
    !raw.
      LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw ==>
      (?rest. MAP project sites = markf (raw ++ [0w]) ++ rest) /\
      !D.
        (?fr. terminates (run_context fr unit.cu_context
           (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>))) /\
        dead_wf D /\
        o1_pre_walk_inv D unit.cu_context
          (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
        (fin = asm_opt_finalizer ==>
           mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                     s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
             unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
        !exit_fin.
          (exit_fin = asm_opt_finalizer ==>
             (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
                ~MEM (Label "code_end") inst.inst_operands) /\
             LENGTH vs0.vs_data_section < dimword (:256) DIV 2 /\
             mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                       s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
               unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
          ctx_sim D unit.cu_context out.po_unit.cu_context
            (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
          (!fuel fuel' post tpost.
             run_context fuel unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) = Abort Revert_abort post /\
             run_context fuel' out.po_unit.cu_context vs0 = Abort Revert_abort tpost ==>
             tpost.vs_returndata = post.vs_returndata) /\
          ctx_abort_rq D unit.cu_context out.po_unit.cu_context
            (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
          (exit_fin = asm_opt_finalizer ==>
             code_end_offset_ok (raw_reachable vs0) out.po_unit.cu_context) /\
          o1_lowered_inv out.po_unit.cu_context vs0
``;

(* venom/codegen/proofs/gasFocusStaticPrefixDriverScript.sml:12-102, focus_producer_finalizer_static_own *)
val t5_stored = ``
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
  code_layout_valid vs0 /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
     ~MEM (Label "runtime_begin") inst.inst_operands) /\
  unit_shape_ok out.po_unit /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  (label_flow_own_ok unit.cu_context /\
     (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
                ~MEM (Label "code_end") inst.inst_operands) /\
     EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                       ds.ds_items) unit.cu_data_segment /\
     ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                 MEM inst (fn_insts fn) /\
                 MEM (Label "runtime_begin") inst.inst_operands) ==>
      EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment) /\
     LENGTH vs0.vs_data_section < dimword (:256) DIV 2) /\
  vs0.vs_code = assemble prog' ++ vs0.vs_data_section /\
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
    (entry_asm_state vs0 es0) /\
  asm_frame_rel_tail [] prog' vs0.vs_data_section es0
    (entry_asm_state vs0 es0) es0 /\
  unit.cu_context.ctx_entry = SOME nm /\
  lookup_function nm unit.cu_context.ctx_functions = SOME entryfn /\
  fn_entry_label entryfn = SOME lbl /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\ w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  (!gs. ?D f extra.
    dead_wf D /\
    (fin = asm_opt_finalizer ==>
       !fn inst s.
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
  ~frame_resource_starved es0 result final ==>
  ?raw_slots sites unused.
    LENGTH raw_slots = LENGTH sites /\
    PERM (MAP THE (FILTER IS_SOME raw_slots) ++ unused) (gas_readings es0) /\
    !raw.
      LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw ==>
      (?rest. MAP project sites = markf (raw ++ [0w]) ++ rest) /\
      !D.
        (?fr. terminates (run_context fr unit.cu_context
           (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>))) /\
        dead_wf D /\
        o1_pre_walk_inv D unit.cu_context
          (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
        (fin = asm_opt_finalizer ==>
           mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                     s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
             unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
        ctx_sim D unit.cu_context out.po_unit.cu_context
          (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
        (!fuel fuel' post tpost.
           run_context fuel unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) = Abort Revert_abort post /\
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
                     Abort ExHalt_abort u))
``;

(* lowering/e2e/requestCutSelectedReplayScript.sml:1389-1568 at bf1a09d9a9, focus_finalizer_selected_request_replay_own *)
val t6_stored_lit = ``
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

(* T1 at bf1a09d9a9: its third disjunct against the focus third case. *)
val t1_body = body (concl gasFocusWalkInventoryReplayTheory.focus_stopped_filling_replay_for);
val (t1_hyps, t1_concl) = dest_imp t1_body;
val (_, t1_rest) = dest_disj t1_concl;
val (t1_static, t1_create) = dest_disj t1_rest;
val () = if is_static_branch t1_static then () else raise Fail "T1 static branch shape";
val () =
  case strip_conj t1_create of
      [ns, ex, halt] =>
        if aconv ns (mk_neg static_v) andalso aconv (mk_conj (ex, halt)) focus_third_case
        then print "T1'S THIRD DISJUNCT IS ~vs0.vs_call_ctx.cc_static /\\ focus_third_case, aconv: THE FOCUS THIRD CASE IS IT WITHOUT THE ~cc_static CONJUNCT\n"
        else raise Fail "T1 third disjunct differs"
    | _ => raise Fail "T1 third disjunct shape";
val t1_excuse = excuse_trace ``out.po_unit.cu_context`` ``vs0:venom_state``;

(* One focus text against its released one.  prev: the released derivation
   (stored \/ third_case, then the excuse traces padded) on the stored
   statement at the route head; new: the same with focus_third_case. *)
fun names_check label stored_body new_open =
  if all (fn v => tmem v (free_vars stored_body)) (free_vars new_open)
  then print (label ^ ": NO VARIABLE FREE IN THE NEW TEXT THAT THE STORED ONE DOES NOT HAVE (THE THIRD CASE'S raw IS THE STATEMENT'S OWN BOUND raw WHERE IT HAS ONE)\n")
  else raise Fail (label ^ ": new free variable");
fun compare label n_focus stored third_rw prev_open new_open =
  let val (sh, _) = dest_imp stored
      val (ph, _) = dest_imp prev_open
      val (nh, _) = dest_imp new_open
      val () = if aconv sh ph andalso aconv sh nh then () else raise Fail (label ^ ": hypotheses moved")
      val () = if aconv prev_open new_open then raise Fail (label ^ ": no change") else ()
      val () = if aconv (third_rw released_third_case) prev_open then ()
               else raise Fail (label ^ ": more than the third case moved")
      val () = names_check label stored new_open
      val () = if length (find_terms (aconv focus_third_case) new_open) = n_focus andalso
                  null (find_terms (aconv termination_line) new_open) andalso
                  length (find_terms (aconv termination_line) prev_open) = 1
               then () else raise Fail (label ^ ": counts")
  in print (label ^ ": NEW IS THE RELEASED TEXT WITH ONE CONJUNCT REMOVED, THE MAPPED-FUEL TERMINATION LINE OF ITS THIRD CASE; HYPOTHESES aconv THE STORED ONES\n");
     print_text (label ^ ", NEW") (close_tm new_open) end;
fun exit_text label th =
  let val stored = th
      val () = exits := 0
      val prev = pad_n (label ^ " prev") 1 (exit_rw (third_case focus_vs_in ``vs0:venom_state``) stored)
      val () = if !exits = 1 then () else raise Fail (label ^ ": exits")
      val () = exits := 0
      val new = exit_rw focus_third_case stored
      val () = if !exits = 1 then () else raise Fail (label ^ ": exits")
      fun rw third = (exits := 0; exit_rw third stored)
  in compare label 1 stored rw prev new; close_tm new end;
val t4_focus_new = exit_text "focus_producer_finalizer_own_exit (T4)"
  t4_stored;
val t5_focus_new = exit_text "focus_producer_finalizer_static_own (T5)"
  t5_stored;

(* T6: its arm gets T1's create branch (as released, no termination line
   there) and its exit the third case. *)
val t6_stored = t6_stored_lit;
val t1_excuse_pad =
  let val () = pads := 0
      val r = pad_map t1_excuse
  in if !pads = 1 then r else raise Fail "T1 excuse pads" end;
fun t6_count t =
  if !arms = 1 andalso !exits = 1 then t
  else raise Fail ("T6: " ^ Int.toString (!arms) ^ " arms, " ^ Int.toString (!exits) ^ " exits");
val t6_prev =
  let val () = (arms := 0; exits := 0)
      val t = selected_rw (third_case focus_vs_in ``vs0:venom_state``) (create_without_ce t1_excuse) t6_stored
  in pad_n "T6 prev" 2 (t6_count t) end;
val t6_new =
  let val () = (arms := 0; exits := 0)
  in t6_count (selected_rw focus_third_case (create_without_ce t1_excuse_pad) t6_stored) end;
(* In T6 focus_third_case occurs twice: as the exit's third case and as the
   arm's create branch without its ~cc_static conjunct. *)
val () = compare "focus_finalizer_selected_request_replay_own (T6)" 2 t6_stored
  (fn third => (arms := 0; exits := 0;
                selected_rw third (create_without_ce t1_excuse_pad) t6_stored)) t6_prev t6_new;
val () =
  case find_terms (fn x => is_disj x andalso is_static_branch (fst (dest_disj x))) t6_new of
      [d] => (case strip_disj d of
                  [_, c] => if aconv c t1_create
                               then print "T6'S CREATE ARM aconv T1'S THIRD DISJUNCT\n"
                               else raise Fail "T6 arm"
                | _ => raise Fail "T6 arm shape")
    | _ => raise Fail "T6 arms";
val t6_focus_new = close_tm t6_new;

(* T4 and T5 as proved at bf1a09d9a9 against the texts. *)
fun proved label th t =
  if aconv (body (concl th)) (body t)
  then print (label ^ ": THE PROVED STATEMENT AT bf1a09d9a9 IS aconv THE TEXT\n")
  else raise Fail (label ^ ": proved statement differs from the text");
val () = proved "focus_producer_finalizer_own_exit (T4)"
  gasFocusPrefixDriverTheory.focus_producer_finalizer_own_exit t4_focus_new;
val () = proved "focus_producer_finalizer_static_own (T5)"
  gasFocusStaticPrefixDriverTheory.focus_producer_finalizer_static_own t5_focus_new;

(* T6: every way the new text differs from the stored one.  Undoing the two
   insertions (the arm's create disjunct, the exit's third case) gives the
   stored statement back. *)
val undone = ref 0;
fun undo t =
  if is_disj t andalso is_static_branch (fst (dest_disj t)) andalso
     aconv (snd (dest_disj t)) t1_create
  then (undone := !undone + 1; fst (dest_disj t))
  else if is_disj t andalso aconv (snd (dest_disj t)) focus_third_case andalso
          is_conj (fst (dest_disj t)) andalso is_ctx_sim (fst (dest_conj (fst (dest_disj t))))
  then (undone := !undone + 1; fst (dest_disj t))
  else if is_comb t then mk_comb (undo (rator t), undo (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, undo b) end
  else t;
val () =
  if aconv (undo t6_new) t6_stored andalso !undone = 2
  then print "T6: THE NEW TEXT DIFFERS FROM THE STORED ONE BY EXACTLY TWO INSERTIONS: (1) IN THE ARM, `static branch` BECOMES `static branch \\/ T1's third disjunct`; (2) IN THE EXIT, `stored exit conjunction` BECOMES `stored exit conjunction \\/ focus_third_case`; NOTHING ELSE\n"
  else raise Fail ("T6: undo " ^ Int.toString (!undone));
val () = print_text "T6 insertion (1), the arm's new disjunct (T1's third disjunct)" (close_tm t1_create);

(* The create case's close, call side and deploy side: one text each, from
   the proved statements of excuse_window_read_trace (createExcuseWindowTrace),
   accepted_finalizer_read_trace_general_exit (asmOptOwnReadTraceRecordingExit),
   create_halt_request_count (requestCutGasCount), the call closes and the
   deploy closes (createExitCorrectness).  Every hypothesis of a text is a
   hypothesis of one of those statements; what a statement needs and the
   text does not take is printed as derived inside. *)

fun hyps th = strip_conj (fst (dest_imp (concl th)));
fun cncl th = snd (dest_imp (concl th));
fun mem_tm t ts = List.exists (aconv t) ts;
fun residual label th text_hyps =
  let val r = List.filter (fn h => not (mem_tm h text_hyps)) (hyps th) in
    print ("DERIVED INSIDE, NOT TAKEN, FOR " ^ label ^ ": " ^ Int.toString (length r) ^ "\n");
    app (fn h => print ("  " ^ term_to_string h ^ "\n")) r
  end;
fun mentions name t = can (find_term (fn x => is_const x andalso
  (fst (dest_const x) = name orelse String.isSuffix ("_" ^ name) (fst (dest_const x))))) t;

val window = Q.INST [`env` |-> `asm_data_env prog' vs0.vs_code`]
  (SPEC_ALL createExcuseWindowTraceTheory.excuse_window_read_trace);
fun exit_inst es = Q.INST [`E` |-> `entry_asm_state vs0 ^es`,
  `env` |-> `asm_data_env prog' vs0.vs_code`, `data` |-> `vs0.vs_data_section`,
  `rp` |-> `rpolicy`, `h` |-> `ht`, `es0` |-> `^es`];
val general_exit = exit_inst ``es0:execution_state``
  (SPEC_ALL asmOptOwnReadTraceRecordingExitTheory.accepted_finalizer_read_trace_general_exit);
val unmet_close = exit_inst ``es0:execution_state``
  (SPEC_ALL createExitCorrectnessTheory.call_excuse_close_unmet_count);
val count = Q.INST [`C` |-> `unit.cu_context`,
  `M` |-> `\fn i v. decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v`]
  (SPEC_ALL requestCutGasCountTheory.create_halt_request_count);
val call_close = Q.INST [`q` |-> `prog'`, `b` |-> `entry_asm_state vs0 es0`]
  (SPEC_ALL createExitCorrectnessTheory.call_correct_excuse_close);

val exit_extra = List.filter (fn h =>
  not (mentions "asm_own_read_trace" h) andalso
  (mentions "accepted_finalizers" h orelse mentions "asm_static_wf" h orelse
   mentions "asm_frame_prog_ok" h orelse mentions "asm_frame_rel" h orelse
   mentions "run_call" h orelse
   (is_eq h andalso is_comb (lhs h) andalso is_comb (rator (lhs h)) andalso
    aconv (rator (rator (lhs h))) ``fin:resolved_compiler_policy -> asm_inst list -> asm_inst list option``)))
  (hyps general_exit);
val count_extra = List.filter (fn h =>
  aconv h ``(vs0:venom_state).vs_requests = []`` orelse
  aconv h ``LENGTH (vs0:venom_state).vs_outcomes = LENGTH (call_requests (es0:execution_state))``)
  (hyps count);
val call_hyps = hyps window @ exit_extra @ count_extra;
val call_create_excuse_frame_outcome =
  close_tm (mk_imp (list_mk_conj call_hyps, cncl call_close));
val () = print_text "call_create_excuse_frame_outcome" call_create_excuse_frame_outcome;
val () = residual "accepted_finalizer_read_trace_general_exit" general_exit call_hyps;
val () = residual "call_excuse_close_unmet_count" unmet_close call_hyps;
val () = residual "create_halt_request_count" count call_hyps;
val () = residual "call_correct_excuse_close" call_close call_hyps;
val () =
  if aconv (cncl call_close) (cncl unmet_close) andalso
     not (List.exists (mentions "max_code_size") call_hyps) andalso
     length exit_extra = 6 andalso length count_extra = 2
  then print "CALL TEXT: THE TWO CLOSES CONCLUDE IT; NO HYPOTHESIS MENTIONS max_code_size; SIX HYPOTHESES FROM THE GENERAL EXIT, TWO FROM THE COUNT, THE REST FROM THE WINDOW\n"
  else raise Fail "call text not as built";

val es_head = ``shadow_head es``;
val deploy_window = Q.INST [`es0` |-> `^es_head`] window;
val deploy_close = Q.INST [`q` |-> `prog'`, `b` |-> `entry_asm_state vs0 (shadow_head es)`]
  (SPEC_ALL createExitCorrectnessTheory.deploy_correct_excuse_close);
val deploy_unmet = exit_inst es_head
  (SPEC_ALL createExitCorrectnessTheory.deploy_excuse_close_unmet_count);
val deploy_base = hyps deploy_window @
  List.map (Term.subst [``es0:execution_state`` |-> es_head]) (exit_extra @ count_extra);
val deploy_close_extra = List.filter (fn h => not (mem_tm h deploy_base))
  (List.drop (hyps deploy_close, 2));
val deploy_hyps = deploy_base @ deploy_close_extra;
val deploy_create_excuse_outcome =
  close_tm (mk_imp (list_mk_conj deploy_hyps, cncl deploy_close));
val () = print_text "deploy_create_excuse_outcome" deploy_create_excuse_outcome;
val () = residual "deploy_excuse_close_unmet_count" deploy_unmet deploy_hyps;
val () = residual "deploy_correct_excuse_close" deploy_close deploy_hyps;
val () =
  if aconv (cncl deploy_close) (cncl deploy_unmet) andalso
     not (List.exists (mentions "max_code_size") deploy_hyps) andalso
     length deploy_close_extra = 4
  then print "DEPLOY TEXT: THE TWO DEPLOY CLOSES CONCLUDE IT; NO HYPOTHESIS MENTIONS max_code_size; FOUR HYPOTHESES FROM THE DEPLOY CLOSE (FRAME SHAPE AND SOURCE EXCEPTION KIND)\n"
  else raise Fail "deploy text not as built";

(* T5's third case (and T4's: the same term) against the window's hypotheses,
   at unit := out.po_unit; Q is matched, the rest must agree as is. *)
val third_lines = List.map (fn c => if is_exists c then snd (dest_exists c) else c)
  (strip_conj (snd (strip_exists (fst (dest_conj focus_third_case)))));
val window_at = Q.INST [`unit` |-> `out.po_unit`] window;
val q_var = ``Q:ir_function -> instruction -> venom_state -> bool``;
fun gives h c = aconv h c orelse
  (mem_tm q_var (free_vars h) andalso
   can (ho_match_term [] (HOLset.addList (empty_tmset,
     List.filter (fn v => not (aconv v q_var)) (free_vars h))) h) c);
val () =
  let val missing = List.filter (fn h => not (List.exists (gives h) third_lines)) (hyps window_at)
  in print ("WINDOW HYPOTHESES AT unit := out.po_unit THE THIRD CASE DOES NOT GIVE AS IS: " ^
            Int.toString (length missing) ^ "\n");
     app (fn h => print ("  " ^ term_to_string h ^ "\n")) missing
  end;

(* The focus third case with the code-end block below the excused index, and
   the selection chain without its switch (plan session's ruling of
   2026-12-19).  Texts only; statements read at bf1a09d9a9. *)

(* The block is the window's per-visit code-end hypothesis at
   unit := out.po_unit, verbatim; the guard lemma's hypothesis at
   ctx := out.po_unit.cu_context and k := LENGTH s0.vs_requests is the same
   term. *)
fun is_code_end_line h = is_forall h andalso is_code_end (snd (strip_forall h));
fun one label xs = case xs of [x] => x | _ => raise Fail (label ^ ": " ^ Int.toString (length xs));
val window_block = one "window code-end line" (List.filter is_code_end_line (hyps window_at));
val guard_at = Q.INST [`ctx` |-> `out.po_unit.cu_context`, `k` |-> `LENGTH (s0:venom_state).vs_requests`]
  (SPEC_ALL requestCutGasCountTheory.request_cut_guard_before_j0);
val guard_block = one "guard code-end line" (List.filter is_code_end_line (hyps guard_at));
val () =
  if aconv window_block guard_block
  then print "BLOCK: THE WINDOW'S CODE-END HYPOTHESIS (unit := out.po_unit) IS aconv THE GUARD LEMMA'S (ctx := out.po_unit.cu_context, k := LENGTH s0.vs_requests)\n"
  else raise Fail "block forms differ";

val (tc_excuse, tc_halt) = dest_conj focus_third_case;
val (tc_vars, tc_body) = strip_exists tc_excuse;
val tc_parts = strip_conj tc_body;
fun insert_after_forall x [] = raise Fail "no prior-visit line"
  | insert_after_forall x (h :: t) =
      if is_forall h then h :: x :: t else h :: insert_after_forall x t;
val tc_parts_ce = insert_after_forall window_block tc_parts;
val focus_third_case_ce = mk_conj (list_mk_exists (tc_vars, list_mk_conj tc_parts_ce), tc_halt);
val () =
  if length (List.filter is_forall tc_parts) = 1 andalso
     all (fn v => tmem v tc_vars orelse tmem v (free_vars focus_third_case)) (free_vars window_block) andalso
     all (fn v => tmem v tc_vars) (List.filter (fn v => mem (fst (dest_var v)) ["q0", "qs", "j0", "s0"]) (free_vars window_block)) andalso
     length (free_vars focus_third_case_ce) = length (free_vars focus_third_case) andalso
     aconv (mk_conj (list_mk_exists (tc_vars,
              list_mk_conj (List.filter (not o aconv window_block) tc_parts_ce)), tc_halt)) focus_third_case
  then print "focus_third_case_ce IS focus_third_case WITH ONE CONJUNCT ADDED INSIDE ITS TRACE, RIGHT AFTER THE PRIOR-VISIT LINE: THE BLOCK, ITS q0, qs, j0, s0 THE TRACE'S OWN BOUND ONES; NOTHING ELSE\n"
  else raise Fail "third case with block not as built";
val () = print_text "focus_third_case_ce" (close_tm focus_third_case_ce);
val () = print_text "the block" (close_tm window_block);

val reps = ref 0;
fun swap_third old new t =
  if aconv t old then (reps := !reps + 1; new)
  else if is_comb t then mk_comb (swap_third old new (rator t), swap_third old new (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, swap_third old new b) end
  else t;
fun third_ce label n t =
  let val () = reps := 0
      val r = swap_third focus_third_case focus_third_case_ce t
  in if !reps = n then r else raise Fail (label ^ ": " ^ Int.toString (!reps) ^ " third cases") end;
fun third_back t = (reps := 0; swap_third focus_third_case_ce focus_third_case t);

(* The switch: every (guarded \/ fin = asm_opt_finalizer) ==> P becomes P and
   every (guarded \/ fin = asm_opt_finalizer) /\ P becomes P; clauses under
   fin = asm_opt_finalizer alone are untouched. *)
val guarded_v = mk_var ("guarded", bool);
fun is_fin_eq x = is_eq x andalso is_var (lhs x) andalso fst (dest_var (lhs x)) = "fin" andalso
  is_const (rhs x) andalso fst (dest_const (rhs x)) = "asm_opt_finalizer";
fun is_guard_disj t = is_disj t andalso aconv (fst (dest_disj t)) guarded_v andalso
  is_fin_eq (snd (dest_disj t));
val freed = ref ([] : term list);
fun unguard t =
  if is_imp_only t andalso is_guard_disj (fst (dest_imp t)) then
    (freed := snd (dest_imp t) :: !freed; unguard (snd (dest_imp t)))
  else if is_conj t andalso is_guard_disj (fst (dest_conj t)) then
    (freed := snd (dest_conj t) :: !freed; unguard (snd (dest_conj t)))
  else if is_comb t then mk_comb (unguard (rator t), unguard (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, unguard b) end
  else t;
fun mentions_c name t = can (find_term (fn x => is_const x andalso fst (dest_const x) = name)) t;
fun kind l =
  if mentions_c "inst_dload_in_section" l then "data-load"
  else if mentions_c "CODECOPY" l then "code-copy bound"
  else if can (find_term (aconv ``Label "code_end"``)) l then "no code_end label / data length"
  else "other";
fun unswitch label t =
  let val () = freed := []
      val n = length (find_terms is_guard_disj t)
      val r = unguard t
      val lines = rev (!freed)
  in if length lines = n andalso n > 0 andalso not (tmem guarded_v (free_vars r)) andalso
        null (find_terms (aconv guarded_v) r)
     then (print (label ^ ": " ^ Int.toString n ^ " CLAUSES LOSE (guarded \\/ fin = asm_opt_finalizer); guarded IS GONE; NOTHING ELSE CHANGES\n");
           app (fn l => print ("  [" ^ kind l ^ "] " ^ term_to_string l ^ "\n")) lines;
           r)
     else raise Fail (label ^ ": switch removal")
  end;

val chain_stored = [
  ("focus_walk_stopped_selection_own", concl gasFocusWalkInventoryReplayTheory.focus_walk_stopped_selection_own),
  ("focus_uniform_frontier_for", concl gasFocusUniformStopTheory.focus_uniform_frontier_for),
  ("focus_packet_coverage_for", concl gasFocusPacketCoverageTheory.focus_packet_coverage_for),
  ("focus_cut_guard_or_stop_for", concl gasFocusCutGuardsTheory.focus_cut_guard_or_stop_for),
  ("focus_source_cut_provider_for", concl gasFocusSourceProviderTheory.focus_source_cut_provider_for)];
(* Byte copy of focus_current_witness_guard_for[local] at bf1a09d9a9, gasFocusCutGuardsScript.sml:341 *)
val local_witness_guard = ``  cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  generate_context_plan C9 = SOME cpl /\
  n2w cpl.cp_initial_fmp = vs0.vs_initial_fmp /\
  (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP asm_lo l)) /\
  root_entry = vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl7; vs_inst_idx := 0|> /\
  C8.ctx_entry = SOME nm /\ lookup_function nm C8.ctx_functions = SOME root_tf /\
  fn_entry_label root_tf = SOME lbl7 /\
  j < LENGTH (trace_blocks [] 0 N C8 root_tf root_entry) /\
  EL j (trace_blocks [] 0 N C8 root_tf root_entry) = ((p,d,inst8.inst_id),fn8,inst8,s8) /\
  EVERY (o1_fn_shape C8) C8.ctx_functions /\
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8) raw_slots sites unused /\
  FLOOKUP acts p = SOME (sf,fn8,inc,entry,order,res,nrest) /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,row_order,in_state,h0,body_entry,done,front,closed,brest) /\
  src_inst = EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions) /\
  ((IS_SOME body_entry /\ q < LENGTH xs /\ EL q xs = inst8 /\
    z = DROP (phi_prefix_length bb.bb_instructions) ps ++ TAKE q xs) \/
   body_entry = NONE) /\
  ~in_revert_forward fn9 s9 /\
  raw_slots = Mcut ++ mr /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw /\
  LENGTH Mcut = LENGTH Ecut /\ LENGTH Mcut < n /\
  n <= LENGTH (gas_events_blocks f7 C7 root_sf (root_entry with vs_gas_readings := raw ++ [0w])) /\
  (!F gs tail.
    N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs ==>
    (?extra. Ecut = FST (rooted_eval F C7 levels
      (root_entry with vs_gas_readings := gs ++ tail)) ++ extra) /\
    (case SND (rooted_eval F C7 levels (root_entry with vs_gas_readings := gs ++ tail)) of
       OK u => FST (rooted_eval F C7 levels (root_entry with vs_gas_readings := gs ++ tail)) = Ecut
     | stopped =>
         run_blocks F C7 root_sf (root_entry with vs_gas_readings := gs ++ tail) = stopped /\
         gas_events_blocks F C7 root_sf (root_entry with vs_gas_readings := gs ++ tail) =
           FST (rooted_eval F C7 levels (root_entry with vs_gas_readings := gs ++ tail)))) /\
  (!F u.
    N <= F /\
    rooted_eval F C7 levels (root_entry with vs_gas_readings :=
      TAKE (LENGTH Mcut) raw ++ (DROP (LENGTH Mcut) raw ++ [0w])) = (Ecut,OK u) ==>
    raw_reachable (root_entry with vs_gas_readings :=
      TAKE (LENGTH Mcut) raw ++ (DROP (LENGTH Mcut) raw ++ [0w])) C7 sf src_inst u /\
    lowered_mem_fact cpl.cp_max_static_eom C7 sf src_inst u /\
    ((guarded \/ fin = asm_opt_finalizer) ==>
      code_end_offset_ok (\ctx fn i s. fn = sf /\ i = src_inst /\ s = u) C7) /\
    (~in_revert_forward fn8 s8 ==> ~in_revert_forward sf u) /\
    (inv_memory_observation inst8.inst_opcode ==>
      (IS_SOME body_entry /\ decode_read_at sf src_inst u ==>
       decode_read_at fn8 inst8 s8 \/ inst_mem_ranges inst8 s8 = []) /\
      (!op. MEM op inst8.inst_operands ==> eval_operand op u = eval_operand op s8) /\
      u.vs_initial_fmp = s8.vs_initial_fmp)) ==>
  ~in_revert_forward fn9 s9 /\
  (inst9.inst_opcode <> INVOKE /\ ~is_terminator inst9.inst_opcode ==>
   (decode_read_at fn8 inst8 s8 \/ source_memory_reads_disjoint cpl inst9 s9) /\
   context_source_memory_writes_disjoint cpl inst9 s9) /\
  ((guarded \/ fin = asm_opt_finalizer) ==>
   !dst x sz src off.
     inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
     code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
     FLOOKUP asm_lo "code_end" = SOME off ==>
     w2n (src - n2w off) < dimword (:256) DIV 2)``;
(* Byte copy of focus_history_visit_cut[local] at bf1a09d9a9, gasFocusSourceProviderScript.sml:3925 *)
val local_history_visit_cut = ``  C8.ctx_entry = SOME nm /\ lookup_function nm C8.ctx_functions = SOME root_tf /\
  fn_entry_label root_tf = SOME lbl /\
  root_entry = (vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) /\
  joint_trace vs0 C8 q80 evs8 qs8 (JointConfig stk8 PG8 G8 tn8 fn8 i8 s8 oms8 om8 hs8 hist8) /\
  j = LENGTH evs8 /\
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk8 PG8 G8 tn8 fn8 i8 s8 oms8 om8 hs8 hist8) raw_slots sites unused /\
  (!raw sf src_inst u.
    LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw /\
    raw_reachable (root_entry with vs_gas_readings := raw ++ [0w]) C7 sf src_inst u /\
    gas_cut (MIN (LENGTH (markf (raw ++ [0w]))) (LENGTH (raw ++ [0w])))
      (root_entry with vs_gas_readings := raw ++ [0w]) u ==>
    lowered_mem_fact cpl.cp_max_static_eom C7 sf src_inst u /\
    ((guarded \/ fin = asm_opt_finalizer) ==>
      inst_dload_in_section src_inst u /\
      code_end_offset_ok (\ctx fn i s. fn = sf /\ i = src_inst /\ s = u) C7)) ==>
  !h. h < j ==>
    ?a e tf inst visit_state stk PG G tn oms om hs hist.
      EL h (TAKE j (trace_blocks [] 0 N C8 root_tf root_entry)) =
        ((a,e,inst.inst_id),tf,inst,visit_state) /\
      EL h (q80::qs8) = JointConfig stk PG G tn tf inst visit_state oms om hs hist /\
      ?sf inc entry order res nrest bb bt ps xs ys rho in_state h0
        body_entry count front closed brest.
        FLOOKUP acts a = SOME (sf,tf,inc,entry,order,res,nrest) /\
        FLOOKUP blocks (a,e) =
          SOME (bb,bt,ps,xs,ys,rho,in_state,h0,body_entry,count,front,closed,brest) /\
        get_instruction bt visit_state.vs_inst_idx = SOME inst /\
        ((inv_memory_observation inst.inst_opcode \/ is_fallible inst \/
          inst.inst_opcode = INVOKE) /\ ~in_revert_forward tf visit_state ==>
          ?q z src_inst cuts levels Mcut Ecut Kcut mr er kr.
            src_inst = EL (LENGTH z)
              (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions) /\
            ((IS_SOME body_entry /\ LENGTH ps <= visit_state.vs_inst_idx /\
              visit_state.vs_inst_idx - LENGTH ps < LENGTH rho /\
              q = EL (visit_state.vs_inst_idx - LENGTH ps) rho /\ q < LENGTH xs /\
              (a <> p \/ e <> d \/ visit_state <> s8 \/
                (EVERY (\i. ~is_terminator i.inst_opcode) (TAKE q xs) /\
                 (!r. r < q /\ (EL r xs).inst_opcode = INVOKE ==> MEM r (TAKE count rho)))) /\
              (inv_memory_observation inst.inst_opcode \/ is_fallible inst \/
                 inst.inst_opcode = INVOKE ==> EL q xs = inst) /\
              z = DROP (phi_prefix_length bb.bb_instructions) ps ++ TAKE q xs) \/
             (a = p /\ e = d /\ visit_state = s8 /\ body_entry = NONE /\
              visit_state.vs_inst_idx < LENGTH ps /\ q = 0 /\
              z = DROP (phi_prefix_length bb.bb_instructions) (TAKE visit_state.vs_inst_idx ps))) /\
            MAP (\(ai,ds,ei,qi,zi). ai) cuts =
              REVERSE (GENLIST (\i. DROP i a) (SUC (LENGTH a))) /\
            LENGTH cuts = LENGTH levels /\
            (!i ai ds ei qi zi.
              i < LENGTH cuts /\ EL i cuts = (ai,ds,ei,qi,zi) ==>
              ?sfi tfi inci enti orderi resi nresti bbi bti psi xsi ysi rhoi
                ini hi bei counti fronti closedi resti later.
                FLOOKUP acts ai = SOME (sfi,tfi,inci,enti,orderi,resi,nresti) /\
                FLOOKUP blocks (ai,ei) =
                  SOME (bbi,bti,psi,xsi,ysi,rhoi,ini,hi,bei,counti,fronti,closedi,resti) /\
                orderi = ds ++ ei::later /\
                (if SUC i = LENGTH cuts then
                  ai = a /\ ei = e /\ qi = q /\ zi = z
                else
                  ?cid h b0 done_at_call child_entry ret.
                    EL (SUC i) (MAP (\(aj,djs,ej,qj,zj). aj) cuts) = (ei,cid)::ai /\
                    FLOOKUP calls (ai,ei,cid) =
                      SOME (qi,h,b0,done_at_call,child_entry,ret) /\
                    qi < LENGTH xsi /\ (EL qi xsi).inst_id = cid /\
                    zi = DROP (phi_prefix_length bbi.bb_instructions) psi ++ TAKE qi xsi /\
                    EVERY (\x. ~is_terminator x.inst_opcode) (TAKE qi xsi) /\
                    (!r. r < qi /\ (EL r xsi).inst_opcode = INVOKE ==>
                      MEM r done_at_call)) /\
                EL i levels =
                  (sfi,
                   MAP (\f.
                     (FST (THE (FLOOKUP blocks (ai,f))),f,
                      DROP (phi_prefix_length
                        (FST (THE (FLOOKUP blocks (ai,f)))).bb_instructions)
                        (FST (THE (FLOOKUP blocks (ai,f)))).bb_instructions)) ds ++
                     [(bbi,ei,zi)],
                   if SUC i = LENGTH cuts then NONE else SOME (EL qi xsi))) /\
            Mcut = FLAT (MAP (\(ai,ds,ei,qi,zi).
              FLAT (MAP (\f. FLAT (THE (FLOOKUP ms_tab (ai,f)))) ds) ++
              FLAT (TAKE qi (THE (FLOOKUP ms_tab (ai,ei))))) cuts) /\
            Ecut = FLAT (MAP (\(ai,ds,ei,qi,zi).
              FLAT (MAP (\f. FLAT (THE (FLOOKUP es_tab (ai,f)))) ds) ++
              FLAT (TAKE qi (THE (FLOOKUP es_tab (ai,ei))))) cuts) /\
            Kcut = FLAT (MAP (\(ai,ds,ei,qi,zi).
              FLAT (MAP (\f. FLAT (THE (FLOOKUP ks_tab (ai,f)))) ds) ++
              FLAT (TAKE qi (THE (FLOOKUP ks_tab (ai,ei))))) cuts) /\
            raw_slots = Mcut ++ mr /\ sites = Ecut ++ er /\ (FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab
              ([],e)))) (FST (SND (SND (SND (SND (THE (FLOOKUP acts []))))))))) = Kcut ++ kr /\
            LENGTH Mcut = LENGTH Ecut /\ LENGTH Mcut = LENGTH Kcut /\
            (!F gs tail.
              N <= F /\
              LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs ==>
              (?extra. Ecut = FST (rooted_eval F C7 levels
                (root_entry with vs_gas_readings := gs ++ tail)) ++ extra) /\
              (case SND (rooted_eval F C7 levels (root_entry with vs_gas_readings := gs ++ tail)) of
                OK u =>
                  FST (rooted_eval F C7 levels
                    (root_entry with vs_gas_readings := gs ++ tail)) = Ecut /\
                  u.vs_gas_readings = tail /\
                  (?before after.
                    trace_blocks [] 0 F C7 root_sf
                      (root_entry with vs_gas_readings := gs ++ tail) =
                      before ++ [((a,e,(EL (LENGTH z)
                        (DROP (phi_prefix_length bb.bb_instructions)
                          bb.bb_instructions)).inst_id),sf,
                        EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions)
                          bb.bb_instructions),u)] ++ after /\
                    trace_gas before = ZIP (Kcut,gs)) /\
                  (!tail'. rooted_eval F C7 levels
                    (root_entry with vs_gas_readings := gs ++ tail') =
                      (Ecut,OK (u with vs_gas_readings := tail'))) /\
                  (body_entry = NONE ==>
                    u with vs_gas_readings := visit_state.vs_gas_readings = visit_state) /\
                  (a = p /\ e = d /\ IS_SOME body_entry /\
                   inv_memory_observation inst.inst_opcode /\ EL q xs = inst ==>
                    (!op. MEM op inst.inst_operands ==>
                      eval_operand op u = eval_operand op visit_state) /\
                    u.vs_initial_fmp = visit_state.vs_initial_fmp)
              | stopped =>
                  run_blocks F C7 root_sf
                    (root_entry with vs_gas_readings := gs ++ tail) = stopped /\
                  gas_events_blocks F C7 root_sf
                    (root_entry with vs_gas_readings := gs ++ tail) =
                      FST (rooted_eval F C7 levels
                        (root_entry with vs_gas_readings := gs ++ tail)))) /\
            (!F gs tail n u.
              N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs /\
              LENGTH Mcut < n /\
              mem_inv (\ctx src_fn src_inst src_state.
                gas_cut n (root_entry with vs_gas_readings := gs ++ tail) src_state ==>
                  static_mem_ok cpl.cp_max_static_eom ctx src_fn src_inst src_state)
                C7 (root_entry with vs_gas_readings := gs ++ tail) /\
              rooted_eval F C7 levels (root_entry with vs_gas_readings := gs ++ tail) =
                (Ecut,OK u) ==>
              static_mem_ok cpl.cp_max_static_eom C7 sf src_inst u /\
              ~in_revert_forward sf u /\
              (inv_memory_observation src_inst.inst_opcode ==>
                (!op. MEM op src_inst.inst_operands ==> eval_operand op u = eval_operand op visit_state) /\
                u.vs_initial_fmp = visit_state.vs_initial_fmp)) /\
            (!raw F u.
              LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw ==>
              N <= F /\ LENGTH Mcut < MIN (LENGTH (markf (raw ++ [0w]))) (LENGTH (raw ++ [0w])) /\
              rooted_eval F C7 levels (root_entry with vs_gas_readings := (TAKE (LENGTH Mcut) raw) ++
                (DROP (LENGTH Mcut) raw ++ [0w])) = (Ecut,OK u) ==>
              raw_reachable (root_entry with vs_gas_readings := (TAKE (LENGTH Mcut) raw) ++
                (DROP (LENGTH Mcut) raw ++ [0w])) C7 sf src_inst u /\
              gas_cut (MIN (LENGTH (markf (raw ++ [0w]))) (LENGTH (raw ++ [0w])))
                (root_entry with vs_gas_readings := (TAKE (LENGTH Mcut) raw) ++
                  (DROP (LENGTH Mcut) raw ++ [0w])) u /\
              lowered_mem_fact cpl.cp_max_static_eom C7 sf src_inst u /\
              u.vs_gas_readings = DROP (LENGTH Mcut) raw ++ [0w] /\
              ((guarded \/ fin = asm_opt_finalizer) ==>
                inst_dload_in_section src_inst u /\
                code_end_offset_ok (\ctx fn i s. fn = sf /\ i = src_inst /\ s = u) C7) /\
              (~in_revert_forward tf visit_state ==> ~in_revert_forward sf u) /\
              (inv_memory_observation inst.inst_opcode ==>
                (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op visit_state) /\
                u.vs_initial_fmp = visit_state.vs_initial_fmp)))``;
(* Byte copy of focus_joint_selectable_stop_or_guards_at[local] at bf1a09d9a9, gasFocusUniformStopScript.sml:665 *)
val local_stop_test = ``  cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  joint_trace vs0 C9 q90 evs9 qs9
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  C8.ctx_entry = SOME entry /\ o1_ctx_shape C9 /\ code_layout_valid vs0 /\
  ((?post. step_inst 0 C9 inst9 s9 = OK post) \/
   (inst9.inst_opcode <> PHI /\ ~is_param_opcode inst9.inst_opcode)) ==>
  ((~in_revert_forward fn9 s9 /\
    (inst9.inst_opcode <> INVOKE /\ ~is_terminator inst9.inst_opcode ==>
      source_memory_reads_disjoint cpl inst9 s9 /\
      context_source_memory_writes_disjoint cpl inst9 s9) /\
    ((guarded \/ fin = asm_opt_finalizer) ==>
      !dst x sz src off.
        inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
        code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
        FLOOKUP asm_lo "code_end" = SOME off ==>
        w2n (src - n2w off) < dimword (:256) DIV 2) /\
    active_inst fn9 inst9 s9 /\
    (inst9.inst_opcode = INVOKE ==>
      ?nm ops callee args ent.
        decode_invoke inst9 = SOME (nm,ops) /\
        lookup_function nm C9.ctx_functions = SOME callee /\
        eval_operands ops s9 = SOME args /\ setup_callee callee args s9 = SOME ent) /\
    (inst9.inst_opcode <> INVOKE ==>
      (?u. step_inst 0 C9 inst9 s9 = OK u /\ ~u.vs_halted) \/
      (stk9 <> [] /\ ?ir u. step_inst 0 C9 inst9 s9 = IntRet ir u))) \/
   ((inv_memory_observation inst8.inst_opcode \/ is_fallible inst8 \/
     inst8.inst_opcode = INVOKE \/ is_terminator inst8.inst_opcode) /\
    ((inst9 = inst8 /\ inst8.inst_opcode <> INVOKE /\
       ((?u. step_inst fuel C8 inst8 s8 = Halt u) \/
        (?ex u. step_inst fuel C8 inst8 s8 = Abort ex u)) /\
       ((?u. step_inst 0 C9 inst9 s9 = Halt u) \/
        (?ex u. step_inst 0 C9 inst9 s9 = Abort ex u)) /\
       ~in_revert_forward fn9 s9 /\
       visit_memory_guard cpl inst9 s9 /\
       ((guarded \/ fin = asm_opt_finalizer) ==>
         !dst x sz src off.
           inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
           code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
           FLOOKUP asm_lo "code_end" = SOME off ==>
           w2n (src - n2w off) < dimword (:256) DIV 2) /\
       active_inst fn9 inst9 s9) \/
     in_revert_forward fn9 s9 \/
     (inst9.inst_opcode <> INVOKE /\ ~visit_memory_guard cpl inst9 s9) \/
     ((guarded \/ fin = asm_opt_finalizer) /\
      ?dst x sz src off.
        inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
        code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
        FLOOKUP asm_lo "code_end" = SOME off /\
        ~(w2n (src - n2w off) < dimword (:256) DIV 2)) \/
     (inst9.inst_opcode = INVOKE /\
      ~(?nm ops callee args ent.
        decode_invoke inst9 = SOME (nm,ops) /\
        lookup_function nm C9.ctx_functions = SOME callee /\
        eval_operands ops s9 = SOME args /\ setup_callee callee args s9 = SOME ent)) \/
     (inst9.inst_opcode <> INVOKE /\ ?err. step_inst 0 C9 inst9 s9 = Error err))))``;
val chain_local = [
  ("focus_joint_selectable_stop_or_guards_at[local]", local_stop_test),
  ("focus_current_witness_guard_for[local]", local_witness_guard),
  ("focus_history_visit_cut[local]", local_history_visit_cut)];
val chain_texts = List.map (fn (n, t) =>
  let val r = close_tm (unswitch n t) in print_text (n ^ ", NO SWITCH") r; (n, r) end)
  (chain_stored @ chain_local);

(* T1: the switch removed and its create disjunct on focus_third_case_ce. *)
val t1_stored = concl gasFocusWalkInventoryReplayTheory.focus_stopped_filling_replay_for;
val t1_new = third_ce "T1" 1 (unswitch "focus_stopped_filling_replay_for (T1)" t1_stored);
val () =
  if aconv (third_back t1_new) (unguard t1_stored) andalso !reps = 1
  then print "T1: NEW = STORED WITH THE SWITCH REMOVED AS LISTED AND focus_third_case -> focus_third_case_ce IN ITS CREATE DISJUNCT; NOTHING ELSE\n"
  else raise Fail "T1 not as built";
val () = print_text "focus_stopped_filling_replay_for (T1), NEW" (close_tm t1_new);

(* T4 and T5: their two data-load hypotheses lose fin = asm_opt_finalizer ==>,
   and their third case is focus_third_case_ce. *)
val undl = ref ([] : term list);
fun undload t =
  if is_imp_only t andalso is_fin_eq (fst (dest_imp t)) andalso
     mentions_c "inst_dload_in_section" (snd (dest_imp t))
  then (undl := snd (dest_imp t) :: !undl; undload (snd (dest_imp t)))
  else if is_comb t then mk_comb (undload (rator t), undload (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, undload b) end
  else t;
fun producer_text label th =
  let val stored = concl th
      val () = undl := []
      val unloaded = undload stored
      val lines = rev (!undl)
      val new = third_ce label 1 unloaded
      val (sh, _) = dest_imp (body stored)
      (* the first is the per-reading hypothesis, the second the !D
         antecedent of the conclusion *)
      val () = if length lines = 2 andalso
                  List.exists (fn h => can (find_term (aconv (hd lines))) h) (strip_conj sh) andalso
                  not (List.exists (fn h => can (find_term (aconv (List.nth (lines, 1)))) h) (strip_conj sh))
               then () else raise Fail (label ^ ": data-load lines")
      val () = if aconv (third_back new) unloaded andalso !reps = 1 then ()
               else raise Fail (label ^ ": not as built")
  in print (label ^ ": NEW = STORED (bf1a09d9a9) WITH fin = asm_opt_finalizer ==> DROPPED FROM ITS TWO DATA-LOAD HYPOTHESES AND focus_third_case -> focus_third_case_ce; NOTHING ELSE\n");
     app (fn l => print ("  [now unguarded] " ^ term_to_string l ^ "\n")) lines;
     print_text (label ^ ", NEW") (close_tm new);
     close_tm new
  end;
val t4_new = producer_text "focus_producer_finalizer_own_exit (T4)"
  gasFocusPrefixDriverTheory.focus_producer_finalizer_own_exit;
val t5_new = producer_text "focus_producer_finalizer_static_own (T5)"
  gasFocusStaticPrefixDriverTheory.focus_producer_finalizer_static_own;

(* T6: the text built above on its stored statement, its two third cases on
   focus_third_case_ce. *)
val t6_ce = third_ce "T6" 2 t6_new;
val () =
  if aconv (third_back t6_ce) t6_new andalso !reps = 2 andalso
     not (tmem guarded_v (free_vars t6_ce)) andalso
     null (find_terms (fn x => is_imp_only x andalso is_fin_eq (fst (dest_imp x)) andalso
                               mentions_c "inst_dload_in_section" (snd (dest_imp x))) t6_ce)
  then print "T6: NEW = THE TEXT ABOVE WITH BOTH ITS focus_third_case -> focus_third_case_ce; NO SWITCH AND NO FINALISER-GUARDED DATA-LOAD CLAUSE IN IT; NOTHING ELSE\n"
  else raise Fail "T6 not as built";
val () = print_text "focus_finalizer_selected_request_replay_own (T6), NEW" (close_tm t6_ce);

(* The closes against focus_third_case_ce: a hypothesis is given when a line
   of the third case's trace is it (a per-visit line also gives each conjunct
   of its conclusion; Q is matched), or when the producer takes it. *)
fun third_lines_of tc = List.map (fn c => if is_exists c then snd (dest_exists c) else c)
  (strip_conj (snd (strip_exists (fst (dest_conj tc)))));
fun projections l =
  let val (vs, b) = strip_forall l in
    if is_imp_only b then
      let val (a, c) = dest_imp b
      in l :: List.map (fn c' => list_mk_forall (vs, mk_imp (a, c'))) (strip_conj c) end
    else [l]
  end;
val ce_lines = List.concat (List.map projections (third_lines_of focus_third_case_ce));
val () =
  if List.exists (aconv window_block) (third_lines_of focus_third_case_ce)
  then print "CODE-END: THE WINDOW'S CODE-END HYPOTHESIS IS A LINE OF focus_third_case_ce AS IS\n"
  else raise Fail "code-end line not supplied";
fun open_against label hs producer =
  let val ph = strip_conj (fst (dest_imp (body producer)))
      val missing = List.filter (fn h => not (List.exists (gives h) ce_lines) andalso not (mem_tm h ph)) hs
  in print ("HYPOTHESES OF " ^ label ^ " NEITHER focus_third_case_ce NOR THE PRODUCER GIVES AS IS: " ^
            Int.toString (length missing) ^ "\n");
     app (fn h => print ("  " ^ term_to_string h ^ "\n")) missing
  end;
val () = open_against "call_create_excuse_frame_outcome (unit := out.po_unit; producer T5)"
  (hyps window_at @ exit_extra @ count_extra) t5_new;
val deploy_window_at = Q.INST [`unit` |-> `out.po_unit`] deploy_window;
val () = open_against "deploy_create_excuse_outcome (unit := out.po_unit; producer T4 at es0 := shadow_head es)"
  (hyps deploy_window_at @
   List.map (Term.subst [``es0:execution_state`` |-> es_head]) (exit_extra @ count_extra) @
   deploy_close_extra)
  (Term.subst [``es0:execution_state`` |-> es_head] (body t4_new));

(* The select caller: its two data-load hypotheses lose
   fin = asm_opt_finalizer ==> as in T4 and T5, the code-end label conjunct
   of its label block leaves that block as its own unguarded hypothesis, and
   its create arm is focus_third_case_ce. *)
val select_stored = concl gasFocusPrefixDriverTheory.focus_finalizer_select_replay_own;
val fin_eq_tm = one "fin equation" (op_mk_set aconv (find_terms is_fin_eq select_stored));
fun reguard lines t =
  if mem_tm t lines then mk_imp (fin_eq_tm, t)
  else if is_comb t then mk_comb (reguard lines (rator t), reguard lines (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, reguard lines b) end
  else t;
val () = undl := [];
val select_unloaded = undload select_stored;
val select_dload = rev (!undl);
val (sel_vs, sel_b) = strip_forall select_unloaded;
val (sel_a, sel_c) = dest_imp sel_b;
val sel_hs = strip_conj sel_a;
fun is_label_line t = is_forall t andalso can (find_term (aconv ``Label "code_end"``)) t;
fun is_label_block h = is_imp_only h andalso is_fin_eq (fst (dest_imp h)) andalso
  List.exists is_label_line (strip_conj (snd (dest_imp h)));
val sel_block = one "select label block" (List.filter is_label_block sel_hs);
val sel_parts = strip_conj (snd (dest_imp sel_block));
val sel_label = one "code-end label line" (List.filter is_label_line sel_parts);
val sel_block_rest =
  mk_imp (fin_eq_tm, list_mk_conj (List.filter (not o is_label_line) sel_parts));
fun swap_hyps f t =
  let val (vs, b) = strip_forall t
      val (a, c) = dest_imp b
  in list_mk_forall (vs, mk_imp (list_mk_conj (f (strip_conj a)), c)) end;
fun split_block hs = List.concat (List.map (fn h =>
  if aconv h sel_block then [sel_block_rest, sel_label] else [h]) hs);
fun join_block [] = []
  | join_block [h] = [h]
  | join_block (h :: h' :: hs) =
      if aconv h sel_block_rest andalso aconv h' sel_label then sel_block :: join_block hs
      else h :: join_block (h' :: hs);
val select_new = third_ce "select" 1 (swap_hyps split_block select_unloaded);
val () =
  if length select_dload = 2 andalso
     mem_tm (mk_imp (fin_eq_tm, hd select_dload)) (List.concat (List.map
       (fn h => find_terms is_imp_only h) (strip_conj (fst (dest_imp (body select_stored)))))) andalso
     aconv (reguard select_dload (swap_hyps join_block (third_back select_new))) select_stored andalso
     !reps = 1
  then print "focus_finalizer_select_replay_own (select): NEW = STORED (bf1a09d9a9) WITH fin = asm_opt_finalizer ==> DROPPED FROM ITS TWO DATA-LOAD HYPOTHESES, THE CODE-END LABEL CONJUNCT TAKEN OUT OF ITS fin-GUARDED LABEL BLOCK AS ITS OWN UNGUARDED HYPOTHESIS RIGHT AFTER THAT BLOCK, AND focus_third_case -> focus_third_case_ce; NOTHING ELSE\n"
  else raise Fail "select not as built";
val () = app (fn l => print ("  [now unguarded, data load] " ^ term_to_string l ^ "\n")) select_dload;
val () = print ("  [now unguarded, code-end label] " ^ term_to_string sel_label ^ "\n");
val () = print ("  [still under fin, rest of the label block] " ^ term_to_string sel_block_rest ^ "\n");
val () = app (fn x => print ("  [still under fin, elsewhere] " ^ term_to_string x ^ "\n"))
  (List.filter (fn x => not (aconv x sel_block_rest))
     (find_terms (fn x => is_imp_only x andalso is_fin_eq (fst (dest_imp x))) select_new));
val () = print_text "focus_finalizer_select_replay_own (select), NEW" (close_tm select_new);
