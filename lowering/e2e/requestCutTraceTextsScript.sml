Theory requestCutTraceTexts
Ancestors
 requestCutSelectedReplay guardRequestCutOpt guardRequestCutIdentity
 guardRequestCutAlignment e2eRequestCutDefs createHaltDefs frameJointTrace
 frameOutcome venomRunBounded codegenSymRel unitMemInv o1PassContract
 staticAbortDefs decodeAbortDefs contextCodegenRel fnFrameSymbolicPrefix
 contextRawReachable o1PipelineCorrect venomState list callGuardGasLinkProof
 requestCutReplayJoin requestCutCoveredInvariants requestCutReplaySuffix
 requestCutFrontierObservation requestCutAbortObservation[qualified]
 createHaltRun dftGasAheadDefs venomCallOracleDefs dftGasOracleDefs dftDefs
 gasFocusPrefixDriver venomEffects venomExecSemantics venomInst extCallOracle
 words fnFrameRequestPrefixOpt fnFrameRequestPrefix requestCutFrontierGuards
 requestCutRetainedGuard o1ContractCfgNormJointCursors o1CreateSizeTransport
 createWindowExitRequest relation dftCreateHaltCore dftWaveStaticMemoryInv
 asmFrameCreateStep asmOptOwnReadTraceRecordingExit
 asmOwnReadTraceRecordingExit deployFrameReplay e2eDefs
 requestCutWindowGasTexts asmFrameSurplus e2eEntry callTrace
 requestCutGasCount linkedDeployEntry vyperTypeContract immSectionDead
 loweringStateRelDefs vyperLoweringCorrect decodeReadSelectedOwn
 decodeReadFrame asmOwnProtectedTrace e2eGasSufficient contextStaticAbortRel
 dftGasInvCrossingProbe fnBlockBodySteps asmSymSem asmOptimizer asmSymBridge
 asmSymPc deepInstSim codegenRequestPrefix jointRequestCut asmSem
 asmOptMergeJumpdests dftGasInvFlexibleTrace dftRunRel decodeReadProtected
 createSizeExit dftFinitePacket dftGasFromListTraceDefs
 dftWaveStaticGasContract dftContractGas asmOwnReadTrace
 asmOwnReadTraceClosure asmOwnReadTraceReplay asmOptOwnReadTrace
 staticAbortProtectedActualPrefix createHaltRunPin gasFocusStaticPrefixDriver

(* Draft statement texts for the create rule on the joint trace: the call
   guard's frame statement, the whole-run third case, the per-request
   memory conjunct over all joint traces, and their cores and consumers.
   Nothing here is a theorem: each text is checked to be a closed
   proposition and printed. *)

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

fun is_app_of c t = is_comb t andalso same_const c (fst (strip_comb t));

(* ===== TEXT 3: the per-request memory conjunct over joint traces (DRAFT
   until the planner coverage lemma is proved).  At every index of every
   joint trace from the entry state that is inside cut k and off the static
   abort prefix, and all of whose predecessors have the plain fact, the
   plain fact holds or the padded, clipped exemption does. *)
fun trace_mem_universal C vs0 k eom = ``
  !q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
    joint_trace ^vs0 ^C q0 evs qs qlast /\ j <= LENGTH evs /\
    EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
    request_cut ^k s /\ ~in_static_abort_prefix fn s /\
    (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
       i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
       lowered_mem_ok ^eom (w2n s1.vs_initial_fmp) ^C fn1 inst1 s1) ==>
    lowered_mem_ok ^eom (w2n s.vs_initial_fmp) ^C fn inst s \/
    ?pad. create_halt_exempt (lowered_mem_fact ^eom ^C) fn
      (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                vs_outcomes := TAKE (^k - LENGTH s.vs_requests) s.vs_outcomes|>)``;

(* The code-end bound in the same trace form (ruled R16): at an index
   inside the cut and off the static abort prefix all of whose predecessors
   have the plain fact, the bound holds at that index. *)
fun trace_code_end_universal C vs0 k eom = ``
  !q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
    joint_trace ^vs0 ^C q0 evs qs qlast /\ j <= LENGTH evs /\
    EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
    request_cut ^k s /\ ~in_static_abort_prefix fn s /\
    (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
       i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
       lowered_mem_ok ^eom (w2n s1.vs_initial_fmp) ^C fn1 inst1 s1) ==>
    code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s) ^C``;

(* The request clause's two cut conjuncts in trace form. *)
fun trace_cut_conjunct C vs0 k =
  let val eom = mk_var ("eom", ``:num``)
  in mk_exists (eom, list_mk_conj [``max_live_eom ^C = SOME ^eom``,
       trace_mem_universal C vs0 k eom, trace_code_end_universal C vs0 k eom]) end;

(* The every-state memory conjunct and the code-end conjunct after it. *)
fun is_cut_mem_conjunct t =
  is_exists t andalso fst (dest_var (fst (dest_exists t))) = "eom" andalso
  can (find_term (same_const ``request_cut``)) t andalso
  can (find_term (same_const ``mem_inv``)) t;

fun is_cut_code_end t =
  is_comb t andalso is_comb (rator t) andalso
  same_const ``code_end_offset_ok`` (rator (rator t)) andalso
  can (find_term (same_const ``request_cut``)) t;

fun is_cut_pair t =
  is_conj t andalso is_cut_mem_conjunct (fst (dest_conj t)) andalso
  (let val r = snd (dest_conj t)
   in is_cut_code_end r orelse (is_conj r andalso is_cut_code_end (fst (dest_conj r))) end);

fun to_trace_form t =
  let
    val (m, r) = dest_conj t
    val minv = snd (dest_conj (snd (dest_exists m)))
    val (C, vs0) = (rand (rator minv), rand minv)
    val k = rand (rator (the_one "request cut" (fn u => is_comb u andalso is_comb (rator u) andalso
                                                       same_const ``request_cut`` (rator (rator u))) minv))
    val new = trace_cut_conjunct C vs0 k
  in if is_cut_code_end r then new else mk_conj (new, snd (dest_conj r)) end;

val text3 = close_tm (trace_cut_conjunct ``C:venom_context`` ``vs0:venom_state`` ``k:num``);
val () = print_text "3: per-request memory and code-end conjuncts over joint traces (DRAFT)" text3;

(* ===== TEXT 1: call_guard_gas_link_stmt_def, new body.  Old: the signed
   text (3bd13155bf).  Hunk A: the H' clause concludes the old conclusion
   or one direct frame statement (the source halts, the frame fails).
   Hunk B: the request clause's memory and code-end conjuncts are TEXT 3
   at the clause's cut.  Everything else is the signed text. *)
val gaslink_signed = ``
  !fin policy tops runtime_bc am tx ret es r es'.
    vyper_call_staging fin policy tops runtime_bc am tx ret es /\
    s1_request_prefix tops /\
    run_call es = SOME (r, es') /\
    ~frame_resource_starved es r es' ==>
    gas_readings_rel (gas_readings es)
      (\gs.
         ?rpolicy unit out prog prog' cp fmp vs marks tail.
           gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
           resolve_o1_policy policy = SOME rpolicy /\
           lower_vyper_runtime_unit tops rpolicy = SOME unit /\
           o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
           codegen_assembly rpolicy out.po_unit = SOME prog /\
           generate_context_plan out.po_unit.cu_context = SOME cp /\
           fin rpolicy prog = SOME prog' /\
           runtime_bc = assemble prog' /\
           fmp_variant_room (SOME fmp) out.po_unit.cu_context
             (opt_entry_state_own prog prog' cp es) /\
           w2n fmp < 2 ** 254 /\
           unit_alloca_budget unit.cu_context +
             32 * ctx_dload_count unit.cu_context <= w2n fmp /\
           raw_variant fmp vs (opt_entry_state_own prog prog' cp es) /\
           (!H':(bool # bytes32 # type_value) list # num list.
              (?fr. terminates (run_context fr unit.cu_context vs)) /\
              raw_unit_memory_ok unit.cu_context vs /\
              ptr_discipline 0 unit.cu_context vs /\
              taint_within
                (cx_dead H' (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                unit.cu_context vs /\
              mem_inv dload_offset_ok unit.cu_context vs /\
              mem_inv dload_headroom_ok unit.cu_context vs /\
              mem_inv
                (\ctx fn inst s. inst_dload_in_section inst s /\
                  s.vs_code = vs.vs_code /\
                  s.vs_data_section = vs.vs_data_section)
                unit.cu_context vs ==>
              ctx_sim
                (cx_dead H' (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                unit.cu_context out.po_unit.cu_context vs
                (opt_entry_state_own prog prog' cp es) /\
              (!fuel fuel' post tpost.
                 run_context fuel unit.cu_context vs = Abort Revert_abort post /\
                 run_context fuel' out.po_unit.cu_context (opt_entry_state_own prog prog' cp es) = Abort Revert_abort tpost ==>
                 tpost.vs_returndata = post.vs_returndata) /\
              ctx_abort_rq
                (cx_dead H' (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                unit.cu_context out.po_unit.cu_context vs
                (opt_entry_state_own prog prog' cp es) /\
              (fin = asm_opt_finalizer ==>
               code_end_offset_ok
                 (\ctx fn inst s.
                   raw_reachable (opt_entry_state_own prog prog' cp es) ctx fn inst s /\
                   ~in_static_abort_prefix fn s)
                 out.po_unit.cu_context) /\
              ((o1_lowered_inv out.po_unit.cu_context (opt_entry_state_own prog prog' cp es) /\
                (fin = asm_opt_finalizer ==>
                 code_end_offset_ok
                   (raw_reachable (opt_entry_state_own prog prog' cp es))
                   out.po_unit.cu_context)) \/
               ((?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
                  mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                            lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
                    out.po_unit.cu_context (opt_entry_state_own prog prog' cp es)) /\
                !fuel. terminates (run_context fuel unit.cu_context vs) ==>
                       ?u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u))) /\
           source_unit_execution_correct_at marks tops ret am (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) unit vs /\
           !tail' res am' rqs obs obs_pre rq outcome sfx H.
             call_external_trace (SOME vs.vs_outcomes)
               (gas_explicit marks vs.vs_gas_readings ++ tail') am (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) =
               (res,am',rqs,obs) /\
             ~source_exempt tops (res,am',rqs) /\
             obs = obs_pre ++ StorageOutcome rq outcome :: sfx /\
             valid_horizon
               (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE)
               (initial_state am []) H obs_pre ==>
             (computed_precompile rq ==>
                outcome.co_accounts = rq.cr_accounts /\
                outcome.co_tStorage = rq.cr_tStorage) /\
             (~computed_precompile rq ==>
                recorded_outcomes_count obs_pre < LENGTH rqs /\
                EL (recorded_outcomes_count obs_pre) rqs = rq /\
                raw_safe_rq_upto
                  (cx_dead H (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                  0 (recorded_outcomes_count obs_pre) unit.cu_context vs /\
                (?fn inst s fuel s'.
                   raw_reachable vs unit.cu_context fn inst s /\
                   inst.inst_opcode <> INVOKE /\
                   LENGTH s.vs_requests = recorded_outcomes_count obs_pre /\
                   step_inst fuel unit.cu_context inst s = OK s' /\
                   recorded_outcomes_count obs_pre < LENGTH s'.vs_requests /\
                   request_agree H tx.target
                     rq (EL (recorded_outcomes_count obs_pre) s'.vs_requests) /\
                   outcome =
                     (if s.vs_outcomes = [] then failed_outcome rq
                      else HD s.vs_outcomes) /\
                   ((?fn' inst' t fuel' t'.
                      raw_reachable (opt_entry_state_own prog prog' cp es)
                        out.po_unit.cu_context fn' inst' t /\
                      inst'.inst_opcode <> INVOKE /\
                      LENGTH t.vs_requests = recorded_outcomes_count obs_pre /\
                      step_inst fuel' out.po_unit.cu_context inst' t = OK t' /\
                      recorded_outcomes_count obs_pre < LENGTH t'.vs_requests /\
                      request_agree_except
                        (cx_dead H (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                        (EL (recorded_outcomes_count obs_pre) s'.vs_requests)
                        (EL (recorded_outcomes_count obs_pre) t'.vs_requests) /\
                      t.vs_outcomes = s.vs_outcomes) \/
                    recorded_outcomes_count obs_pre < LENGTH (call_requests es) /\
                    request_agree_except
                      (cx_dead H (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                      (EL (recorded_outcomes_count obs_pre) s'.vs_requests)
                      (EL (recorded_outcomes_count obs_pre) (call_requests es)) /\
                    s.vs_outcomes <> [] /\
                    MEM (EL (recorded_outcomes_count obs_pre) (call_requests es), HD s.vs_outcomes)
                      (call_trace es))) /\
                ctx_rq_upto
                  (cx_dead H (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                  (recorded_outcomes_count obs_pre)
                  unit.cu_context out.po_unit.cu_context
                  vs (opt_entry_state_own prog prog' cp es) /\
                (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
                  mem_inv (\ctx fn inst s. (request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s) ==>
                    lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s \/
                    ?pad. create_halt_exempt (lowered_mem_fact eom ctx) fn
                            (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                                      vs_outcomes := TAKE (recorded_outcomes_count obs_pre - LENGTH s.vs_requests) s.vs_outcomes|>))
                  out.po_unit.cu_context (opt_entry_state_own prog prog' cp es)) /\
                code_end_offset_ok (\ctx fn inst s. raw_reachable (opt_entry_state_own prog prog' cp es) ctx fn inst s /\
                    request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s) out.po_unit.cu_context))
``;

val (gl_vs, gl_body) = strip_forall gaslink_signed;
val (gl_es, gl_r, gl_es') = (var_named gl_vs "es", var_named gl_vs "r", var_named gl_vs "es'");

fun is_hprime_clause t =
  is_forall t andalso fst (dest_var (fst (dest_forall t))) = "H'";

fun frame_excuse_case t =
  let
    val (h, b) = dest_forall t
    val (ant, c) = dest_imp b
    val cs = strip_conj c
    val () = if length cs = 5 then () else raise Fail "H' conclusion not as read"
    val (sim, rd, rq, code_end, cases) = (el 1 cs, el 2 cs, el 3 cs, el 4 cs, el 5 cs)
    val halt = snd (dest_conj (snd (dest_disj cases)))
    val () = if is_forall halt then () else raise Fail "halt line not as read"
    val frame_fails = ``?exc rdata lgs. frame_outcome ^gl_es ^gl_r ^gl_es' (SOME exc) rdata lgs``
  in
    mk_forall (h, mk_imp (ant,
      mk_disj (list_mk_conj [sim, rd, rq, code_end, cases], mk_conj (halt, frame_fails))))
  end;

val text1 =
  let
    val a = changed gl_body (map_matching is_hprime_clause frame_excuse_case gl_body)
    val _ = the_one "request clause cut conjuncts" is_cut_pair a
    val b = changed a (map_matching is_cut_pair to_trace_form a)
  in list_mk_forall (gl_vs, b) end;
val () = print_text "1: call_guard_gas_link_stmt_def, new body" text1;

(* ===== TEXT 2: the whole-run third case on the joint trace, replacing
   excuse_mem_text.  An index j0 of a joint trace from the compiled entry
   state; the memory fact and the create size at every index below it; the
   memory fact failing at it, and the unpadded exemption at it (unclipped:
   the request index is the number of outcomes), whose walk predicate adds
   the create size or the oversize cause X.  X is the afternoon's pipeline-theorem cause: a stage-7
   reachable oversized create, over the stage chain, at any gas readings.
   The code-end bound is left to the guard layer (text 3).  Nothing about
   states past j0. *)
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

val text2 = close_tm (list_mk_conj [
  excuse_trace ``out.po_unit.cu_context`` ``vs_out:venom_state``,
  ``!n. terminates (run_context n unit.cu_context vs_in) ==>
        ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u``,
  ``!fuel. terminates (run_context fuel unit.cu_context vs_in) ==>
      terminates (run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
                    out.po_unit.cu_context vs_out)``]);
val () = print_text "2: whole-run third case (excuse_free_text with the trace text)" text2;

(* The whole-run texts the third case sits in, moved from the earlier
   scratch file (their only copy) with the trace text in place of
   excuse_mem_text. *)
val pipeline_hyps_text = ``
  o1_source_unit_ok unit /\
  unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  o1_initial_state_ok vs_out /\ vs_out.vs_fmp = vs_out.vs_initial_fmp /\
  code_layout_valid vs_out /\
  (vs_out.vs_call_ctx.cc_static ==>
     !fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
       ~MEM (Label "runtime_begin") inst.inst_operands) /\
  reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
  EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
  fixed_region_reserved lo unit.cu_context /\ dead_wf D /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out``;

val source_facts_text = ``
  raw_unit_memory_ok unit.cu_context vs_in /\
  ptr_discipline lo unit.cu_context vs_in /\
  taint_within D unit.cu_context vs_in /\
  mem_inv dload_offset_ok unit.cu_context vs_in /\
  mem_inv dload_headroom_ok unit.cu_context vs_in``;

val inv_or_static_text = ``
  o1_lowered_inv out.po_unit.cu_context vs_out \/
  (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
     mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
               lowered_mem_fact eom ctx fn inst s) out.po_unit.cu_context vs_out) /\
  !fuel. terminates (run_context fuel unit.cu_context vs_in) ==>
         ?u. run_context fuel unit.cu_context vs_in = Abort ExHalt_abort u``;

val dead_D = var_named (free_vars pipeline_hyps_text) "D";
val hyps_no_dead_text =
  list_mk_conj (List.filter (not o aconv ``dead_wf ^dead_D``) (strip_conj pipeline_hyps_text));
val () = if length (strip_conj hyps_no_dead_text) + 1 = length (strip_conj pipeline_hyps_text)
         then () else raise Fail "dead_wf D is not exactly one hypothesis";

val sim_fuel_text = ``
  ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context) D
    unit.cu_context out.po_unit.cu_context vs_in vs_out``;
val payload_text = ``
  !fuel post. run_context fuel unit.cu_context vs_in = Abort Revert_abort post ==>
    ?tpost. run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
              out.po_unit.cu_context vs_out = Abort Revert_abort tpost /\
            tpost.vs_returndata = post.vs_returndata``;
val plain_sim_text = ``ctx_sim D unit.cu_context out.po_unit.cu_context vs_in vs_out``;
val state_facts_text =
  list_mk_conj (List.filter (fn c => tmem ``vs_out:venom_state`` (free_vars c) andalso
                                     not (is_app_of ``fmp_variant_room`` c))
                            (strip_conj hyps_no_dead_text));
fun halt_line_free C vs = ``
  !n. terminates (run_context n ^C ^vs) ==>
    ?u. run_context n ^C ^vs = Abort ExHalt_abort u``;
val excuse_halt_free_text = halt_line_free ``unit.cu_context`` ``vs_in:venom_state``;
val excuse_trace_text = excuse_trace ``out.po_unit.cu_context`` ``vs_out:venom_state``;
val excuse_free_text = list_mk_conj [excuse_trace_text, excuse_halt_free_text,
  ``!fuel. terminates (run_context fuel unit.cu_context vs_in) ==>
      terminates (run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
                    out.po_unit.cu_context vs_out)``];
val excuse_free_kept_text = mk_conj (excuse_trace_text, excuse_halt_free_text);
fun three_cases_free payload =
  mk_disj (list_mk_conj (sim_fuel_text :: payload @ [inv_or_static_text]), excuse_free_text);
val pipeline_root_free_text = ``
  !lo rpolicy unit out vs_out fmp.
    o1_pipeline rpolicy unit = SOME out /\ ^hyps_no_dead_text ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      !D. dead_wf D ==> (^source_facts_text ==> ^(three_cases_free [payload_text]))``;
val pipeline_plain_free_text = ``
  !D lo rpolicy unit out vs_out fmp.
    o1_pipeline rpolicy unit = SOME out /\ ^pipeline_hyps_text ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      (^source_facts_text ==>
       ^(mk_disj (mk_conj (plain_sim_text, inv_or_static_text), excuse_free_kept_text)))``;
val stage_facts_root_free_text = ``
  run_venom_pipeline mem_ok calling_ok post_ok rpolicy o1_pipeline_spec unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit ==>
  o1_ctx_shape out.po_unit.cu_context /\
  entry_fn_first out.po_unit.cu_context /\
  !fmp vs_out. ^state_facts_text ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      !D. dead_wf D ==>
        (o1_pre_walk_inv D unit.cu_context vs_in /\
         fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
         ^(three_cases_free [payload_text]))``;
val merged_run_bounded_free_text = ``
  !lo rpolicy unit out cp fuel.
    o1_pipeline rpolicy unit = SOME out /\
    generate_context_plan out.po_unit.cu_context = SOME cp ==>
    ?fuel' M. !D vs_out fmp.
      ^pipeline_hyps_text /\
      vs_out.vs_initial_fmp = n2w cp.cp_initial_fmp /\
      (!vs_in. raw_variant fmp vs_in vs_out ==>
         ^source_facts_text /\
         terminates (run_context fuel unit.cu_context vs_in)) ==>
      venom_run_bounded fuel' M out.po_unit.cu_context vs_out \/
      ?vs_in. raw_variant fmp vs_in vs_out /\ ^excuse_free_text``;
val () = List.app (fn (l, t) => print_text ("2 in " ^ l) (close_tm t))
  [("ROOT pipeline theorem", pipeline_root_free_text),
   ("COROLLARY plain-named pipeline theorem", pipeline_plain_free_text),
   ("ROOT stage facts over the walk", stage_facts_root_free_text),
   ("merged bounded theorem", merged_run_bounded_free_text)];

(* ===== TEXT 4: text 2's memory part from text 3 at the number of
   outcomes, in a non-static frame, on a trace with a failing state. *)
val text4 = ``
  !C vs0 eom q0 evs qs q i stk PG G tn fn inst s oms om hs h.
    vs0.vs_requests = [] /\ ~vs0.vs_call_ctx.cc_static /\
    max_live_eom C = SOME eom /\
    ^(trace_mem_universal ``C:venom_context`` ``vs0:venom_state``
                          ``LENGTH vs0.vs_outcomes`` ``eom:num``) /\
    joint_trace vs0 C q0 evs qs q /\ i <= LENGTH evs /\
    EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
    request_cut (LENGTH vs0.vs_outcomes) s /\
    ~lowered_mem_fact eom C fn inst s ==>
    ?j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
      j0 <= i /\
      EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
      (!i' stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
         i' < j0 /\ EL i' (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
         lowered_mem_fact eom C fn1 inst1 s1) /\
      ?pad. create_halt_exempt (lowered_mem_fact eom C) fn0
              (s0 with vs_gas_readings := s0.vs_gas_readings ++ pad)``;
val () = print_text "4: whole-run memory part from the per-request conjunct" text4;

(* ===== TEXT 5: the pointwise cores of request_cut_trace_memory and
   request_cut_trace_guard_reloc.  The memory fact is taken at the one
   configuration, with the two side facts the trace endpoint gave; the
   static-prefix fact is not needed once the fact is given pointwise.
   The present lemmas follow with request_cut_trace_config. *)
val text5_memory = ``
  !ctx cplan vs0 eom fn1 inst1 s1.
    generate_context_plan ctx = SOME cplan /\
    EVERY wf_function ctx.ctx_functions /\
    vs0.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
    max_live_eom ctx = SOME eom /\
    raw_reachable vs0 ctx fn1 inst1 s1 /\
    ~in_revert_forward fn1 s1 /\ ~decode_read_at fn1 inst1 s1 /\
    lowered_mem_ok eom (w2n s1.vs_initial_fmp) ctx fn1 inst1 s1 ==>
    source_memory_reads_disjoint cplan inst1 s1 /\
    context_source_memory_writes_disjoint cplan inst1 s1``;
val text5_guard = ``
  !ctx cplan vs0 lo eom fn1 inst1 s1.
    generate_context_plan ctx = SOME cplan /\
    EVERY wf_function ctx.ctx_functions /\
    vs0.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
    (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
    max_live_eom ctx = SOME eom /\
    raw_reachable vs0 ctx fn1 inst1 s1 /\
    ~in_revert_forward fn1 s1 /\ ~decode_read_at fn1 inst1 s1 /\
    lowered_mem_ok eom (w2n s1.vs_initial_fmp) ctx fn1 inst1 s1 /\
    code_end_offset_ok (\c fn inst u. fn = fn1 /\ inst = inst1 /\ u = s1) ctx ==>
    focus_s7_symbolic_guard_own lo cplan fn1 inst1 s1``;
val () = print_text "5a: pointwise core of request_cut_trace_memory" text5_memory;
val () = print_text "5b: pointwise core of request_cut_trace_guard_reloc" text5_guard;

(* ===== TEXT 6 (D1): the replay's exit arm asks the data-section
   invariant for both finalisers. *)
fun is_dload_under_fin t =
  is_imp_only t andalso
  (let val a = fst (dest_imp t)
   in is_eq a andalso is_const (rhs a) andalso fst (dest_const (rhs a)) = "asm_opt_finalizer" end) andalso
  can (find_term (same_const ``inst_dload_in_section``)) (snd (dest_imp t));
val replay_old = concl focus_finalizer_selected_request_replay_own;
val replay_hunk_old = the_one "data-section antecedent" is_dload_under_fin replay_old;
val text6 = changed replay_old (map_matching is_dload_under_fin (snd o dest_imp) replay_old);
val () = print_text "6 old hunk (requestCutSelectedReplay exit arm)" (close_tm replay_hunk_old);
val () = print_text "6 new hunk: the data-section invariant without the fin = asm_opt_finalizer antecedent" (close_tm (snd (dest_imp replay_hunk_old)));
val () = print_text "6: focus_finalizer_selected_request_replay_own, the statement with the hunk applied, conclusion not yet restated" (close_tm text6);

(* ===== TEXT 7: the consumers that take the request clause's memory and
   code-end conjuncts, with them in the trace form.  At this base the
   identity lemma takes the memory conjunct alone; where it is the
   finaliser lemma's instance it takes the pair and the same substitution
   applies. *)
fun trace_consumer th =
  let val t = concl th
  in close_tm (changed t (map_matching is_cut_pair to_trace_form t)) end;
val () = List.app (fn (n, th) => print_text ("7: " ^ n) (trace_consumer th))
  [("codegen_request_cut_outcome_opt_own", codegen_request_cut_outcome_opt_own),
   ("codegen_request_cut_outcome", codegen_request_cut_outcome)];

(* ===== Top-side step: at each gas top, under its hypotheses, the
   exemption whose walk predicate has the size or the oversize cause gives
   the one with the size alone, pointwise in state and in a function of the
   output context. *)
local
  fun rename_tops t = subst [mk_var ("tops_v", ``:toplevel list``) |-> mk_var ("tops", ``:toplevel list``)] t
  val call_hyps = rename_tops ``
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    (own <=> fin = asm_opt_finalizer) /\
    supported_program tops_v /\ source_typing_ok tops_v am tx /\
    (?es0 g. call_state_rel tops_v (assemble prog') am tx es0 /\
             es = add_frame_gas g es0) /\
    lower_vyper_runtime_unit tops_v rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    vs = (if own then opt_entry_state_own prog prog' cplan es
          else opt_entry_state prog prog' cplan es) /\
    (!f vals. calldata_dispatch tops_v tx.calldata = SOME (f,vals) ==>
      (!obs. call_storage_ok am (tx with <|function_name := f; args := vals|>)
        (MAP SND (call_trace es)) obs) /\
      (!obs. ~gas_source_exempt tops_v (tx with <|function_name := f; args := vals|>)
        (call_external (SOME (MAP SND (call_trace es))) obs am
          (tx with <|function_name := f; args := vals|>))) /\
      LENGTH (call_trace es) < 2 ** 64)``
  val deploy_hyps = rename_tops ``
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    deploy_phases policy tops_v (assemble prog, runtime_bc)
      (rpolicy, dunit, dout, prog, cplan) /\
    deploy_source_ok tops_v am tx /\
    deploy_state_rel tops_v (assemble prog') am tx es /\
    vs = opt_deploy_entry_state_own prog prog' cplan tops_v es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    (!obs. deploy_storage_ok tops_v am tx (MAP SND (call_trace es)) obs) /\
    (!obs. ~deploy_gas_source_exempt tops_v
      (load_contract (SOME (MAP SND (call_trace es))) obs am tx [(NONE,tops_v)] []))``
  fun size_step C X = ``
    !eom fn s.
      MEM fn ^C.ctx_functions /\
      create_halt_exempt (\fn' i u. lowered_mem_fact eom ^C fn' i u /\
                                    (^X \/ inst_create_size_ok i u)) fn s ==>
      create_halt_exempt (\fn' i u. lowered_mem_fact eom ^C fn' i u /\
                                    inst_create_size_ok i u) fn s``
  val vs = ``vs:venom_state``
  val call_C = ``out.po_unit.cu_context``
  val deploy_C = ``dout.po_unit.cu_context``
  val deploy_X = subst [``unit:compilation_unit`` |-> ``dunit:compilation_unit``]
                       (oversize_cause deploy_C vs)
in
  val call_size_step_text =
    close_tm (mk_imp (call_hyps, size_step call_C (oversize_cause call_C vs)))
  val deploy_size_step_text =
    close_tm (mk_imp (deploy_hyps, size_step deploy_C deploy_X))
end;
val () = print_text "top-side step, call top (replaces call_site_mem_inv_size)" call_size_step_text;
val () = print_text "top-side step, deploy top (replaces deploy_site_mem_inv_size)" deploy_size_step_text;

(* ===== From the DFT witness's cause (dft_ctx_replay_gas_wave_witness,
   size form) at stage 7 to the pipeline's cause: the witness's readings
   serve as the pipeline cause's readings. *)
val witness_cause_to_pipeline_text = close_tm ``
  (?pre supply entry stage.
     run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
       (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
     stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
     (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
     (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
     (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
     stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\ stage 7 = C) /\
  (?f j w. raw_reachable (vs_out with vs_gas_readings := rds) C f j w /\
           MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j w) ==>
  ^(oversize_cause ``out.po_unit.cu_context`` ``vs_out:venom_state``)``;
val () = print_text "step from the DFT witness's cause to the pipeline's cause"
  witness_cause_to_pipeline_text;
