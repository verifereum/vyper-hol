Theory requestCutCreateHaltTexts
Ancestors
  requestCutSelectedReplay callGuardGasLinkProof requestCutReplayJoin
  requestCutCoveredInvariants requestCutReplaySuffix
  requestCutFrontierObservation requestCutAbortObservation[qualified]
  createHaltDefs createHaltRun dftGasAheadDefs venomCallOracleDefs
  decodeAbortDefs dftGasOracleDefs dftDefs staticAbortDefs unitMemInv
  o1PassContract gasFocusPrefixDriver e2eRequestCutDefs venomEffects venomExecSemantics
  venomInst venomState extCallOracle list words
  guardRequestCutOpt fnFrameSymbolicPrefix frameJointTrace
  guardRequestCutIdentity fnFrameRequestPrefixOpt fnFrameRequestPrefix
  requestCutFrontierGuards requestCutRetainedGuard o1ContractCfgNormJointCursors o1CreateSizeTransport createWindowExitRequest relation dftCreateHaltCore dftWaveStaticMemoryInv
  asmFrameCreateStep asmOptOwnReadTraceRecordingExit asmOwnReadTraceRecordingExit deployFrameReplay e2eDefs requestCutWindowGasTexts asmFrameSurplus e2eEntry callTrace requestCutGasCount
  linkedDeployEntry vyperTypeContract immSectionDead
  guardRequestCutAlignment callTrace loweringStateRelDefs vyperLoweringCorrect
  decodeReadSelectedOwn decodeReadFrame asmOwnProtectedTrace gasFocusPrefixDriver
  e2eGasSufficient
  contextStaticAbortRel o1ContractCfgNormJointCursors dftGasInvCrossingProbe
  fnBlockBodySteps codegenSymRel asmSymSem asmOptimizer asmSymBridge asmSymPc
  deepInstSim venomRunBounded codegenRequestPrefix jointRequestCut asmSem
  asmOptMergeJumpdests dftGasInvFlexibleTrace dftRunRel
  decodeReadProtected createSizeExit dftFinitePacket dftGasFromListTraceDefs
  o1PipelineCorrect dftWaveStaticGasContract dftContractGas
  asmOwnReadTrace asmOwnReadTraceClosure asmOwnReadTraceReplay asmOptOwnReadTrace
  staticAbortProtectedActualPrefix createHaltRunPin gasFocusStaticPrefixDriver

(* Draft statement texts for the request-cut chain under the CREATE effects
   row. Nothing here is a theorem: each text is checked to be a proposition
   and printed. The chain texts are the existing statements with named
   subterms replaced, so every other part stays as it is. *)

fun changed c c' = if aconv c c' then raise Fail "substitution left the text unchanged" else c';

(* Rewrites each subterm satisfying p, also under binders, unlike Term.subst. *)
fun map_matching p f t =
  if p t then f t
  else if is_comb t then mk_comb (map_matching p f (rator t), map_matching p f (rand t))
  else if is_abs t then
    let val (v, b) = dest_abs t in mk_abs (v, map_matching p f b) end
  else t;

fun print_text label t =
  (if type_of t = bool then () else raise Fail ("not a proposition: " ^ label);
   case List.find (fn v => List.exists (fn w => fst (dest_var w) = fst (dest_var v) andalso
                                                type_of w <> type_of v) (free_vars t))
                  (free_vars t) of
       SOME v => raise Fail (label ^ ": two free variables named " ^ fst (dest_var v))
     | NONE => ();
   print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n"));

fun cut_bound cut =
  case find_terms (fn x => is_comb x andalso is_const (rator (rator x) handle HOL_ERR _ => x)
                           andalso same_const (rator (rator x)) ``request_cut``) cut of
      [x] => rand (rator x)
    | _ => snd (numSyntax.dest_leq (hd (find_terms numSyntax.is_leq cut)));

(* The cut invariant's predicate gains the create-halt exemption, read on
   the state whose remaining outcomes are clipped to the cut. *)
fun is_cut_lam t =
  is_abs t andalso
  (let val (vs, body) = strip_abs t in
     length vs = 4 andalso is_imp_only body andalso
     can (find_term (same_const ``lowered_mem_ok``)) (snd (dest_imp body)) andalso
     can (find_term (same_const ``in_static_abort_prefix``)) (fst (dest_imp body))
   end);

(* The one padded exemption form: the state padded by pad, its remaining
   outcomes clipped to bound. Every padded text is built from it. *)
fun padded_exempt M f t bound pad = ``
  create_halt_exempt ^M ^f
    (^t with <|vs_gas_readings := ^t.vs_gas_readings ++ ^pad;
               vs_outcomes := TAKE (^bound - LENGTH ^t.vs_requests) ^t.vs_outcomes|>)``;

fun pad_named name = mk_var (name, type_of ``s.vs_gas_readings``);

fun some_pad M f t bound =
  let val pad = pad_named "pad"
  in mk_exists (pad, padded_exempt M f t bound pad) end;

fun exempt_lam lam =
  let
    val (vs, body) = strip_abs lam
    val (ctx, f, t) = (el 1 vs, el 2 vs, el 4 vs)
    val (cut, fact) = dest_imp body
    val eom = hd (snd (strip_comb fact))
    val body' =
      ``^cut ==> ^fact \/
          create_halt_exempt (lowered_mem_fact ^eom ^ctx) ^f
            (^t with vs_outcomes := TAKE (^(cut_bound cut) - LENGTH ^t.vs_requests) ^t.vs_outcomes)``
  in list_mk_abs (vs, body') end;

fun with_exemption c =
  case find_terms is_cut_lam c of
      [_] => changed c (map_matching is_cut_lam exempt_lam c)
    | lams => raise Fail ("cut predicates found: " ^ Int.toString (length lams));

(* The same predicate with the exemption holding under some pad; a
   predicate already carrying the unpadded exemption has it replaced. *)
fun exempt_lam_padded lam =
  let
    val (vs, body) = strip_abs lam
    val (ctx, f, t) = (el 1 vs, el 2 vs, el 4 vs)
    val (cut, rhs) = dest_imp body
    val fact = if is_disj rhs then fst (dest_disj rhs) else rhs
    val eom = hd (snd (strip_comb fact))
  in
    list_mk_abs (vs, mk_imp (cut, mk_disj (fact,
      some_pad ``lowered_mem_fact ^eom ^ctx`` f t (cut_bound cut))))
  end;

fun with_padded_exemption c =
  case find_terms is_cut_lam c of
      [] => raise Fail "no cut predicate"
    | lams =>
        (print ("cut predicates padded: " ^ Int.toString (length lams) ^ "\n");
         changed c (map_matching is_cut_lam exempt_lam_padded c));

(* The core's GAS-ahead premise, agreement where a reading is left
   (reserved_gas_agree_budget's first conjunct), at the event key of the
   scheduled stage's raw-to-event cover. *)
fun is_cover_exists t =
  is_exists t andalso
  (let val (vs, body) = strip_exists t
       val (c, args) = strip_comb body
   in length vs = 2 andalso same_const c ``ev_reachable`` andalso length args = 8 end);

fun is_cover t =
  is_forall t andalso length (fst (strip_forall t)) = 3 andalso
  (let val body = snd (strip_forall t) in
     is_imp_only body andalso is_cover_exists (snd (dest_imp body))
   end);

fun gas_ahead_cover cover =
  let
    val (xs, body) = strip_forall cover
    val (hyp, ex) = dest_imp body
    val (vs, ev) = strip_exists ex
    val args = snd (strip_comb ev)
    val (orc, vs0, p, d, f) = (el 1 args, el 2 args, el 4 args, el 5 args, el 6 args)
    val t = rand (el 8 args)
    val ev' = ``^ev /\ (~(^vs0).vs_call_ctx.cc_static ==>
      !bb' m.
        lookup_block (^t).vs_current_bb (^f).fn_blocks = SOME bb' /\
        (^t).vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
        (EL m bb'.bb_instructions).inst_opcode = GAS /\
        EVERY (\i. i.inst_opcode <> INVOKE)
          (TAKE (m - (^t).vs_inst_idx) (DROP (^t).vs_inst_idx bb'.bb_instructions)) /\
        LENGTH (FILTER (\i. i.inst_opcode = GAS)
          (TAKE (m - (^t).vs_inst_idx) (DROP (^t).vs_inst_idx bb'.bb_instructions))) <
          LENGTH (^t).vs_gas_readings ==>
        ^orc (^p,^d,(EL m bb'.bb_instructions).inst_id) =
        case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                     (TAKE (m - (^t).vs_inst_idx) (DROP (^t).vs_inst_idx bb'.bb_instructions))))
                  (^t).vs_gas_readings of
          [] => 0w
        | r :: _ => r)``
  in list_mk_forall (xs, mk_imp (hyp, list_mk_exists (vs, ev'))) end;

fun with_gas_ahead c =
  case find_terms is_cover c of
      [_] => changed c (map_matching is_cover gas_ahead_cover c)
    | covers => raise Fail ("covers found: " ^ Int.toString (length covers));

val dft_cfg_invariants_text =
  with_gas_ahead (with_exemption (concl request_cut_dft_cfg_invariants));
val covered_invariants_text =
  with_gas_ahead (with_exemption (concl request_cut_covered_invariants));
val recording_through_o1_text =
  with_gas_ahead (with_exemption (concl request_cut_recording_through_o1));
val selected_request_replay_text =
  with_exemption (concl focus_finalizer_selected_request_replay_own);

(* Signed and unchanged: what call_guard_gas_link_stmt would have to say for
   the exempting chain to reach it. *)
val signed_link_exempting =
  with_exemption (rhs (concl call_guard_gas_link_stmt_def));

(* The retained read: the input and scheduled runs differ by the creates the
   read crossed. A memory writer crosses no create. *)
val retained_hyps = ``
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C7 p d src inst u /\
  ev_reachable orc initial C8 p d dst inst t /\
  dst = dft_fn src /\ u.vs_current_bb = t.vs_current_bb /\
  inv_memory_observation inst.inst_opcode /\ inst.inst_opcode <> DRET``;

val retained_fields = ``
  (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op t) /\
  u.vs_initial_fmp = t.vs_initial_fmp /\
  ?extra.
    EVERY (\rq. rq.cr_kind = CreateCall \/ ?salt. rq.cr_kind = Create2Call salt) extra /\
    (Eff_MEMORY IN write_effects inst.inst_opcode ==> extra = []) /\
    ((u.vs_requests = t.vs_requests ++ extra /\
      u.vs_outcomes = DROP (LENGTH extra) t.vs_outcomes) \/
     (t.vs_requests = u.vs_requests ++ extra /\
      t.vs_outcomes = DROP (LENGTH extra) u.vs_outcomes))``;

val retained_observation_decode_text = ``
  ^retained_hyps ==>
  ^retained_fields /\
  (decodeAbortDefs$decode_read_at src inst u ==> decodeAbortDefs$decode_read_at dst inst t)``;

val retained_abort_observation_text = ``^retained_hyps ==> ^retained_fields``;

(* The frontier observation gains a third arm: the input run halts at an
   earlier create of the read's block. *)
val frontier_observation_text =
  let
    val (hyps, goal) = dest_imp (concl request_cut_frontier_observation)
    val halted = ``
      ~initial.vs_call_ctx.cc_static /\
      ?fn7 bb create s n ws.
        fn8 = dft_fn fn7 /\ s.vs_current_bb = t.vs_current_bb /\
        lookup_block s.vs_current_bb fn7.fn_blocks = SOME bb /\
        get_instruction bb (SUC s.vs_inst_idx + n) = SOME inst /\
        raw_reachable v7 C7 fn7 create (s with vs_gas_readings := ws) /\
        ev_reachable orc initial C7 p d fn7 create s /\
        MEM create.inst_opcode [CREATE; CREATE2] /\
        ev_step orc p d 0 C7 create s =
          Abort ExHalt_abort (halt_state (set_returndata [] s))``
  in mk_imp (hyps, mk_disj (goal, halted)) end;

(* The codegen consumer's per-configuration guard on the trace to the
   scheduled run's recording at k = LENGTH t.vs_requests, from the stage-9
   invariant in its exempting form. *)
val consumer_hyps = ``
  generate_context_plan ctx = SOME cplan /\
  EVERY wf_function ctx.ctx_functions /\
  vs0.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
  (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
  max_live_eom ctx = SOME eom /\
  mem_inv (\ctx fn inst u.
    (request_cut (LENGTH t.vs_requests) u /\ ~in_static_abort_prefix fn u) ==>
    lowered_mem_ok eom (w2n u.vs_initial_fmp) ctx fn inst u \/
    create_halt_exempt (lowered_mem_fact eom ctx) fn
      (u with vs_outcomes := TAKE (LENGTH t.vs_requests - LENGTH u.vs_requests) u.vs_outcomes))
    ctx vs0 /\
  code_end_offset_ok (\ctx fn inst u.
    raw_reachable vs0 ctx fn inst u /\
    request_cut (LENGTH t.vs_requests) u /\ ~in_static_abort_prefix fn u) ctx /\
  joint_trace vs0 ctx q0 evs qs
    (JointConfig stk PG G tn fn inst t oms om hs h) /\
  active_inst fn inst t /\
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  ~(t.vs_call_ctx.cc_static /\ MEM inst.inst_opcode [CREATE; CREATE2]) /\
  j <= LENGTH evs /\
  EL j (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1``;

val consumer_guard_goal = ``
  ^consumer_hyps ==>
  ~in_revert_forward fn1 s1 /\ focus_s7_symbolic_guard_own lo cplan fn1 inst1 s1``;

(* The codegen consumers through the window arm. Their conclusions stay as
   they are; the stage-9 invariant they take is in its exempting form, and
   the guard is asked only at configurations of the trace before the first
   one excused under outcomes clipped to the cut. *)
val consumer_opt_text = with_exemption (concl codegen_request_cut_outcome_opt_own);
val consumer_identity_text = with_exemption (concl codegen_request_cut_outcome_identity);

fun var_named t n =
  case List.find (fn v => fst (dest_var v) = n) (free_vars t) of
      SOME v => v
    | NONE => raise Fail ("no free variable " ^ n);

fun is_config_eq t =
  is_eq t andalso
  same_const (fst (strip_comb (lhs t))) ``EL`` andalso
  same_const (fst (strip_comb (rhs t))) ``JointConfig``;

fun config_parts eqn =
  let val args = snd (strip_comb (rhs eqn))
  in (rand (rator (lhs eqn)), el 5 args, el 7 args) end;

(* The code generation side's predicate: a decode read keeps its own arm,
   as in lowered_mem_ok. *)
fun codegen_pred cpl = ``
  \(fn:ir_function) i u. decode_read_at fn i u \/ source_memory_reads_disjoint ^cpl i u``;

(* The exemption is stated on the state padded by pad. *)
fun codegen_exempt cpl k fn0 s0 pad =
  padded_exempt (codegen_pred cpl) fn0 s0 ``LENGTH ^k.vs_requests`` pad;

(* No configuration at or before the one named by el is excused. *)
fun none_excused_upto cpl k el =
  let
    val (j, _, _) = config_parts el
    val olds = j :: snd (strip_comb (rhs el))
    val news = map (fn v => mk_var (fst (dest_var v) ^ "0", type_of v)) olds
    val el0 = Term.subst (ListPair.map (op |->) (olds, news)) el
    val (j0, fn0, s0) = config_parts el0
  in
    list_mk_forall (news, mk_imp (mk_conj (``^j0 <= ^j``, el0),
                                  mk_neg (mk_exists (pad_named "pad0",
                                    codegen_exempt cpl k fn0 s0 (pad_named "pad0")))))
  end;

fun is_guard_row t =
  is_forall t andalso length (fst (strip_forall t)) = 12 andalso
  is_imp_only (snd (strip_forall t)) andalso
  List.exists is_config_eq (strip_conj (fst (dest_imp (snd (strip_forall t)))));

fun first_excused_row cpl k row =
  let
    val (vs, body) = strip_forall row
    val (ant, c) = dest_imp body
    val el = valOf (List.find is_config_eq (strip_conj ant))
  in list_mk_forall (vs, mk_imp (mk_conj (ant, none_excused_upto cpl k el), c)) end;

fun with_first_excused cpl_name k_name th =
  let
    val (vs, body) = strip_forall (concl th)
    val (cpl, k) = (var_named body cpl_name, var_named body k_name)
  in
    case find_terms is_guard_row body of
        [_] => list_mk_forall (vs,
                 changed body (map_matching is_guard_row (first_excused_row cpl k) body))
      | rows => raise Fail ("guard rows found: " ^ Int.toString (length rows))
  end;

val alignment_opt_text = with_first_excused "cpl" "s" codegen_request_step_alignment_opt_own;
val alignment_identity_text = with_first_excused "cpl" "s" codegen_request_step_alignment;

(* The helpers give the guard only at configurations before the first
   excused one. *)
fun helper_text hyps goal cpl k =
  let val el = valOf (List.find is_config_eq (strip_conj hyps))
  in mk_imp (mk_conj (hyps, none_excused_upto cpl k el), goal) end;

val trace_guard_reloc_text =
  helper_text consumer_hyps
    ``~in_revert_forward fn1 s1 /\ focus_s7_symbolic_guard_own lo cplan fn1 inst1 s1``
    (var_named consumer_hyps "cplan") (var_named consumer_hyps "t");

val trace_memory_text =
  let val (hyps, goal) = dest_imp (with_exemption (concl request_cut_trace_memory))
  in helper_text hyps goal (var_named hyps "cplan") (var_named hyps "t") end;

(* The window arm: the trace has the guard before configuration j0, which is
   excused under the clip. The window is a run of the excused block in
   which a memory read the window's predicate does not cover may return any
   word and an assertion is passed over. *)
fun window_step M f bb = ``
  \a b. ?i u. get_instruction ^bb a.vs_inst_idx = SOME i /\
    ((MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
      (!e c. block_step ^bb a <> (Error e, c)) /\ b = next_inst a) \/
     (~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
      block_step ^bb a = (OK u, F) /\
      (b = u \/
       ?out w. Eff_MEMORY IN read_effects i.inst_opcode /\ ~^M ^f i a /\
               i.inst_outputs = [out] /\ b = update_var out w u)))``;

val window_hyps =
  let
    val (hyps, _) = dest_imp (concl codegen_request_source_window_own)
    val (cpl, k) = (var_named hyps "cpl", var_named hyps "s")
    fun before_j0 row =
      let
        val (vs, body) = strip_forall row
        val (ant, c) = dest_imp body
        val ant' = list_mk_conj (map (fn x =>
                     if numSyntax.is_leq x then ``^(fst (numSyntax.dest_leq x)) < (j0:num)`` else x) (strip_conj ant))
      in list_mk_forall (vs, mk_imp (ant', c)) end
    val hyps' = changed hyps (map_matching is_guard_row before_j0 hyps)
    val (es, q0, qs) = (var_named hyps "es", var_named hyps "q0", var_named hyps "qs")
    val excused = ``
      j0 <= LENGTH ^es /\
      EL j0 (^q0::^qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0``
    val el0 = List.last (strip_conj excused)
    val (_, fn0, s0) = config_parts el0
    val (prog, env, vs0, es0) =
      (var_named hyps "prog", var_named hyps "env", var_named hyps "vs0", var_named hyps "es0")
    val ready = ``
      !n a. sym_steps_own ^prog ^env ^vs0.vs_code n (sym_init (entry_asm_state ^vs0 ^es0)) = SymOK a /\
            a.sym_base.as_pc < LENGTH ^prog /\ EL a.sym_base.as_pc ^prog = AsmOp "GAS" ==>
            a.sym_base.as_gas_readings <> []``
  in
    list_mk_conj [hyps', ready, excused, codegen_exempt cpl k fn0 s0 (pad_named "pad")]
  end;

val window_common_text =
  let
    val (cpl, k, fn0, s0) =
      (var_named window_hyps "cpl", var_named window_hyps "s",
       var_named window_hyps "fn0", var_named window_hyps "s0")
    val M = codegen_pred cpl
    val clip = ``^s0 with <|vs_gas_readings := ^s0.vs_gas_readings ++ ^(pad_named "pad");
                  vs_outcomes := TAKE (LENGTH ^k.vs_requests - LENGTH ^s0.vs_requests) ^s0.vs_outcomes|>``
    val bb = mk_var ("bb", el 3 (fst (strip_fun (type_of ``create_halt_run``))))
  in ``
    ^window_hyps ==>
    ?n sk op ^bb b.
      sym_steps_own prog env vs0.vs_code n
        (sym_init (entry_asm_state vs0 es0)) = SymOK sk /\
      sk.sym_base.as_pc < LENGTH prog /\ EL sk.sym_base.as_pc prog = AsmOp op /\
      MEM op ["CREATE"; "CREATE2"] /\
      sk.sym_base.as_requests = ^k.vs_requests /\
      sk.sym_base.as_outcomes = ^k.vs_outcomes /\
      lookup_block ^s0.vs_current_bb ^fn0.fn_blocks = SOME ^bb /\
      create_halt_run ^M ^fn0 ^bb ^k.vs_inst_idx {} ^clip /\
      RTC ^(window_step M fn0 bb) ^clip b /\ b.vs_inst_idx = ^k.vs_inst_idx /\
      get_instruction ^bb ^k.vs_inst_idx = SOME inst /\
      !sk'. sym_step_own prog env vs0.vs_code (AsmOp op) sk = SymOK sk' ==>
        ?b'. step_inst fuel unit.cu_context inst (b with vs_outcomes := ^k.vs_outcomes) = OK b' /\
             sk'.sym_base.as_requests = b'.vs_requests``
  end;

val window_request_text =
  mk_imp (window_hyps, snd (dest_imp (concl codegen_request_source_window_own)));

(* On a window, the request the named create makes does not depend on the
   words the replaced reads return. *)
val independence_text =
  let
    val tys = fst (strip_fun (type_of ``create_halt_run``))
    val (M, fn0, bb) =
      (mk_var ("M", el 1 tys), mk_var ("fn", el 2 tys), mk_var ("bb", el 3 tys))
  in ``
    !^M ^fn0 ^bb j n s b c fuel ctx inst c'.
      EVERY inst_wf ^bb.bb_instructions /\
      create_halt_run ^M ^fn0 ^bb j {} (s with vs_outcomes := TAKE n s.vs_outcomes) /\
      RTC ^(window_step M fn0 bb) (s with vs_outcomes := TAKE n s.vs_outcomes) b /\
      b.vs_inst_idx = j /\
      RTC (\x y. block_step ^bb x = (OK y, F)) s c /\ c.vs_inst_idx = j /\
      get_instruction ^bb j = SOME inst /\
      step_inst fuel ctx inst c = OK c' ==>
      ?b'. step_inst fuel ctx inst (b with vs_outcomes := c.vs_outcomes) = OK b' /\
           b'.vs_requests = c'.vs_requests``
  end;

(* The frontier and retained guards: the scheduled read is excused under the
   clip, or the guard holds as before. The excused arm comes from the
   stage-9 invariant in its exempting form. *)
fun stage9_cut_inv base = with_padded_exemption ``
  mem_inv (\ctx fn inst t.
    (LENGTH t.vs_requests <= ^(var_named base "k") /\ ~in_static_abort_prefix fn t) ==>
    lowered_mem_ok ^(var_named base "eom") (w2n t.vs_initial_fmp) ctx fn inst t)
    ^(var_named base "C9") ^(var_named base "initial")``;

(* The padded exemption at the stage-9 stop, under the free pad the
   transport carries. *)
fun padded_exempt9 base =
  padded_exempt ``lowered_mem_fact ^(var_named base "eom") ^(var_named base "C9")``
    (var_named base "fn9") (var_named base "s9") (var_named base "k") (pad_named "pad");

fun excused9 base = ``
  ~in_static_abort_prefix ^(var_named base "fn9") ^(var_named base "s9") /\
  ^(padded_exempt9 base)``;

fun is_observation_premise t =
  is_imp_only t andalso
  can (find_term (same_const ``inv_memory_observation``)) (fst (dest_imp t)) andalso
  is_conj (snd (dest_imp t)) andalso is_disj (fst (dest_conj (snd (dest_imp t))));

val frontier_guards_text =
  let
    val base = concl request_cut_frontier_guards_reloc
    val (hyps, goal) = dest_imp base
    val halted = ``
      ~initial.vs_call_ctx.cc_static /\
      ?fn7 bb create s n ws.
        fn8 = dft_fn fn7 /\ s.vs_current_bb = s8.vs_current_bb /\
        lookup_block s.vs_current_bb fn7.fn_blocks = SOME bb /\
        get_instruction bb (SUC s.vs_inst_idx + n) = SOME inst8 /\
        raw_reachable v7 C7 fn7 create (s with vs_gas_readings := ws) /\
        ev_reachable orc initial C7 p d fn7 create s /\
        MEM create.inst_opcode [CREATE; CREATE2] /\
        ev_step orc p d 0 C7 create s =
          Abort ExHalt_abort (halt_state (set_returndata [] s))``
    fun add_arm t =
      let val (a, c) = dest_imp t
          val (arms, ev) = dest_conj c
      in mk_imp (a, mk_conj (mk_disj (arms, halted), ev)) end
    val hyps' = changed hyps (map_matching is_observation_premise add_arm hyps)
  in
    mk_imp (mk_conj (hyps', stage9_cut_inv base), mk_disj (goal, mk_exists (pad_named "pad", excused9 base)))
  end;

val retained_guard_text =
  let
    val base = concl request_cut_retained_memory_guard
    val (hyps, goal) = dest_imp base
  in
    mk_imp (mk_conj (hyps, stage9_cut_inv base), mk_disj (goal, mk_exists (pad_named "pad", excused9 base)))
  end;

(* Where the window arm has EVERY inst_wf for the excused block: from the
   codegen obligations, for a function of a reachable configuration. *)
val window_inst_wf_text =
  let
    val (fn0, s0) = (var_named window_hyps "fn0", var_named window_hyps "s0")
    val bb = mk_var ("bb", el 3 (fst (strip_fun (type_of ``create_halt_run``))))
  in ``
    ^window_hyps /\ lookup_block ^s0.vs_current_bb ^fn0.fn_blocks = SOME ^bb ==>
    EVERY inst_wf ^bb.bb_instructions``
  end;

(* The instance the two trace helpers need: from the chain's exemption at a
   configuration to the code generation one, through create_halt_run_mono.
   The ctx-wide EVERY inst_wf is a gained hypothesis. *)
val instance_hyps = ``
  ^consumer_hyps /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) ctx.ctx_functions``;

val mono_instance_text =
  let val (cplan, t) = (var_named consumer_hyps "cplan", var_named consumer_hyps "t")
  in ``
    ^instance_hyps /\
    create_halt_exempt (lowered_mem_fact eom ctx) fn1
      (s1 with <|vs_gas_readings := s1.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (LENGTH ^t.vs_requests - LENGTH s1.vs_requests) s1.vs_outcomes|>) ==>
    ^(codegen_exempt cplan t ``fn1:ir_function`` ``s1:venom_state`` (pad_named "pad"))``
  end;

(* create_halt_run_mono's implication at the instance, for the excused
   block of configuration j; the clipped state has s1's block and fmp. *)
val mono_premise_text =
  let
    val cplan = var_named consumer_hyps "cplan"
    val bb = mk_var ("bb", el 3 (fst (strip_fun (type_of ``create_halt_run``))))
  in ``
    ^instance_hyps /\ lookup_block s1.vs_current_bb fn1.fn_blocks = SOME ^bb ==>
    EVERY inst_wf ^bb.bb_instructions /\
    !i u. u.vs_current_bb = s1.vs_current_bb /\
          u.vs_initial_fmp = s1.vs_initial_fmp /\
          get_instruction ^bb u.vs_inst_idx = SOME i /\
          ~MEM i.inst_opcode [RETURNDATACOPY; REVERT] /\
          lowered_mem_fact eom ctx fn1 i u ==>
          decode_read_at fn1 i u \/ source_memory_reads_disjoint ^cplan i u``
  end;

(* The exemption the window arm consumes. *)
val window_exempt_text = List.last (strip_conj window_hyps);


(* ===== The endpoint ruling: a direct EVM recording disjunct ===== *)

val es_ty = fst (dom_rng (type_of ``call_requests``));

(* The recording conclusion read directly off the EVM frame es, as
   codegen_request_cut_outcome concludes it. *)
fun evm_recorded es D k s s' = ``
  ^k < LENGTH (call_requests ^es) /\
  request_agree_except ^D (EL ^k ^s'.vs_requests) (EL ^k (call_requests ^es)) /\
  ^s.vs_outcomes <> [] /\
  MEM (EL ^k (call_requests ^es), HD ^s.vs_outcomes) (call_trace ^es)``;

val target_names = ["fn'", "inst'", "t", "fuel'", "t'"];

fun mentions_any vs t = List.exists (fn v => free_in v t) vs;

(* ?fn' inst' t fuel' t'. <target witness>, every conjunct about the witness. *)
fun is_target_witness t =
  is_exists t andalso
  (let val (vs, body) = strip_exists t in
     map (fst o dest_var) vs = target_names andalso
     can (find_term (same_const ``request_agree_except``)) body andalso
     List.all (mentions_any vs) (strip_conj body)
   end);

fun direct_disjunct es t =
  let
    val (_, body) = strip_exists t
    val agree = valOf (List.find (fn c => same_const (fst (strip_comb c)) ``request_agree_except``)
                                 (strip_conj body))
    val (D, src) = case snd (strip_comb agree) of
                       [d, x, _] => (d, x) | _ => raise Fail "request_agree_except arity"
    val k = rand (rator src)
    val s' = rand (rand src)
    val outs = valOf (List.find (fn c => is_eq c andalso
                 can (find_term (same_const ``venom_state_vs_outcomes``)) c) (strip_conj body))
    val s = rand (rhs outs)
  in mk_disj (t, evm_recorded es D k s s') end;

(* ?fn inst s fuel s' fn' inst' t fuel' t'. A /\ B, with B the conjuncts
   about the target witness. *)
fun is_paired_witness t =
  is_exists t andalso
  (let val vs = fst (strip_exists t) in
     length vs = 10 andalso map (fst o dest_var) (List.drop (vs, 5)) = target_names
   end);

fun paired_disjunct es t =
  let
    val (vs, body) = strip_exists t
    val (src_vs, tgt_vs) = (List.take (vs, 5), List.drop (vs, 5))
    val (b, a) = List.partition (mentions_any tgt_vs) (strip_conj body)
    val tgt = list_mk_exists (tgt_vs, list_mk_conj b)
  in list_mk_exists (src_vs, mk_conj (list_mk_conj a, direct_disjunct es tgt)) end;

fun with_direct es c =
  let
    val c1 = map_matching is_target_witness (direct_disjunct es) c
    val c2 = map_matching is_paired_witness (paired_disjunct es) c1
  in changed c c2 end;

(* A1. The signed replay: its row gains the direct disjunct on es0. *)
val replay_direct_text =
  with_direct (var_named (concl focus_finalizer_selected_request_replay_own) "es0")
    selected_request_replay_text;

(* A1. The signed link: the row keeps its source witness and gains the
   direct disjunct on the call's frame es. *)
val signed_link_direct =
  let val (vs, body) = strip_forall signed_link_exempting
      val es = valOf (List.find (fn v => fst (dest_var v) = "es") vs)
  in list_mk_forall (vs, with_direct es body) end;

(* The two lemmas between them, on a frame es they now name. *)
val es_var = mk_var ("es", es_ty);

val guard_selected_direct_text =
  let val c = concl guard_selected_request_replay
  in with_direct es_var (changed c (map_matching is_cut_lam exempt_lam c)) end;

val guard_request_cut_pair_old = ``
  raw_safe_rq_upto D 0 k C vs /\
  (?fn inst s fuel s'.
     raw_reachable vs C fn inst s /\ inst.inst_opcode <> INVOKE /\
     LENGTH s.vs_requests = k /\ step_inst fuel C inst s = OK s' /\
     k < LENGTH s'.vs_requests /\ request_agree H addr rq (EL k s'.vs_requests) /\
     outcome = (if s.vs_outcomes = [] then failed_outcome rq else HD s.vs_outcomes)) /\
  (!fn inst s fuel s'.
     raw_safe_rq_upto D 0 k C vs /\
     raw_reachable vs C fn inst s /\ inst.inst_opcode <> INVOKE /\
     LENGTH s.vs_requests = k /\ step_inst fuel C inst s = OK s' /\
     k < LENGTH s'.vs_requests ==>
     (?fn' inst' t fuel' t'.
        raw_reachable vs0 C' fn' inst' t /\ inst'.inst_opcode <> INVOKE /\
        LENGTH t.vs_requests = k /\ step_inst fuel' C' inst' t = OK t' /\
        k < LENGTH t'.vs_requests /\
        request_agree_except D (EL k s'.vs_requests) (EL k t'.vs_requests) /\
        t.vs_outcomes = s.vs_outcomes) /\
     ctx_rq_upto D k C C' vs vs0 /\
     (?eom. max_live_eom C' = SOME eom /\
        mem_inv (\ctx fn inst t. (request_cut k t /\ ~in_static_abort_prefix fn t) ==>
          lowered_mem_ok eom (w2n t.vs_initial_fmp) ctx fn inst t) C' vs0) /\
     (fin = asm_opt_finalizer ==>
        code_end_offset_ok (\ctx fn inst t. raw_reachable vs0 ctx fn inst t /\
          request_cut k t /\ ~in_static_abort_prefix fn t) C')) ==>
  (?fn inst s fuel s' fn' inst' t fuel' t'.
     raw_reachable vs C fn inst s /\ inst.inst_opcode <> INVOKE /\
     LENGTH s.vs_requests = k /\ step_inst fuel C inst s = OK s' /\
     k < LENGTH s'.vs_requests /\ request_agree H addr rq (EL k s'.vs_requests) /\
     outcome = (if s.vs_outcomes = [] then failed_outcome rq else HD s.vs_outcomes) /\
     raw_reachable vs0 C' fn' inst' t /\ inst'.inst_opcode <> INVOKE /\
     LENGTH t.vs_requests = k /\ step_inst fuel' C' inst' t = OK t' /\
     k < LENGTH t'.vs_requests /\
     request_agree_except D (EL k s'.vs_requests) (EL k t'.vs_requests) /\
     t.vs_outcomes = s.vs_outcomes) /\
  ctx_rq_upto D k C C' vs vs0 /\
  (?eom. max_live_eom C' = SOME eom /\
     mem_inv (\ctx fn inst t. (request_cut k t /\ ~in_static_abort_prefix fn t) ==>
       lowered_mem_ok eom (w2n t.vs_initial_fmp) ctx fn inst t) C' vs0) /\
  (fin = asm_opt_finalizer ==>
     code_end_offset_ok (\ctx fn inst t. raw_reachable vs0 ctx fn inst t /\
       request_cut k t /\ ~in_static_abort_prefix fn t) C')``;

(* guard_request_cut_pair is local to its theory; its text is copied from
   callGuardGasLinkProofScript.sml and its exempting form is taken per
   mem_inv, of which it has two. *)
val guard_request_cut_pair_direct_text =
  let val c = map_matching is_cut_lam exempt_lam guard_request_cut_pair_old
  in with_direct es_var (changed guard_request_cut_pair_old c) end;

(* B. codegen_request_cut_outcome takes the exempting stage-9 invariant;
   its conclusion is the direct disjunct's text. *)
val codegen_outcome_text = with_exemption (concl codegen_request_cut_outcome);

(* B. guard_compiler_readings' new case: from the direct disjunct, the tail
   it already runs after codegen_request_cut_outcome (e2eOutcomesGuard
   lines 647-652) closes its goal. *)
val compiler_readings_case_text =
  let
    val D = mk_var ("D", fst (dom_rng (type_of ``request_agree_except``)))
    val (k, s, s') = (mk_var ("k", ``:num``), mk_var ("s", ``:venom_state``),
                      mk_var ("s'", ``:venom_state``))
  in ``
    ^(evm_recorded es_var D k s s') /\
    request_agree H tx.target rq (EL ^k ^s'.vs_requests) /\
    co = (if ^s.vs_outcomes = [] then failed_outcome rq else HD ^s.vs_outcomes) /\
    ^D = external_call_dead H tx (res,am',rqs) ==>
    ?rq'. MEM (rq',co) (call_trace ^es_var) /\ request_agree H tx.target rq rq'``
  end;

(* A1. The frontier and retained guards take the window evidence at their
   own stop configuration instead of the stage-9 invariant. *)
fun local_evidence9 base = ``
  ~in_static_abort_prefix ^(var_named base "fn9") ^(var_named base "s9") ==>
  lowered_mem_ok ^(var_named base "eom") (w2n ^(var_named base "s9").vs_initial_fmp)
    ^(var_named base "C9") ^(var_named base "fn9") ^(var_named base "inst9") ^(var_named base "s9") \/
  ^(padded_exempt9 base)``;

fun with_local_evidence text base =
  let val (hyps, goal) = dest_imp text
      val (old_hyps, inv) = dest_conj hyps
  in if aconv inv (stage9_cut_inv base) then mk_imp (mk_conj (old_hyps, local_evidence9 base), goal)
     else raise Fail "stage-9 invariant not found" end;

val frontier_guards_local_text =
  with_local_evidence frontier_guards_text (concl request_cut_frontier_guards_reloc);
val retained_guard_local_text =
  with_local_evidence retained_guard_text (concl request_cut_retained_memory_guard);

(* B. Its supplier: the core applied at the stage-8 stop, carried to stage 9
   across the CFG normalisation the joint cursors relate. *)
val local_evidence_supplier_text =
  let val base = concl request_cut_frontier_guards_reloc in ``
    ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C8 ^(var_named base "C9") /\
    o1_ctx_shape C8 /\ EVERY wf_ssa C8.ctx_functions /\
    cfg_norm_joint_cursors C8 ^(var_named base "C9") (schedules,current,saved)
      (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
      (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
    LENGTH s8.vs_requests <= k /\
    (~in_static_abort_prefix fn8 s8 ==>
     lowered_mem_fact eom C8 fn8 inst8 s8 \/
     create_halt_exempt (lowered_mem_fact eom C8) fn8
       (s8 with <|vs_gas_readings := s8.vs_gas_readings ++ pad;
                  vs_outcomes := TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes|>)) ==>
    ^(local_evidence9 base)``
  end;

(* A3: the protected read over the three read opcodes, the decode premise
   replaced by the opcode fact it was used for. *)
fun is_app_of c t = is_comb t andalso same_const c (fst (strip_comb t));
fun opcode_premise t =
  let val i = el 2 (snd (strip_comb t))
  in ``MEM (^i).inst_opcode [MLOAD; ILOAD; SHA3]`` end;
val read_opcode_text =
  changed (concl decodeReadSelectedOwnTheory.decode_read_selected_numeric_own)
    (map_matching (is_app_of ``decode_read_at``) opcode_premise
       (concl decodeReadSelectedOwnTheory.decode_read_selected_numeric_own));
val frame_advance_opcode_text =
  changed (concl decodeReadFrameTheory.decode_read_frame_advance_reloc)
    (map_matching (is_app_of ``decode_read_at``) opcode_premise
       (concl decodeReadFrameTheory.decode_read_frame_advance_reloc));

(* A3: the two exits after the read, under the halting-create window from
   the read. The recording exit reaches the CREATE/CREATE2 with the read's
   requests as a prefix of the assembly's. *)
val protected_read_recording_text =
  let
    val (hyp, c) = dest_imp read_opcode_text
    val (evs, body) = strip_exists c
    val smid = el 3 evs and off = el 4 evs and read_size = el 5 evs
    val [p, env, own, s, fnv, i] =
      map (var_named read_opcode_text) ["p", "env", "own", "s", "fn", "i"]
    val bbv = mk_var ("bb", optionSyntax.dest_option (snd (strip_fun (type_of ``lookup_block``))))
    val u = ``own_decode_read_result ^off ^read_size w ^smid``
    val exits =
      ``!w. asm_own_protected_exit ^p ^env ^own (^s).vs_requests ^u \/
            ?n' c. sym_steps_own ^p ^env ^own n' ^u = SymOK c /\
                   c.sym_base.as_pc < LENGTH ^p /\
                   MEM (EL c.sym_base.as_pc ^p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
                   isPREFIX (^s).vs_requests c.sym_base.as_requests``
    val window =
      ``~(^s).vs_call_ctx.cc_static /\ ~M ^fnv ^i ^s /\
        lookup_block (^s).vs_current_bb (^fnv).fn_blocks = SOME ^bbv /\
        create_halt_run M ^fnv ^bbv j {} ^s``
  in mk_imp (mk_conj (hyp, window), list_mk_exists (evs, mk_conj (body, exits))) end;

(* A2: a non-static abort case beside the static one in the exit part of both
   select-replay variants. It is the static case with the context non-static
   and the stage-9 memory invariant excusing a read in a halting-create window. *)
fun is_lowered_ok t = is_app_of ``lowered_mem_ok`` t andalso length (snd (strip_comb t)) = 6;
fun excuse_window t =
  let val [eom, _, ctx, fnv, _, s] = snd (strip_comb t)
  in mk_disj (t, ``create_halt_exempt (lowered_mem_fact ^eom ^ctx) ^fnv ^s``) end;
fun is_static_arm t =
  is_conj t andalso can (match_term ``x.vs_call_ctx.cc_static``) (fst (dest_conj t));
fun exit_abort c =
  let
    fun nonstatic_arm t =
      let val (static, rest) = dest_conj t
      in mk_conj (mk_neg static, map_matching is_lowered_ok excuse_window rest) end
    fun add_arm t =
      let val (a, s) = dest_disj t in list_mk_disj [a, s, nonstatic_arm s] end
  in changed c (map_matching (fn t => is_disj t andalso is_static_arm (snd (dest_disj t))) add_arm c) end;
val select_replay_abort_text = exit_abort (concl gasFocusPrefixDriverTheory.focus_finalizer_select_replay);
val select_replay_own_abort_text = exit_abort (concl gasFocusPrefixDriverTheory.focus_finalizer_select_replay_own);

(* The signed link's exit part: the abort alternative's memory invariant
   also excuses a read in a halting-create window. *)
fun is_static_excuse t =
  is_disj t andalso is_app_of ``in_static_abort_prefix`` (fst (dest_disj t)) andalso
  is_lowered_ok (snd (dest_disj t));
fun excuse_exit_window c =
  changed c (map_matching (fn t => is_static_arm t orelse is_static_excuse t)
    (fn t => if is_static_arm t then t
             else let val (a, b) = dest_disj t in mk_disj (a, excuse_window b) end) c);

(* The signed texts as round 6 drafts them: A1's direct disjunct and A2's
   non-static abort case. *)
val replay_round6_text = excuse_exit_window (exit_abort replay_direct_text);
val link_round6_text = excuse_exit_window signed_link_direct;

(* B, the exit-abort chain: the codegen abort obligations also excuse a read
   in a halting-create window under the code generation predicate. *)
val abort_obligations_text =
  let
    val d = rhs (snd (strip_forall (concl contextStaticAbortRelTheory.codegen_memory_obligations_abort_def)))
    val cp = var_named d "cp"
    fun is_read_ok t = is_disj t andalso is_app_of ``decode_read_at`` (fst (dest_disj t))
    fun excuse t =
      let val [fnv, _, s] = snd (strip_comb (fst (dest_disj t)))
      in mk_disj (t, ``create_halt_exempt ^(codegen_pred cp) ^fnv ^s``) end
  in changed d (map_matching is_read_ok excuse d) end;

val all_texts =
  [("request_cut_dft_cfg_invariants", dft_cfg_invariants_text),
   ("request_cut_covered_invariants", covered_invariants_text),
   ("request_cut_recording_through_o1", recording_through_o1_text),
   ("focus_finalizer_selected_request_replay_own", selected_request_replay_text),
   ("call_guard_gas_link_stmt, exempting form (not proposed)", signed_link_exempting),
   ("request_cut_frontier_observation", frontier_observation_text),
   ("request_cut_retained_observation_decode", retained_observation_decode_text),
   ("request_cut_retained_abort_observation", retained_abort_observation_text),
   ("codegen_request_cut_outcome_opt_own", consumer_opt_text),
   ("codegen_request_cut_outcome_identity", consumer_identity_text),
   ("codegen_request_step_alignment_opt_own", alignment_opt_text),
   ("codegen_request_step_alignment", alignment_identity_text),
   ("request_cut_trace_guard_reloc", trace_guard_reloc_text),
   ("request_cut_trace_memory", trace_memory_text),
   ("window arm, common part", window_common_text),
   ("window arm, matching request at the cut", window_request_text),
   ("create request independent of replaced reads", independence_text),
   ("request_cut_frontier_guards_reloc", frontier_guards_text),
   ("request_cut_retained_memory_guard", retained_guard_text),
   ("window arm: EVERY inst_wf for the excused block", window_inst_wf_text),
   ("monotonicity instance for the trace helpers", mono_instance_text),
   ("create_halt_run_mono's implication at the instance", mono_premise_text),
   ("exemption the window arm consumes", window_exempt_text)];

val () = List.app (uncurry print_text) all_texts;

(* Which texts hand the code generation predicate to create_halt_exempt or
   create_halt_run; the signed link must not be one of them. *)
fun sees_codegen_pred t =
  can (find_term (fn x => is_abs x andalso
                   can (find_term (same_const ``decode_read_at``)) x andalso
                   can (find_term (same_const ``source_memory_reads_disjoint``)) x)) t;

val () = List.app (fn (l, t) =>
  if sees_codegen_pred t then print ("SEES CODEGEN PREDICATE: " ^ l ^ "\n") else ()) all_texts;

val () = if sees_codegen_pred signed_link_exempting
         then raise Fail "the signed link sees the code generation predicate" else ();

(* No text keeps the unbounded GAS-ahead premise. *)
val unbounded_gas_ahead =
  List.filter (fn (_, t) => can (find_term (same_const ``gas_ahead_agree``)) t) all_texts;

val () = List.app (fn (l, _) => print ("NAMES gas_ahead_agree: " ^ l ^ "\n")) unbounded_gas_ahead;

val () = if null unbounded_gas_ahead then ()
         else raise Fail "a text keeps the unbounded GAS-ahead premise";

(* Round 6: each changed text, old then new. *)
val round6_pairs =
  [("focus_finalizer_selected_request_replay_own",
    concl focus_finalizer_selected_request_replay_own, replay_round6_text),
   ("call_guard_gas_link_stmt",
    rhs (snd (strip_forall (concl call_guard_gas_link_stmt_def))), link_round6_text),
   ("guard_selected_request_replay", concl guard_selected_request_replay, guard_selected_direct_text),
   ("guard_request_cut_pair", guard_request_cut_pair_old, guard_request_cut_pair_direct_text),
   ("request_cut_frontier_guards_reloc", frontier_guards_text, frontier_guards_local_text),
   ("request_cut_retained_memory_guard", retained_guard_text, retained_guard_local_text),
   ("focus_finalizer_select_replay",
    concl gasFocusPrefixDriverTheory.focus_finalizer_select_replay, select_replay_abort_text),
   ("focus_finalizer_select_replay_own",
    concl gasFocusPrefixDriverTheory.focus_finalizer_select_replay_own, select_replay_own_abort_text),
   ("decode_read_selected_numeric_own",
    concl decodeReadSelectedOwnTheory.decode_read_selected_numeric_own, read_opcode_text),
   ("decode_read_frame_advance_reloc",
    concl decodeReadFrameTheory.decode_read_frame_advance_reloc, frame_advance_opcode_text),
   ("codegen_memory_obligations_abort",
    rhs (snd (strip_forall (concl contextStaticAbortRelTheory.codegen_memory_obligations_abort_def))),
    abort_obligations_text)];

val round6_new =
  [("local window evidence supplier", local_evidence_supplier_text),
   ("protected read with its recording exit", protected_read_recording_text),
   ("codegen_request_cut_outcome, exempting form", codegen_outcome_text),
   ("guard_compiler_readings, direct case", compiler_readings_case_text)];

val () = List.app (fn (l, old, new) =>
  (print_text ("OLD " ^ l) old; print_text ("NEW " ^ l) new)) round6_pairs;
val () = List.app (uncurry print_text) round6_new;

val () = if sees_codegen_pred link_round6_text orelse sees_codegen_pred replay_round6_text
         then raise Fail "a signed text sees the code generation predicate" else ();
val () = if List.exists (fn (_, _, t) => can (find_term (same_const ``gas_ahead_agree``)) t) round6_pairs
            orelse List.exists (fn (_, t) => can (find_term (same_const ``gas_ahead_agree``)) t) round6_new
         then raise Fail "a round-6 text keeps the unbounded GAS-ahead premise" else ();

(* Round 7 (i): the stage-9 abort run in the non-static window case, the
   counterpart of focus_cfg_static_abort_run_for with the halting-create
   window at the stop configuration in place of the static prefix. *)
val window_abort_run_text = ``
  cfg_norm_joint_cursors C8 unit.cu_context (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  ~s8.vs_call_ctx.cc_static /\
  lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb /\
  create_halt_run (lowered_mem_fact eom C8) fn8 bb j {} s8 /\
  inv_memory_observation inst9.inst_opcode /\
  unit_shape_ok unit /\ codegen_ready unit.cu_context /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  raw_reachable vs0 unit.cu_context fn9 inst9 s9 /\
  (!fn i l. MEM fn unit.cu_context.ctx_functions /\ MEM i (fn_insts fn) /\
    i.inst_opcode <> PHI /\ MEM (Label l) (compute_operands i) ==>
    IS_SOME (FLOOKUP vs0.vs_labels l)) /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
    ~MEM (Label "runtime_begin") inst.inst_operands) ==>
  ?bound ab post. run_context bound unit.cu_context vs0 = Abort ab post /\
    s8.vs_requests <<= post.vs_requests``;
val () = print_text "focus_cfg_window_abort_run_for" window_abort_run_text;

(* Round 7 (iv), follow-up: the assembly walk stated by induction on
   create_halt_run itself. The motive keeps the exact Venom/assembly
   relation: at an excused read both sides take the same word w, so no
   "except at tv" slot is needed and tv is unused. Exits: a revert with empty
   returndata (failed ASSERT), a fault with empty returndata (failed
   ASSERT_UNREACHABLE), and arrival at instruction j related to a Venom
   state on which create_halt_run still holds. *)
val window_walk_motive_text = ``
  !tv s. create_halt_run M fn bb j tv s ==>
    !prefix_ops rest_ops ps cs ss.
      body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg
        cfg ch growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
        block_ops ps_dfs_after ps_after prefix_ops rest_ops s.vs_inst_idx ps pc0
        s cs ra pc_ret rest mem0 /\
      sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps cs ss ==>
      ?n. (?out. sym_steps_own prog env own n ss = SymRevert out /\
                 isPREFIX s.vs_requests out.sym_base.as_requests /\
                 out.sym_base.as_returndata = []) \/
          (?out. sym_steps_own prog env own n ss = SymFault out /\
                 isPREFIX s.vs_requests out.sym_base.as_requests /\
                 out.sym_base.as_returndata = []) \/
          (?c u tv' prefix_ops' rest_ops' ps' cs'.
             sym_steps_own prog env own n ss = SymOK c /\
             u.vs_inst_idx = j /\ create_halt_run M fn bb j tv' u /\
             body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r
               liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end bb
               ps_l h promised ps_dfs block_ops ps_dfs_after ps_after
               prefix_ops' rest_ops' j ps' pc0 u cs' ra pc_ret rest mem0 /\
             sym_frame_inv_own lo prog env own ctx cpl fn ret srest labs0 ps'
               cs' c /\
             isPREFIX s.vs_requests c.sym_base.as_requests)``;
val () = print_text "create_halt_window_walk_motive" window_walk_motive_text;

(* Round 7 (iv), NOT BUILT: a new definition is needed for the protected read
   in a halting-create window, so its text stops here for the plan session.
   A depth-indexed trace like asm_own_protected_trace, re-branching on !w at
   every later excused read, with three exits: a revert with empty
   returndata, a fault (a failed ASSERT_UNREACHABLE, or the halting create on
   empty outcomes), and arrival at the create that records request kc.
   Requests may grow through creates crossed on the way.

Definition asm_own_window_exit_def:
  asm_own_window_exit p env own rq kc s <=>
    (?n out. sym_steps_own p env own n s = SymRevert out /\
             isPREFIX rq out.sym_base.as_requests /\
             out.sym_base.as_returndata = []) \/
    (?n out. sym_steps_own p env own n s = SymFault out /\
             isPREFIX rq out.sym_base.as_requests) \/
    (?n c. sym_steps_own p env own n s = SymOK c /\
           c.sym_base.as_pc < LENGTH p /\
           MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
           isPREFIX rq c.sym_base.as_requests /\
           LENGTH c.sym_base.as_requests = kc)
End

Definition asm_own_window_trace_def:
  asm_own_window_trace p env own rq kc 0 s =
    asm_own_window_exit p env own rq kc s /\
  asm_own_window_trace p env own rq kc (SUC h) s =
    (asm_own_window_exit p env own rq kc s \/
     (?n a off read_size stk.
        sym_steps_own p env own n s = SymOK a /\
        a.sym_base.as_pc < LENGTH p /\
        EL a.sym_base.as_pc p = own_decode_read_opcode read_size /\
        a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
        isPREFIX rq a.sym_base.as_requests /\
        (!w. asm_own_window_trace p env own rq kc h
               (own_decode_read_result off read_size w a))))
End

   The redrafted protected read then concludes, beside the unchanged resume
   part, with kc = LENGTH s.vs_requests + LENGTH s.vs_outcomes on the
   window's (clipped) state s and h the number of excused reads in the
   window:
     !w. asm_own_window_trace p env own s.vs_requests
           (LENGTH s.vs_requests + LENGTH s.vs_outcomes) h
           (own_decode_read_result off read_size w smid)
*)

(* ===== Round 8: one general read trace, two instances =====
   No definition is made here. The general trace is the free variable
   asm_own_read_trace: its defining equations, the instance lemma, the window
   instance, the transport statements and the redrafted read are checked as
   terms. A definition would state the equations below with it as a constant. *)

(* The general definition: the exit is a predicate on the program and the step
   result, the condition at a read a predicate on the state. *)
val read_trace_def_text = ``
  (!Exit Cond p env own s.
     asm_own_read_trace Exit Cond p env own 0 s =
       ?n. Exit p (sym_steps_own p env own n s)) /\
  (!Exit Cond p env own h s.
     asm_own_read_trace Exit Cond p env own (SUC h) s =
       ((?n. Exit p (sym_steps_own p env own n s)) \/
        ?n a off read_size stk.
          sym_steps_own p env own n s = SymOK a /\
          a.sym_base.as_pc < LENGTH p /\
          EL a.sym_base.as_pc p = own_decode_read_opcode read_size /\
          a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
          Cond a /\
          !w. asm_own_read_trace Exit Cond p env own h
                (own_decode_read_result off read_size w a)))``;

fun protected_exit rq = ``\(p:asm_inst list) r. ?out. r = SymRevert out /\
  out.sym_base.as_requests = ^rq /\ out.sym_base.as_returndata = []``;
fun protected_cond rq = ``\a:sym_state. a.sym_base.as_requests = ^rq``;

(* The instance lemma: the protected trace keeps its text and is the general
   trace at the revert exit with exact requests and empty returndata. *)
val protected_instance_text = ``
  !p env own rq h s.
    asm_own_protected_trace p env own rq h s <=>
    asm_own_read_trace ^(protected_exit ``rq:call_request list``)
      ^(protected_cond ``rq:call_request list``) p env own h s``;

(* The window instance: a revert or a fault whose requests are a prefix of RQ,
   the requests at the halting create (a create that faults on static context,
   oversized initcode or empty outcomes is a fault here), or a CREATE/CREATE2
   with LENGTH RQ requests recorded whose step is OK and records request
   LENGTH RQ, the form guardRequestCutOpt's request-cut outcome reads.
   Nothing reads the requests at a read, so its condition is T. *)
fun window_exit rq = ``\p r.
  (?out. r = SymRevert out /\ isPREFIX out.sym_base.as_requests ^rq) \/
  (?out. r = SymFault out /\ isPREFIX out.sym_base.as_requests ^rq) \/
  (?c c'. r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
       MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
       LENGTH c.sym_base.as_requests = LENGTH ^rq /\
       sym_steps_own p env own 1 c = SymOK c' /\
       LENGTH ^rq < LENGTH c'.sym_base.as_requests)``;
val window_cond = ``\a:sym_state. T``;
val window_instance_text = ``
  !RQ p env own h s.
    asm_own_window_trace RQ p env own h s <=>
    asm_own_read_trace ^(window_exit ``RQ:call_request list``) ^window_cond
      p env own h s``;

(* Transport statements on the general form. *)
val read_trace_prepend_text = ``
  sym_steps_own p env own n s = SymOK t /\
  asm_own_read_trace Exit Cond p env own h t ==>
  asm_own_read_trace Exit Cond p env own h s``;

val read_trace_mono_text = ``
  asm_own_read_trace Exit Cond p env own h s /\ h <= h' ==>
  asm_own_read_trace Exit Cond p env own h' s``;

(* Condition four at a hand-off relation R: an exit at a state is an exit at
   every R-related state on the same opcode. *)
fun beta_norm t = rhs (concl (Conv.QCONV (DEPTH_CONV BETA_CONV) t));
fun exit_closed Exit R p q = beta_norm ``
  !a b. ^R a b /\ ^Exit ^p (SymOK a) /\ b.sym_base.as_pc < LENGTH ^q /\
        EL b.sym_base.as_pc ^q = EL a.sym_base.as_pc ^p ==> ^Exit ^q (SymOK b)``;

(* Closure of the two predicates between programs p and q, with Mark the
   opcodes at which a hand-off relation is supplied and fours the condition
   four clauses, one per hand-off relation. *)
fun closed_between Exit Cond Mark fours p q = beta_norm (list_mk_conj (
  [``!r. ^Exit ^p r ==> sym_terminal r \/ ?a. r = SymOK a``,
   ``!r r'. sym_terminal r /\ sym_result_rel r r' /\ ^Exit ^p r ==> ^Exit ^q r'``,
   ``!a. ^Exit ^p (SymOK a) ==>
         a.sym_base.as_pc < LENGTH ^p /\ ^Mark (EL a.sym_base.as_pc ^p)``] @ fours @
  [``!a b. a.sym_base.as_requests = b.sym_base.as_requests /\ ^Cond a ==> ^Cond b``]));
val Exit_v = ``Exit:asm_inst list -> sym_result -> bool`` and Cond_v = ``Cond:sym_state -> bool``;

(* The merge-jumpdests and finalizer transports hand off at two relations:
   equal up to the pc (the splices) and the label renaming. The mark is
   asm_own_protected_mark (MLOAD, MCOPY, SHA3, CREATE, CREATE2), a constant
   on the read-trace branch, so a free variable of its type here. *)
val pc_rel = ``\a b. b = sym_with_pc b.sym_base.as_pc a``;
fun closed_all_at Exit Cond =
  let val p = ``p:asm_inst list`` and q = ``q:asm_inst list``
  in ``!p q. ^(closed_between Exit Cond ``asm_own_protected_mark:asm_inst -> bool``
         [exit_closed Exit pc_rel p q, ``!x y. ^(exit_closed Exit ``rn_rel x y`` p q)``] p q)`` end;
val closed_all = closed_all_at Exit_v Cond_v;

val read_trace_handoffs_text = ``
  !p q env own R Exit Cond Mark.
    (!n u v. R u v ==>
      (!a. sym_steps_own p env own n u = SymOK a /\
           a.sym_base.as_pc < LENGTH p /\ Mark (EL a.sym_base.as_pc p) ==>
         ?m b. sym_steps_own q env own m v = SymOK b /\
               b.sym_base.as_pc < LENGTH q /\
               EL b.sym_base.as_pc q = EL a.sym_base.as_pc p /\ R a b) /\
      (sym_terminal (sym_steps_own p env own n u) ==>
         ?m. sym_result_rel (sym_steps_own p env own n u)
                            (sym_steps_own q env own m v))) /\
    (!a b. R a b ==> a.sym_base.as_requests = b.sym_base.as_requests) /\
    (!a b off read_size stk.
       R a b /\ a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
       a.sym_base.as_pc < LENGTH p /\ EL a.sym_base.as_pc p = own_decode_read_opcode read_size /\
       b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = own_decode_read_opcode read_size ==>
       ?rest. b.sym_stack = MAP Val (own_decode_read_args off read_size) ++ rest /\
         !w. R (own_decode_read_result off read_size w a)
               (own_decode_read_result off read_size w b)) /\
    (!read_size. Mark (own_decode_read_opcode read_size)) /\
    ^(closed_between Exit_v Cond_v ``Mark:asm_inst -> bool``
        [exit_closed Exit_v ``R:sym_state -> sym_state -> bool`` ``p:asm_inst list`` ``q:asm_inst list``]
        ``p:asm_inst list`` ``q:asm_inst list``) ==>
    !h u v. R u v /\ asm_own_read_trace Exit Cond p env own h u ==>
            asm_own_read_trace Exit Cond q env own h v``;

val read_trace_merge_jumpdests_text = ``
  !p. asm_static_wf p ==>
    asm_static_wf (FST (merge_jumpdests p)) /\
    !Exit Cond env own h start.
      ^closed_all /\
      asm_own_read_trace Exit Cond p env own h (sym_init start) ==>
      asm_own_read_trace Exit Cond (FST (merge_jumpdests p)) env own h (sym_init start)``;

val read_trace_finalizer_text = ``
  asm_opt_finalizer rp p = SOME q /\ asm_static_wf p /\ start.as_pc = 0 /\
  ^closed_all /\
  asm_own_read_trace Exit Cond p env own h (sym_init start) ==>
  asm_own_read_trace Exit Cond q env own h (sym_init start)``;

(* The replay: CExit is the concrete exit; the closure is that a symbolic exit
   at step n is a concrete exit at step n from every related start. *)
val read_trace_replay_text = ``
  !h ss. asm_static_wf q /\
    (!n ss b. Exit q (sym_steps_own q env own n ss) /\
       asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss ==>
       CExit (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b)) /\
    asm_own_read_trace Exit Cond q env own h ss ==>
    ?k. !b.
      asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss ==>
      ?n. n <= k /\
          CExit (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b)``;

(* The producer of h: a window walk never passes its create, so
   j - s.vs_inst_idx bounds the excused reads left, and the trace is monotone
   in h. *)
val halt_run_index_text = ``
  !tv s. create_halt_run M fn bb j tv s ==> s.vs_inst_idx <= j``;

(* The redrafted protected read: the opcode fact for the decode premise, the
   window from the read, and the window trace after it for every word. *)
val window_read_text =
  let
    val (hyp, c) = dest_imp read_opcode_text
    val (evs, body) = strip_exists c
    val smid = el 3 evs and off = el 4 evs and read_size = el 5 evs
    val [p, env, own, s, fnv, i] =
      map (var_named read_opcode_text) ["p", "env", "own", "s", "fn", "i"]
    val bbv = mk_var ("bb", optionSyntax.dest_option (snd (strip_fun (type_of ``lookup_block``))))
    val window =
      ``~(^s).vs_call_ctx.cc_static /\ ~M ^fnv ^i ^s /\
        lookup_block (^s).vs_current_bb (^fnv).fn_blocks = SOME ^bbv /\
        create_halt_run M ^fnv ^bbv j {} ^s``
    val trace =
      ``?RQ. isPREFIX (^s).vs_requests RQ /\
          !w. asm_own_read_trace ^(window_exit ``RQ:call_request list``) ^window_cond
                ^p ^env ^own (j - (^s).vs_inst_idx)
                (own_decode_read_result ^off ^read_size w ^smid)``
  in mk_imp (mk_conj (hyp, window), list_mk_exists (evs, mk_conj (body, trace))) end;

val round8_texts =
  [("asm_own_read_trace equations (definition text)", read_trace_def_text),
   ("asm_own_protected_trace instance", protected_instance_text),
   ("window instance (abbreviation text)", window_instance_text),
   ("asm_own_read_trace_prepend", read_trace_prepend_text),
   ("asm_own_read_trace_mono", read_trace_mono_text),
   ("asm_own_read_trace_if_handoffs", read_trace_handoffs_text),
   ("merge_jumpdests_own_read_trace_wf", read_trace_merge_jumpdests_text),
   ("asm_opt_finalizer_own_read_trace", read_trace_finalizer_text),
   ("asm_own_read_trace_replay_within", read_trace_replay_text),
   ("create_halt_run_index_le", halt_run_index_text),
   ("protected read with its window trace", window_read_text)];
val () = List.app (uncurry print_text) round8_texts;
val () = if is_const (fst (strip_comb ``sym_with_pc pc u``)) then ()
         else raise Fail "sym_with_pc is not a constant";

(* ===== Round 9 ===== *)

(* Item 1: the request agreement the window case of static_finish needs, with
   the input halt's and the stage-9 abort's requests split at s8. H2 is what
   focus_cfg_window_abort_run_for gives; H1 and H3 have no producer. *)
val window_request_agreement_text = ``
  run_context f C7 source = Abort ExHalt_abort source_post /\
  run_context bound C9 vs0 = Abort ab post /\
  (?X. source_post.vs_requests = s8.vs_requests ++ X /\                (* H1 *)
       ?Y. post.vs_requests = s8.vs_requests ++ Y /\                   (* H2 *)
           LENGTH Y <= LENGTH X /\                                     (* H3 *)
           LIST_REL (request_agree_except D) (TAKE (LENGTH Y) X) Y) ==>
  request_prefix_rel D source_post.vs_requests post.vs_requests``;

(* Item 2: create_halt_run reads the gas readings only through GAS steps and
   through M, so it transfers between two readings lists that agree on the
   window's positions. *)
val halt_run_gas_readings_text = ``
  (!fn inst s g. M fn inst (s with vs_gas_readings := g) <=> M fn inst s) /\
  (!i. i <= j - s.vs_inst_idx ==> oEL i g = oEL i s.vs_gas_readings) ==>
  (create_halt_run M fn bb j tv (s with vs_gas_readings := g) <=>
   create_halt_run M fn bb j tv s)``;

val round9_texts =
  [("window request agreement (static_finish counterpart)", window_request_agreement_text),
   ("create_halt_run_gas_readings", halt_run_gas_readings_text)];
val () = List.app (uncurry print_text) round9_texts;
val () = if List.all (fn t => is_const (fst (strip_comb t)))
                     [``oEL i l``, ``request_agree_except D r r'``, ``request_prefix_rel D l l'``]
         then () else raise Fail "a round-9 name is not a constant";

(* ===== Round 9 A, B, C ===== *)

(* A: the converse of prepared_creation_safe. An assembly create whose size
   word is within bound means the Venom create at the same point is not
   oversized. Not in the tree. *)
val prepared_creation_size_back_text = ``
  inst_wf inst /\ MEM inst.inst_opcode [CREATE; CREATE2] /\
  venom_asm_rel lo arranged vs mid /\
  arranged.ps_stack = stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack ++
    compute_operands inst /\
  EVERY (\op. op <> dead_stack_marker) (compute_operands inst) /\
  (!op. MEM op (compute_operands inst) ==> eval_operand op vs = operand_val vs lo op) /\
  w2n (EL 2 mid.as_stack) <= 2 * max_code_size ==>
  inst_create_size_ok inst vs``;

(* The window exit with the create's size word named: SZ is the size operand
   at j, untainted and so the same in every branch. *)
fun window_exit_sz rq sz = ``\p r.
  (?out. r = SymRevert out /\ isPREFIX out.sym_base.as_requests ^rq) \/
  (?out. r = SymFault out /\ isPREFIX out.sym_base.as_requests ^rq) \/
  (?c c' v off stk. r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
       MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
       c.sym_stack = Val v :: Val off :: Val ^sz :: stk /\
       LENGTH c.sym_base.as_requests = LENGTH ^rq /\
       sym_steps_own p env own 1 c = SymOK c' /\
       LENGTH ^rq < LENGTH c'.sym_base.as_requests)``;

(* C: the walk's predicate pinned at j to the requests RQ and the size SZ. *)
fun pinned_at M rq sz = ``\fn i st. ^M fn i st /\
  (st.vs_inst_idx = j ==>
     st.vs_requests = ^rq /\ eval_operand (EL 2 i.inst_operands) st = SOME ^sz)``;

val pin_supplier_text = ``
  create_halt_run M fn bb j tv s ==>
  ?RQ SZ. isPREFIX s.vs_requests RQ /\
    create_halt_run ^(pinned_at ``M:ir_function -> instruction -> venom_state -> bool``
                         ``RQ:call_request list`` ``SZ:bytes32``) fn bb j tv s``;

(* B: the read with the walk on the clipped copy and the codegen relation and
   the trace on the unclipped state s; the exit and the pin as above. *)
val window_read_clipped_text =
  let
    val (hyp, c) = dest_imp read_opcode_text
    val (evs, body) = strip_exists c
    val smid = el 3 evs and off = el 4 evs and read_size = el 5 evs
    val [p, env, own, s, fnv, i] =
      map (var_named read_opcode_text) ["p", "env", "own", "s", "fn", "i"]
    val bbv = mk_var ("bb", optionSyntax.dest_option (snd (strip_fun (type_of ``lookup_block``))))
    val clipped = ``^s with vs_outcomes := TAKE (k - LENGTH (^s).vs_requests) (^s).vs_outcomes``
    val window =
      ``~(^s).vs_call_ctx.cc_static /\ ~M ^fnv ^i ^s /\
        lookup_block (^s).vs_current_bb (^fnv).fn_blocks = SOME ^bbv /\
        create_halt_run M ^fnv ^bbv j {} ^clipped``
    val trace =
      ``?RQ SZ. isPREFIX (^s).vs_requests RQ /\
          create_halt_run ^(pinned_at ``M:ir_function -> instruction -> venom_state -> bool``
                              ``RQ:call_request list`` ``SZ:bytes32``) ^fnv ^bbv j {} ^clipped /\
          !w. asm_own_read_trace ^(window_exit_sz ``RQ:call_request list`` ``SZ:bytes32``)
                ^window_cond ^p ^env ^own (j - (^s).vs_inst_idx)
                (own_decode_read_result ^off ^read_size w ^smid)``
  in mk_imp (mk_conj (hyp, window), list_mk_exists (evs, mk_conj (body, trace))) end;

val round9abc_texts =
  [("prepared_creation_size_back", prepared_creation_size_back_text),
   ("create_halt_run_pin (supplier of RQ and SZ)", pin_supplier_text),
   ("protected read with its window trace, walk on the clipped copy", window_read_clipped_text)];
val () = List.app (uncurry print_text) round9abc_texts;
val () = if List.all (fn t => is_const (fst (strip_comb t)))
                     [``inst_create_size_ok i s``, ``venom_asm_rel lo ps vs st``,
                      ``stack_pop n l``, ``compute_operands i``]
         then () else raise Fail "a round-9 A name is not a constant";

(* ===== Round 9 after the ruling: agreement against RQ, the endpoint ===== *)

(* Item 1 against RQ. H1: the source abort; H2: the source state at the read
   on the source's own run; H3: RQ a prefix of its requests. *)
val window_request_agreement_rq_text = ``
  EVERY wf_function C7.ctx_functions /\
  run_context fuel C7 source = Abort ExHalt_abort src /\              (* H1 *)
  raw_reachable source C7 fn inst sS /\                               (* H2 *)
  isPREFIX RQ sS.vs_requests ==>                                      (* H3 *)
  request_prefix_rel D src.vs_requests RQ``;

(* The window exit on the concrete assembly run, the CExit of
   read_trace_replay_text at Exit := window_exit_sz RQ SZ. *)
fun cexit q rq sz = ``\r.
  (?out. r = AsmRevert out /\ isPREFIX out.as_requests ^rq) \/
  (?out. r = AsmFault out /\ isPREFIX out.as_requests ^rq) \/
  (?c c' v off stk. r = AsmOK c /\ c.as_pc < LENGTH ^q /\
     MEM (EL c.as_pc ^q) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
     c.as_stack = v :: off :: ^sz :: stk /\
     LENGTH c.as_requests = LENGTH ^rq /\
     asm_step (SND (compute_label_offsets ^q)) (build_offset_to_pc ^q) (EL c.as_pc ^q) c = AsmOK c' /\
     LENGTH ^rq < LENGTH c'.as_requests)``;

val RQv = ``RQ:call_request list`` and SZv = ``SZ:bytes32``;
val pinned8 = pinned_at ``lowered_mem_fact eom C'`` RQv SZv;
val walk8 = ``create_halt_run ^pinned8 fn' bb' j {}
                (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes)``;

(* The other worker's stop_size_predicate, copied from
   dftCreateEndpointTextsScript.sml at 22ac9d7e40. *)
val stop_size_predicate = ``
  create_halt_run (\fn i st. lowered_mem_fact eom C' fn i st /\
      (st.vs_inst_idx = j ==> st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb' j {} (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes) /\
  w2n SZ <= 2 * max_code_size /\
  k - LENGTH t.vs_requests < LENGTH t.vs_outcomes``;
val () = if aconv walk8 (fst (dest_conj stop_size_predicate)) then print "PIN ACONV: yes\n"
         else raise Fail "the pinned walk is not aconv the stop text's walk";

(* The endpoint's discharge: the read's conclusion (E1 pinned walk, E2 the
   trace replayed on the concrete run), the frame relation at the replay's
   start (E3), the EVM run recording request k = LENGTH RQ (E4), and the
   Venom states at the read and at the recording (E5, E6). *)
val endpoint_stop_size_text = ``
  ^walk8 /\ isPREFIX t.vs_requests RQ /\                                       (* E1 *)
  (?n. ^(cexit ``q:asm_inst list`` RQv SZv)
         (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b)) /\ (* E2 *)
  asm_frame_prog_ok q /\ asm_frame_rel q data es0 b es /\                      (* E3 *)
  LENGTH RQ = k /\ k < LENGTH (call_requests es0) /\                           (* E4 *)
  (!rq rqs. record_request rq rqs = rqs ++ [rq]) /\
  raw_reachable vs0 C' fn' inst t /\                                           (* E5 *)
  raw_reachable vs0 C9 fnc instc tc /\ LENGTH tc.vs_requests = k /\
  tc.vs_outcomes <> [] ==>                                                     (* E6 *)
  ^stop_size_predicate``;

val round9_ruled_texts =
  [("request agreement against RQ", window_request_agreement_rq_text),
   ("stop_size_predicate (other worker's text)", stop_size_predicate),
   ("endpoint discharge of stop_size_predicate", endpoint_stop_size_text)];
val () = List.app (uncurry print_text) round9_ruled_texts;

(* The endpoint's two pinned walks: E1 at stage 8 (the core's exemption,
   M := lowered_mem_fact eom C8) and the read's at stage 9 (the trace's RQ and
   SZ). Nothing equates their RQ and SZ across the cursor pair; pin_runs_agree
   is one block. Its cross-stage counterpart: *)
fun pinned_j M rq sz jv = ``\fn i st. ^M fn i st /\
  (st.vs_inst_idx = ^jv ==>
     st.vs_requests = ^rq /\ eval_operand (EL 2 i.inst_operands) st = SOME ^sz)``;
val pin_cross_stage_text = ``
  cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb8 /\
  lookup_block s9.vs_current_bb fn9.fn_blocks = SOME bb9 /\
  create_halt_run ^(pinned_j ``M8:ir_function -> instruction -> venom_state -> bool``
                      ``RQ8:call_request list`` ``SZ8:bytes32`` ``j8:num``) fn8 bb8 j8 {}
    (s8 with vs_outcomes := TAKE n s8.vs_outcomes) /\
  create_halt_run ^(pinned_j ``M9:ir_function -> instruction -> venom_state -> bool``
                      ``RQ9:call_request list`` ``SZ9:bytes32`` ``j9:num``) fn9 bb9 j9 {}
    (s9 with vs_outcomes := TAKE n s9.vs_outcomes) ==>
  RQ8 = RQ9 /\ SZ8 = SZ9``;
val () = print_text "pinned walks agree across the stage-8/9 cursor pair" pin_cross_stage_text;

(* The read redrafted on the plan session's pick: the walk pinned at free RQ
   and SZ is a hypothesis (supplied by create_halt_run_pin at stage 8 and the
   stage 8 to 9 transport); the conclusion is the resume part and the trace. *)
val window_read_pinned_text =
  let
    val (hyp, c) = dest_imp read_opcode_text
    val (evs, body) = strip_exists c
    val smid = el 3 evs and off = el 4 evs and read_size = el 5 evs
    val [p, env, own, s, fnv, i] =
      map (var_named read_opcode_text) ["p", "env", "own", "s", "fn", "i"]
    val bbv = mk_var ("bb", optionSyntax.dest_option (snd (strip_fun (type_of ``lookup_block``))))
    val Mv = ``M:ir_function -> instruction -> venom_state -> bool``
    val window =
      ``~(^s).vs_call_ctx.cc_static /\ ~M ^fnv ^i ^s /\
        lookup_block (^s).vs_current_bb (^fnv).fn_blocks = SOME ^bbv /\
        isPREFIX (^s).vs_requests RQ /\
        create_halt_run ^(pinned_at Mv RQv SZv) ^fnv ^bbv j {}
          (^s with vs_outcomes := TAKE (LENGTH RQ - LENGTH (^s).vs_requests) (^s).vs_outcomes)``
    val trace =
      ``!w. asm_own_read_trace ^(window_exit_sz RQv SZv) ^window_cond ^p ^env ^own
              (j - (^s).vs_inst_idx) (own_decode_read_result ^off ^read_size w ^smid)``
  in mk_imp (mk_conj (hyp, window), list_mk_exists (evs, mk_conj (body, trace))) end;
val () = print_text "protected read, pinned walk as hypothesis" window_read_pinned_text;
val () = if can (find_term (same_const ``create_halt_run``)) (snd (dest_imp window_read_pinned_text))
         then raise Fail "the read's conclusion still names a walk" else ();

(* ===== Round 11: condition four at the hand-off relations =====
   The two exits as instances of closed_all: what the merge-jumpdests and
   finalizer transports need of each. *)
val window_closed_text = closed_all_at (window_exit_sz RQv SZv) window_cond;
val protected_closed_text =
  closed_all_at (inst [alpha |-> ``:asm_inst list``] (protected_exit ``rq:call_request list``))
    (protected_cond ``rq:call_request list``);
val () = List.app (uncurry print_text)
  [("asm_own_read_trace_if_handoffs (condition four at R)", read_trace_handoffs_text),
   ("closed_all", closed_all),
   ("window exit closed (instance of closed_all)", window_closed_text),
   ("protected exit closed (instance of closed_all)", protected_closed_text)];
val () = if List.all (fn c => is_const (fst (strip_comb c))) [``rn_rel x y a b``, ``sym_with_pc pc u``]
         then () else raise Fail "rn_rel or sym_with_pc is not a constant";

(* ===== Round 12: the stop's requests against the halting create's =====
   Without k: no request producer swaps with the halting create (each reads
   all effects, which the create writes), so the producers run before the
   stop are a source-order prefix of those before the create. *)
val stop_requests_prefix_text = ``
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost)) /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (pre ++ x::(post ++ inst::srcpost)) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
  ALL_DISTINCT (pre ++ x::(post ++ inst::srcpost)) /\
  PERM (consumed ++ inst::later) (pre ++ x::(post ++ inst::srcpost)) /\
  ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C consumed s0 tOracle /\
  inv_ev_ftrace orc p d C pre s0 sX ==>
  isPREFIX tOracle.vs_requests sX.vs_requests``;
val () = print_text "stop requests prefix of the halting create's" stop_requests_prefix_text;
val () = if List.all (fn c => is_const (fst (strip_comb c)))
              [``inv_ev_ftrace orc p d C l s0 t``, ``dft_fn_rel fn fn'``]
         then () else raise Fail "inv_ev_ftrace or dft_fn_rel is not a constant";

(* ===== Round 16: the create window's gas bound =====
   The twin of decode_active_protected_suffix's gas half: at the codegen
   cut, the run from the first excused read to the halting create's exit
   stays within the decode budget, every step under the word ceiling, for
   every word each excused read returns.  The create's size bound rides in
   the window's memory fact, which create_halt_run checks at every create. *)
val create_window_gas_bound_text = ``
  body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
    fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
    ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
  create_halt_exempt
    (\fn i v. (decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v) /\
              inst_create_size_ok i v) fn u /\
  code_labels_agree p lo /\ asm_static_wf p /\
  (if allow_own then label_flow_own_ok unit.cu_context else label_flow_ok unit.cu_context) /\
  (~allow_own \/ target_code = own) /\
  sym_unit_static_ok unit /\ (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) ==>
  sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env target_code
    (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions)))
    (SUC (SUC (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))) *
          (LENGTH p + 8))) ss``;

(* The unit's halt line in the excuse case, cause named: an oversized
   create, or a create met with no outcome left. *)
val excuse_halt_line_text = ``
  !n. terminates (run_context n unit vraw) ==>
    ?u. run_context n unit vraw = Abort ExHalt_abort u /\
        (oversized_create_abort unit (Abort ExHalt_abort u) \/
         u.vs_outcomes = [] /\ ~u.vs_call_ctx.cc_static /\
         ?fn bb inst. MEM fn unit.ctx_functions /\
           lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
           get_instruction bb u.vs_inst_idx = SOME inst /\
           MEM inst.inst_opcode [CREATE; CREATE2])``;
val () = List.app (uncurry print_text)
  [("create window gas bound", create_window_gas_bound_text),
   ("excuse halt line, cause named", excuse_halt_line_text)];
val () = if List.all (fn c => is_const (fst (strip_comb c)))
              [``body_plan_inv_reloc rp unit cpl p ctx lo o2pc fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 u a ra pc_ret rest mem0``,
               ``sym_protected_within P p env own h k ss``,
               ``oversized_create_abort c r``, ``inst_create_size_ok i v``,
               ``create_halt_exempt M fn u``]
         then () else raise Fail "a named relation is not a constant";

(* ===== Round 17: focus-route gas agreement before the stop =====
   Under the reserved mask, at a trace state before the packet's stop where
   the memory fact fails, the oracle agrees with the readings left at every
   GAS ahead up to the first INVOKE: the first conjunct of
   reserved_gas_agree_budget, at the earlier state. *)
val focus_trace_gas_agree_text = ``
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk PG G tn fn inst s oms om hs h) raw_slots sites unused /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,in_state,h0,SOME (be,hbe),pos,OK s,F,NONE) /\
  keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
    (FST (SND (SND (SND (SND (THE (FLOOKUP acts [])))))))) /\
  wkeys = FILTER (\key. MEM key keys)
        (MAP (\i. (p,d,i.inst_id))
          (FILTER (\i. i.inst_opcode = GAS)
            (FST (SPLITP (\i. i.inst_opcode = INVOKE) (DROP pos ys))))) /\
  n = MIN (LENGTH wkeys) (LENGTH unused) /\
  resv = ZIP (TAKE n wkeys,TAKE n unused) /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
    (MAP (ALOOKUP (obs ++ resv)) keys) raw /\
  orc = (\key. case ALOOKUP (obs ++ ZIP (keys,raw)) key of
                 NONE => 0w | SOME w => w) /\
  ix < j /\
  EL ix (dftGasFromListTraceDefs$trace_blocks [] 0 N C8 root_tf root_entry) =
    ((p',d',inst'.inst_id),fn',inst',t) /\
  ~lowered_mem_fact eom C8 fn' inst' t ==>
  !bb' m.
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
    (EL m bb'.bb_instructions).inst_opcode = GAS /\
    EVERY (\i. i.inst_opcode <> INVOKE)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
    LENGTH (FILTER (\i. i.inst_opcode = GAS)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
      LENGTH t.vs_gas_readings ==>
    orc (p',d',(EL m bb'.bb_instructions).inst_id) =
    case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                 (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
              t.vs_gas_readings of
      [] => 0w
    | r :: _ => r``;
val () = print_text "focus trace gas agreement before the stop" focus_trace_gas_agree_text;
val () = if List.all (fn c => is_const (fst (strip_comb c)))
              [``dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry pk acts blocks calls ms_tab es_tab ks_tab rooted_eval p d q8 raw_slots sites unused``,
               ``lowered_mem_fact eom C fn inst t``,
               ``dftGasFromListTraceDefs$trace_blocks [] 0 N C f e``]
         then () else raise Fail "a named relation is not a constant";

(* ===== Round 19: the kept pipeline theorem and the merged bounded theorem =====
   One pipeline theorem with three cases: simulation with the lowered
   invariant, the static prefix as today (without ctx_abort_rq), and the
   halting-create excuse on the real state.  The static-only label
   hypothesis is asked only of a static frame. *)
(* The one excuse: the exempting invariant on the compiled run, and the
   source run's halt at a create, oversized or with no outcome left. *)
fun halt_line C vs = ``
  !n. terminates (run_context n ^C ^vs) ==>
    ?u. run_context n ^C ^vs = Abort ExHalt_abort u /\
        (oversized_create_abort ^C (Abort ExHalt_abort u) \/
         u.vs_outcomes = [] /\ ~u.vs_call_ctx.cc_static /\
         ?fn bb inst. MEM fn ^C.ctx_functions /\
           lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
           get_instruction bb u.vs_inst_idx = SOME inst /\
           MEM inst.inst_opcode [CREATE; CREATE2])``;

fun real_excuse C' vs' C vs = ``
  (?eom. max_live_eom ^C' = SOME eom /\
     mem_inv (\ctx fn inst s. create_halt_exempt (lowered_mem_fact eom ctx) fn s \/
                              lowered_mem_fact eom ctx fn inst s) ^C' ^vs') /\
  ^(halt_line C vs)``;

val pipeline_excuse_case_text =
  real_excuse ``out.po_unit.cu_context`` ``vs_out:venom_state`` ``unit.cu_context`` ``vs_in:venom_state``;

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

val kept_pipeline_correct_text = ``
  !D lo rpolicy unit out vs_out fmp.
    o1_pipeline rpolicy unit = SOME out /\ ^pipeline_hyps_text ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      (^source_facts_text ==>
       ctx_sim D unit.cu_context out.po_unit.cu_context vs_in vs_out /\
       (^inv_or_static_text) \/
       ^pipeline_excuse_case_text)``;

val merged_run_bounded_text = ``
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
      ?vs_in. raw_variant fmp vs_in vs_out /\ ^pipeline_excuse_case_text``;

val () = List.app (uncurry print_text)
  [("kept pipeline theorem, three cases", kept_pipeline_correct_text),
   ("merged bounded theorem", merged_run_bounded_text)];
val () = if List.all (fn c => is_const (fst (strip_comb c)))
              [``o1_pipeline rpolicy unit``, ``o1_lowered_inv C vs``,
               ``ctx_sim D C C' vs vs'``, ``venom_run_bounded f M C vs``,
               ``create_halt_exempt M fn s``, ``oversized_create_abort C r``,
               ``in_static_abort_prefix fn s``]
         then () else raise Fail "a named relation is not a constant";
val () = if null (free_vars kept_pipeline_correct_text) andalso
            null (free_vars merged_run_bounded_text)
         then () else raise Fail "a closed text has a free variable";

(* ===== Round 20: the same text for every stop kind =====
   The block entry is left open: at a stop in the pseudo segment after the
   PHIs (no body entry) the earlier states of the stop's visit are PARAM,
   FMP_PARAM or RETPC_PARAM entries, where the memory fact holds outright. *)
val focus_trace_gas_agree_any_stop_text = ``
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk PG G tn fn inst s oms om hs h) raw_slots sites unused /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,in_state,h0,body_entry,pos,OK s,F,NONE) /\
  keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
    (FST (SND (SND (SND (SND (THE (FLOOKUP acts [])))))))) /\
  wkeys = FILTER (\key. MEM key keys)
        (MAP (\i. (p,d,i.inst_id))
          (FILTER (\i. i.inst_opcode = GAS)
            (FST (SPLITP (\i. i.inst_opcode = INVOKE) (DROP pos ys))))) /\
  n = MIN (LENGTH wkeys) (LENGTH unused) /\
  resv = ZIP (TAKE n wkeys,TAKE n unused) /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
    (MAP (ALOOKUP (obs ++ resv)) keys) raw /\
  orc = (\key. case ALOOKUP (obs ++ ZIP (keys,raw)) key of
                 NONE => 0w | SOME w => w) /\
  ix < j /\
  EL ix (dftGasFromListTraceDefs$trace_blocks [] 0 N C8 root_tf root_entry) =
    ((p',d',inst'.inst_id),fn',inst',t) /\
  ~lowered_mem_fact eom C8 fn' inst' t ==>
  !bb' m.
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
    (EL m bb'.bb_instructions).inst_opcode = GAS /\
    EVERY (\i. i.inst_opcode <> INVOKE)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
    LENGTH (FILTER (\i. i.inst_opcode = GAS)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
      LENGTH t.vs_gas_readings ==>
    orc (p',d',(EL m bb'.bb_instructions).inst_id) =
    case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                 (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
              t.vs_gas_readings of
      [] => 0w
    | r :: _ => r``;
val () = print_text "focus trace gas agreement, any stop" focus_trace_gas_agree_any_stop_text;

(* ===== Round 22: the wave statement, the two routes side by side =====
   W (witness route): the lift hypothesis carries the full GAS-ahead
   agreement at the position it names, and the excuse is on the real state.
   F (focus route): the lift hypothesis carries the row's guarded premise at
   the position it names, and the excuse is on the padded state at a
   position whose premise holds. *)
val wave_base = concl dftWaveStaticGasContractTheory.dft_ctx_replay_gas_wave_static_abort;
val (wave_C, wave_C', wave_vs', wave_rds, wave_orc) =
  (var_named wave_base "C", var_named wave_base "C'", var_named wave_base "vs'",
   var_named wave_base "rds", var_named wave_base "orc");

fun is_lift t =
  is_forall t andalso length (fst (strip_forall t)) = 3 andalso
  (let val b = snd (strip_forall t) in
     is_imp_only b andalso is_app_of ``raw_reachable`` (fst (dest_imp b)) andalso
     is_exists (snd (dest_imp b)) end);

fun lift_with prem t =
  let val (vs, body) = strip_forall t
      val (a, c) = dest_imp body
      val (pd, e) = strip_exists c
  in list_mk_forall (vs, mk_imp (a, list_mk_exists (pd, mk_conj (e, prem vs pd)))) end;

fun full_prem [fnv, _, tv] [pv, dv] = ``gas_ahead_agree ^wave_orc ^pv ^dv ^fnv ^tv``;
fun guarded_prem [fnv, instv, tv] [pv, dv] = ``
  !eom. max_live_eom ^wave_C' = SOME eom /\ ~lowered_mem_fact eom ^wave_C' ^fnv ^instv ^tv ==>
  !bb' m.
    lookup_block ^tv.vs_current_bb ^fnv.fn_blocks = SOME bb' /\
    ^tv.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
    (EL m bb'.bb_instructions).inst_opcode = GAS /\
    EVERY (\i. i.inst_opcode <> INVOKE)
      (TAKE (m - ^tv.vs_inst_idx) (DROP ^tv.vs_inst_idx bb'.bb_instructions)) /\
    LENGTH (FILTER (\i. i.inst_opcode = GAS)
      (TAKE (m - ^tv.vs_inst_idx) (DROP ^tv.vs_inst_idx bb'.bb_instructions))) <
      LENGTH ^tv.vs_gas_readings ==>
    ^wave_orc (^pv,^dv,(EL m bb'.bb_instructions).inst_id) =
    case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                 (TAKE (m - ^tv.vs_inst_idx) (DROP ^tv.vs_inst_idx bb'.bb_instructions))))
              ^tv.vs_gas_readings of
      [] => 0w
    | r :: _ => r``;

val wave_src = ``^wave_vs' with vs_gas_readings := ^wave_rds``;
val wave_halt_line = halt_line wave_C wave_src;
val wave_excuse_real = real_excuse wave_C' wave_vs' wave_C wave_src;

fun is_inv_case t =
  is_imp_only t andalso is_app_of ``o1_lowered_inv`` (fst (dest_imp t)) andalso
  is_disj (snd (dest_imp t));

fun wave_text prem excuse =
  let val (hyps, concl') = dest_imp wave_base
      val hyps' = changed hyps (map_matching is_lift (lift_with prem) hyps)
      val concl'' = changed concl'
        (map_matching is_inv_case
          (fn t => let val (a, c) = dest_imp t in mk_imp (a, mk_disj (c, excuse)) end) concl')
  in mk_imp (hyps', concl'') end;

val wave_witness_text = wave_text full_prem wave_excuse_real;
val () = print_text "wave statement, witness route" wave_witness_text;

(* ===== Round 23: the chain invariants with ?pad inside the predicate ===== *)
val dft_cfg_invariants_padded_text =
  with_gas_ahead (with_padded_exemption (concl request_cut_dft_cfg_invariants));
val covered_invariants_padded_text =
  with_gas_ahead (with_padded_exemption (concl request_cut_covered_invariants));
val recording_through_o1_padded_text =
  with_gas_ahead (with_padded_exemption (concl request_cut_recording_through_o1));
val trace_memory_padded_text =
  let val (hyps, goal) = dest_imp (with_padded_exemption (concl request_cut_trace_memory))
  in helper_text hyps goal (var_named hyps "cplan") (var_named hyps "t") end;

val consumer_hyps_padded = with_padded_exemption consumer_hyps;

val trace_guard_reloc_padded_text =
  helper_text consumer_hyps_padded
    ``~in_revert_forward fn1 s1 /\ focus_s7_symbolic_guard_own lo cplan fn1 inst1 s1``
    (var_named consumer_hyps_padded "cplan") (var_named consumer_hyps_padded "t");

val () = List.app (uncurry print_text)
  [("PADDED request_cut_dft_cfg_invariants", dft_cfg_invariants_padded_text),
   ("PADDED request_cut_covered_invariants", covered_invariants_padded_text),
   ("PADDED request_cut_recording_through_o1", recording_through_o1_padded_text),
   ("PADDED request_cut_trace_memory", trace_memory_padded_text),
   ("PADDED consumer hypotheses", consumer_hyps_padded),
   ("PADDED request_cut_trace_guard_reloc", trace_guard_reloc_padded_text)];

(* ===== Round 24: the deploy producer without its memory conjunct =====
   The deploy's only reader of the conjunct reasons about the real run, so
   the conjunct is dropped and that reader takes the pipeline theorem. *)
fun drop_conjunct target c =
  case find_terms (fn t => is_conj t andalso aconv (snd (dest_conj t)) target) c of
      [_] => changed c (map_matching (fn t => is_conj t andalso aconv (snd (dest_conj t)) target)
                                     (fst o dest_conj) c)
    | cs => raise Fail ("conjunctions ending in the target: " ^ Int.toString (length cs));

val producer_exit_dropped_text =
  let val c = concl focus_producer_finalizer_own_exit
  in drop_conjunct (var_named c "vs0" |> (fn vs0 =>
       ``o1_lowered_inv ^(var_named c "out").po_unit.cu_context ^vs0``)) c
  end;

val () = print_text "focus_producer_finalizer_own_exit, memory conjunct dropped"
  producer_exit_dropped_text;

(* ===== Round 24: the wave statement both routes are corollaries of =====
   The lift carries the guarded premise; the excuse holds at every position
   meeting the replay and that premise, so at the one the lift names. *)
val wave_shared_text =
  let
    val ctxv = mk_var ("ctx", type_of wave_C')
    val ev = ``ev_reachable ^wave_orc ^wave_vs' ^ctxv p d fn inst
                 (s with vs_gas_readings := ^wave_vs'.vs_gas_readings)``
    val [pv, dv, fnv, instv, sv] = map (var_named ev) ["p", "d", "fn", "inst", "s"]
    val at_pd = ``
      ^ev /\ ^(guarded_prem [fnv, instv, sv] [pv, dv]) ==>
      ?bb. lookup_block ^sv.vs_current_bb ^fnv.fn_blocks = SOME bb /\
           create_halt_exempt (lowered_mem_fact eom ^ctxv) ^fnv
             (^sv with vs_gas_readings := ^sv.vs_gas_readings ++ gas_pad ^wave_orc ^pv ^dv bb ^sv)``
    val pred = list_mk_abs ([ctxv, fnv, instv, sv],
      mk_disj (``lowered_mem_fact eom ^ctxv ^fnv ^instv ^sv``, list_mk_forall ([pv, dv], at_pd)))
    val excuse = ``
      (?eom. max_live_eom ^wave_C' = SOME eom /\ mem_inv ^pred ^wave_C' ^wave_vs') /\
      ^wave_halt_line``
  in wave_text guarded_prem excuse end;

val () = print_text "wave statement, shared body" wave_shared_text;

(* ===== Round 24: the DFT gas-oracle lemma with the excuse case, W form =====
   Only its lowered-invariant step needs the case; the excuse is on the real
   state, as the witness route's wave text. *)
val sim_gas_oracle_excuse_text =
  let
    val c = concl dftContractGasTheory.dft_ctx_sim_gas_oracle
    val (C, C', vs') = (var_named c "C", var_named c "C'", var_named c "vs'")
    val vs = mk_var ("vs", type_of vs')
    fun is_step t =
      is_imp_only t andalso is_app_of ``o1_lowered_inv`` (fst (dest_imp t)) andalso
      is_app_of ``o1_lowered_inv`` (snd (dest_imp t))
    val excuse = real_excuse C' vs' C vs
  in
    changed c (map_matching is_step
      (fn t => let val (a, b) = dest_imp t in mk_imp (a, mk_disj (b, excuse)) end) c)
  end;

val () = print_text "dft_ctx_sim_gas_oracle, excuse case (W form)" sim_gas_oracle_excuse_text;

(* ===== Round 25: the pipeline roots, all-dead shape, three cases =====
   Hypotheses are the kept theorem's without dead_wf D; neither the static
   case nor the excuse names D, so the plain-named theorem is the root with
   the quantifiers swapped and the payload line projected away. *)
val dead_D = var_named pipeline_hyps_text "D";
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
fun three_cases payload =
  mk_disj (list_mk_conj (sim_fuel_text :: payload @ [inv_or_static_text]), pipeline_excuse_case_text);

(* Correct level: the root, and the plain-named theorem as its corollary. *)
val pipeline_root_text = ``
  !lo rpolicy unit out vs_out fmp.
    o1_pipeline rpolicy unit = SOME out /\ ^hyps_no_dead_text ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      !D. dead_wf D ==> (^source_facts_text ==> ^(three_cases [payload_text]))``;
val plain_sim_text = ``ctx_sim D unit.cu_context out.po_unit.cu_context vs_in vs_out``;
val pipeline_plain_text = ``
  !D lo rpolicy unit out vs_out fmp.
    o1_pipeline rpolicy unit = SOME out /\ ^pipeline_hyps_text ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      (^source_facts_text ==>
       ^(mk_disj (mk_conj (plain_sim_text, inv_or_static_text), pipeline_excuse_case_text)))``;
val () = if aconv pipeline_plain_text kept_pipeline_correct_text then ()
         else raise Fail "corollary is not the kept theorem";
val () =
  let val th = SPEC_ALL o1PassContractTheory.ctx_sim_fuel_imp_ctx_sim
      val (a, c) = dest_imp (concl th)
  in if aconv (subst (fst (match_term a sim_fuel_text)) c) plain_sim_text then ()
     else raise Fail "ctx_sim_fuel_imp_ctx_sim does not bridge" end;

(* Compose level: the stage-facts root over the walk, same cases. *)
val state_facts_text =
  list_mk_conj (List.filter (fn c => tmem ``vs_out:venom_state`` (free_vars c) andalso
                                     not (is_app_of ``fmp_variant_room`` c))
                            (strip_conj hyps_no_dead_text));
val stage_facts_root_text = ``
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
         ^(three_cases [payload_text]))``;

val () = if List.exists (fn t => tmem dead_D (free_vars t))
              [inv_or_static_text, pipeline_excuse_case_text]
         then raise Fail "a case names D" else ();
val () = if List.all (null o free_vars)
              [pipeline_root_text, pipeline_plain_text]
         then () else raise Fail "a closed root has a free variable";
val () = List.app (uncurry print_text)
  [("ROOT pipeline theorem, all-dead, three cases", pipeline_root_text),
   ("COROLLARY plain-named pipeline theorem (kept text): swap, projection, ctx_sim_fuel_imp_ctx_sim", pipeline_plain_text),
   ("ROOT stage facts over the walk, three cases", stage_facts_root_text),
   ("state facts", state_facts_text)];

(* ===== Round 25: ?pad below the recording replay, same builder ===== *)
val selected_request_replay_padded_text =
  with_direct (var_named (concl focus_finalizer_selected_request_replay_own) "es0")
    (with_padded_exemption (concl focus_finalizer_selected_request_replay_own));
val guard_selected_padded_text =
  with_direct es_var (with_padded_exemption (concl guard_selected_request_replay));
val consumer_opt_padded_text = with_padded_exemption (concl codegen_request_cut_outcome_opt_own);
val consumer_identity_padded_text = with_padded_exemption (concl codegen_request_cut_outcome_identity);
val codegen_outcome_padded_text = with_padded_exemption (concl codegen_request_cut_outcome);
val () = List.app (uncurry print_text)
  [("PADDED focus_finalizer_selected_request_replay_own (SIGNED)", selected_request_replay_padded_text),
   ("PADDED guard_selected_request_replay", guard_selected_padded_text),
   ("PADDED codegen_request_cut_outcome_opt_own", consumer_opt_padded_text),
   ("PADDED codegen_request_cut_outcome_identity", consumer_identity_padded_text),
   ("PADDED codegen_request_cut_outcome (SIGNED)", codegen_outcome_padded_text)];

(* ===== Round 25: the wave, shared statement gets the proof ===== *)
val () = List.app (uncurry print_text)
  [("WAVE PROOF TARGET: shared statement", wave_shared_text),
   ("WAVE COROLLARY W: full agreement in the lift, excuse on the real state", wave_witness_text)];

(* Round 26: the two signed texts as they stand, for the packet's hunks. *)
val () = List.app (uncurry print_text)
  [("SIGNED AS IS focus_finalizer_selected_request_replay_own", concl focus_finalizer_selected_request_replay_own),
   ("SIGNED AS IS codegen_request_cut_outcome", concl codegen_request_cut_outcome)];

(* ===== Round 27: the ruled window form (plan ruling 2026-12-18, brief 6) =====
   The window exit with the recording create carrying the pre-create count,
   the remaining gas readings and the requests after the create. *)
val RD_v = mk_var ("RD", type_of ``(c:sym_state).sym_base.as_gas_readings``);
fun window_exit_rec rq sz nrq rd = ``\p r.
  (?out. r = SymRevert out /\ isPREFIX out.sym_base.as_requests ^rq) \/
  (?out. r = SymFault out /\ isPREFIX out.sym_base.as_requests ^rq) \/
  (?c c' v off stk. r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
       MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
       c.sym_stack = Val v :: Val off :: Val ^sz :: stk /\
       LENGTH c.sym_base.as_requests = LENGTH ^rq /\
       c.sym_base.as_gas_readings = ^rd /\
       sym_steps_own p env own 1 c = SymOK c' /\
       c'.sym_base.as_requests = ^rq ++ [^nrq])``;
val window_exit_rec_text =
  window_exit_rec ``RQ:call_request list`` ``SZ:bytes32`` ``rq:call_request`` RD_v;

(* (a) A replayed installed-code window, with a request still pending in the
   frame and the window's terminal request count at most k, takes its
   recording exit. The revert and fault exits are rejected after the concrete
   replay, by the frame's request prefix. *)
val window_recording_exit_text = ``
  !q data es0 env own h ss b k RQ rq ^RD_v SZ.
    asm_static_wf q /\ asm_frame_prog_ok q /\
    asm_frame_rel q data es0 b es0 /\
    asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss /\
    asm_own_read_trace ^window_exit_rec_text (\a. T) q env own h ss /\
    k < LENGTH (call_requests es0) /\ LENGTH RQ <= k ==>
    ?n c c'.
      asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b = AsmOK c /\
      asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q (n + 1) b = AsmOK c' /\
      LENGTH c.as_requests = LENGTH RQ /\ c.as_gas_readings = ^RD_v /\
      c'.as_requests = RQ ++ [rq]``;
val () = if is_const (fst (strip_comb (find_term (fn t => is_comb t andalso
              (fst (dest_const (fst (strip_comb t))) = "asm_own_read_trace" handle HOL_ERR _ => false))
              window_recording_exit_text)))
         then () else raise Fail "asm_own_read_trace is not the constant";
val () = if null (free_vars window_recording_exit_text) then ()
         else raise Fail "(a) has free variables";
val () = List.app (uncurry print_text)
  [("R27 window exit, recording create strengthened",
    mk_eq (mk_var ("Exit", type_of window_exit_rec_text), window_exit_rec_text)),
   ("R27 (a) replayed window takes its recording exit", window_recording_exit_text)];

(* (b) create_halt_run_pin extended: at the named create the walk also pins
   the prospective request (venom_create_request on the create's operands at
   that state) and the remaining gas readings, beside RQ and SZ. *)
(* The closure lemma, strengthened: closed_all at the recording exit. *)
val window_closed_rec_text = closed_all_at window_exit_rec_text ``\a:sym_state. T``;

fun pinned_ext M rq sz nrq rd = ``\fn (i:instruction) st. ^M fn i st /\
  (st.vs_inst_idx = j ==>
     st.vs_requests = ^rq /\ eval_operand (EL 2 i.inst_operands) st = SOME ^sz /\
     st.vs_gas_readings = ^rd /\
     ?value off.
       eval_operand (EL 0 i.inst_operands) st = SOME value /\
       eval_operand (EL 1 i.inst_operands) st = SOME off /\
       venom_create_request st value off ^sz
         (if i.inst_opcode = CREATE then NONE
          else eval_operand (EL 3 i.inst_operands) st) = ^nrq)``;
val RDv_v = RD_v;
fun exit_at own = Term.subst [``own:word8 list`` |-> own] window_exit_rec_text;
fun closed_at own = Term.subst [``own:word8 list`` |-> own] window_closed_rec_text;
val pin_ext_text =
  let
    val tys = fst (strip_fun (type_of ``create_halt_run``))
    val M = mk_var ("M", Type.type_subst [alpha |-> ``:ir_function``] (el 1 tys))
  in ``
    EVERY inst_wf bb.bb_instructions /\ create_halt_run ^M fn bb j tv s ==>
    ?RQ SZ rq ^RDv_v. s.vs_requests <<= RQ /\
      create_halt_run ^(pinned_ext M ``RQ:call_request list`` ``SZ:bytes32``
                          ``rq:call_request`` RDv_v) fn bb j tv s``
  end;

(* (c) Alignment. c1: the native path from the window's state to the named
   create, with the create stepping there, meets the walk's pin: under the
   clip at k the earlier creates on the path each take one outcome
   (halt_create_clip_ok), the other steps keep the clip (halt_plain_clip_ok),
   so the walk's halt at j is outcome exhaustion and the pinned requests are
   the native ones, k of them; the native step records the pinned request.
   The walk runs on the padded readings, the native path on the real ones. *)
val align_count_text =
  let
    val tys = fst (strip_fun (type_of ``create_halt_run``))
    val M = mk_var ("M", Type.type_subst [alpha |-> ``:ir_function``] (el 1 tys))
    val pin = pinned_ext M ``RQ:call_request list`` ``SZ:bytes32`` ``rq:call_request`` RDv_v
  in ``
    !^M fn bb j s k pad c c' fuel ctx inst RQ SZ rq ^RDv_v.
      EVERY inst_wf bb.bb_instructions /\ LENGTH s.vs_requests <= k /\
      create_halt_run ^pin fn bb j {}
        (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                  vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes|>) /\
      RTC (\x y. block_step bb x = (OK y, F)) s c /\ c.vs_inst_idx = j /\
      get_instruction bb j = SOME inst /\ step_inst fuel ctx inst c = OK c' ==>
      c.vs_requests = RQ /\ LENGTH RQ = k /\ c'.vs_requests = RQ ++ [rq]``
  end;

(* c2: the scheduled witness that records request k gives the native path
   of c1: the walk records only at creates, so the witness lies at or after
   the walk's create, and the native run reaches that create and steps it. *)
val align_witness_text =
  let
    val tys = fst (strip_fun (type_of ``create_halt_run``))
    val M = mk_var ("M", Type.type_subst [alpha |-> ``:ir_function``] (el 1 tys))
  in ``
    !vs C ^M fn bb i j s k pad fn' inst' t fuel t'.
      EVERY wf_function C.ctx_functions /\ EVERY inst_wf bb.bb_instructions /\
      raw_reachable vs C fn i s /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      LENGTH s.vs_requests <= k /\
      create_halt_run ^M fn bb j {}
        (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                  vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes|>) /\
      raw_reachable vs C fn' inst' t /\ inst'.inst_opcode <> INVOKE /\
      LENGTH t.vs_requests = k /\ step_inst fuel C inst' t = OK t' /\
      k < LENGTH t'.vs_requests ==>
      ?c c' cinst cfuel.
        RTC (\x y. block_step bb x = (OK y, F)) s c /\ c.vs_inst_idx = j /\
        get_instruction bb j = SOME cinst /\ step_inst cfuel C cinst c = OK c' /\
        raw_reachable vs C fn cinst c /\ c.vs_requests = t.vs_requests``
  end;

val () = List.app (uncurry print_text)
  [("R27 (b) create_halt_run_pin, request and readings pinned", pin_ext_text),
   ("R27 (c1) alignment by counting against the clip", align_count_text),
   ("R27 (c2) the witness gives the native path", align_witness_text)];

(* (d) The window texts on the read-trace form. *)
val E_t = ``entry_asm_state vs0 es0``;
val window_trace_concl =
  let
    val (cpl, k, fn0, s0) =
      (var_named window_hyps "cpl", var_named window_hyps "s",
       var_named window_hyps "fn0", var_named window_hyps "s0")
    val s' = var_named window_hyps "s'"
    val M = codegen_pred cpl
    val clip = ``^s0 with <|vs_gas_readings := ^s0.vs_gas_readings ++ ^(pad_named "pad");
                  vs_outcomes := TAKE (LENGTH ^k.vs_requests - LENGTH ^s0.vs_requests) ^s0.vs_outcomes|>``
    val bb = mk_var ("bb", el 3 (fst (strip_fun (type_of ``create_halt_run``))))
    val pin = Term.subst [``j:num`` |-> ``^k.vs_inst_idx``]
                (pinned_ext M ``RQ:call_request list`` ``SZ:bytes32`` ``rq:call_request``
                   ``^RD_v ++ ^(pad_named "pad")``)
  in (``?(ht:num) ^bb RQ SZ rq ^RD_v.
          lookup_block ^s0.vs_current_bb ^fn0.fn_blocks = SOME ^bb /\
          create_halt_run ^pin ^fn0 ^bb ^k.vs_inst_idx {} ^clip``,
      ``RQ = ^k.vs_requests /\ ^s'.vs_requests = RQ ++ [rq] /\
        asm_own_read_trace ^(exit_at ``vs0.vs_code``)
          (\a. T) prog env vs0.vs_code ht (sym_init ^E_t)``)
  end;
val window_common_trace_text =
  let val (ex, body) = window_trace_concl
      val (vs, walk) = strip_exists ex
  in mk_imp (window_hyps, list_mk_exists (vs, mk_conj (walk, body))) end;
val window_request_trace_text =
  mk_imp (window_hyps, ``?ht RQ SZ rq ^RD_v. ^(snd window_trace_concl)``);


(* The opt reader's use: the accepted_finalizer_call_window_own counterpart
   on the trace, through the finalizer transport and the replay. *)
val opt_window_use_text = ``
  !fin rp prog prog' E env data es0 h k RQ SZ rq ^RD_v.
    fin IN accepted_finalizers /\ fin rp prog = SOME prog' /\
    asm_static_wf prog /\ E.as_pc = 0 /\
    env = asm_data_env prog' E.as_code /\
    asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog' env E.as_code /\
    asm_frame_prog_ok prog' /\ asm_frame_rel prog' data es0 E es0 /\
    ^(closed_at ``E.as_code``) /\
    asm_own_read_trace ^(exit_at ``E.as_code``) (\a. T) prog env E.as_code h (sym_init E) /\
    k < LENGTH (call_requests es0) /\ LENGTH RQ <= k ==>
    ?m cb cb'.
      asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
        prog' m E = AsmOK cb /\
      asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
        prog' (m + 1) E = AsmOK cb' /\
      LENGTH cb.as_requests = LENGTH RQ /\ cb.as_gas_readings = ^RD_v /\
      cb'.as_requests = RQ ++ [rq]``;

(* The identity twin's window arm, concrete: the identity reader's own
   hypotheses with the guard before the excused configuration, the excused
   configuration and its exemption; the compiled run of prog reaches the
   request configuration's requests and steps the create to s'. *)
val identity_window_text =
  let
    val (vs, body) = strip_forall (concl codegen_request_step_alignment)
    val (hyps, _) = dest_imp body
    val (cpl, k) = (var_named hyps "cpl", var_named hyps "s")
    fun before_j0 row =
      let
        val (rvs, rbody) = strip_forall row
        val (ant, c) = dest_imp rbody
        val ant' = list_mk_conj (map (fn x =>
                     if numSyntax.is_leq x then ``^(fst (numSyntax.dest_leq x)) < (j0:num)`` else x)
                     (strip_conj ant))
      in list_mk_forall (rvs, mk_imp (ant', c)) end
    val hyps' = changed hyps (map_matching is_guard_row before_j0 hyps)
    val (es, q0, qs) = (var_named hyps "es", var_named hyps "q0", var_named hyps "qs")
    val excused = ``
      j0 <= LENGTH ^es /\
      EL j0 (^q0::^qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0``
    val (_, fn0, s0) = config_parts (List.last (strip_conj excused))
    val s' = var_named hyps "s'"
  in ``
    ^(list_mk_conj [hyps', excused, codegen_exempt cpl k fn0 s0 (pad_named "pad")]) ==>
    ?m cb cb'.
      asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
        prog m (entry_asm_state vs0 es0) = AsmOK cb /\
      asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
        prog (m + 1) (entry_asm_state vs0 es0) = AsmOK cb' /\
      cb.as_requests = ^k.vs_requests /\ cb'.as_requests = ^s'.vs_requests``
  end;

val () = List.app (uncurry print_text)
  [("R27 (d) window arm, common part, read-trace form", window_common_trace_text),
   ("R27 (d) window arm, matching request, read-trace form", window_request_trace_text),
   ("R27 (d) closure at the recording exit (asm_own_read_trace_window_closed strengthened)", window_closed_rec_text),
   ("R27 (d) opt reader's window step (trace, finalizer, replay)", opt_window_use_text),
   ("R27 (d) identity twin's window arm, concrete", identity_window_text)];

(* Round 28: the packet's source texts with H1-H3 applied, parsed and checked
   equal (up to bound names) to the texts the builder makes above. *)
val source_replay_new = ``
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
  (fin = asm_opt_finalizer ==>
     label_flow_own_ok unit.cu_context /\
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
        (fin = asm_opt_finalizer ==>
           mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                     s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
             unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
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
        ctx_rq_upto D k unit.cu_context out.po_unit.cu_context vs vs0 /\
        (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
          mem_inv (\ctx fn inst t. (request_cut k t /\ ~in_static_abort_prefix fn t) ==>
            lowered_mem_ok eom (w2n t.vs_initial_fmp) ctx fn inst t \/
            ?pad. create_halt_exempt (lowered_mem_fact eom ctx) fn
                    (t with <|vs_gas_readings := t.vs_gas_readings ++ pad;
                              vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>))
            out.po_unit.cu_context vs0) /\
        code_end_offset_ok (\ctx fn inst t.
          raw_reachable vs0 ctx fn inst t /\ request_cut k t /\
          ~in_static_abort_prefix fn t) out.po_unit.cu_context)``;
val source_outcome_new = ``
  !fin tops am tx rpolicy unit out prog cplan prog' es r es'
   vs0 D k vs fn inst s fuel s' fn' inst' t fuel' t'.
    fin IN accepted_finalizers /\
    supported_program tops /\ source_typing_ok tops am tx /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    fin rpolicy prog = SOME prog' /\
    call_state_rel tops (assemble prog') am tx es /\
    run_call es = SOME (r,es') /\ ~frame_resource_starved es r es' /\
    vs0 = opt_entry_state_own prog prog' cplan es /\
    raw_safe_rq_upto D 0 k unit.cu_context vs /\
    ctx_rq_upto D k unit.cu_context out.po_unit.cu_context vs vs0 /\
    (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
      mem_inv (\ctx fn inst u.
        (request_cut k u /\ ~in_static_abort_prefix fn u) ==>
        lowered_mem_ok eom (w2n u.vs_initial_fmp) ctx fn inst u \/
        ?pad. create_halt_exempt (lowered_mem_fact eom ctx) fn
                (u with <|vs_gas_readings := u.vs_gas_readings ++ pad;
                          vs_outcomes := TAKE (k - LENGTH u.vs_requests) u.vs_outcomes|>))
        out.po_unit.cu_context vs0) /\
    code_end_offset_ok (\ctx fn inst u.
      raw_reachable vs0 ctx fn inst u /\
      request_cut k u /\ ~in_static_abort_prefix fn u) out.po_unit.cu_context /\
    raw_reachable vs unit.cu_context fn inst s /\
    inst.inst_opcode <> INVOKE /\ LENGTH s.vs_requests = k /\
    step_inst fuel unit.cu_context inst s = OK s' /\
    k < LENGTH s'.vs_requests /\
    raw_reachable vs0 out.po_unit.cu_context fn' inst' t /\
    inst'.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
    step_inst fuel' out.po_unit.cu_context inst' t = OK t' /\
    k < LENGTH t'.vs_requests /\
    request_agree_except D (EL k s'.vs_requests) (EL k t'.vs_requests) /\
    t.vs_outcomes = s.vs_outcomes ==>
    k < LENGTH (call_requests es) /\
    request_agree_except D (EL k s'.vs_requests) (EL k (call_requests es)) /\
    s.vs_outcomes <> [] /\
    MEM (EL k (call_requests es), HD s.vs_outcomes) (call_trace es)``;
fun text_diff a b =
  let fun parts t = let val (_, body) = strip_forall t
                    in if is_imp body then (strip_conj (fst (dest_imp body)), snd (dest_imp body))
                       else ([], body) end
      val (ha, ca) = parts a and (hb, cb) = parts b
      fun missing xs ys = filter (fn x => not (List.exists (aconv x) ys)) xs
  in print "\n==== DIFF hand-only hyps ====\n"; List.app (fn t => (print_term t; print "\n--\n")) (missing ha hb);
     print "\n==== DIFF built-only hyps ====\n"; List.app (fn t => (print_term t; print "\n--\n")) (missing hb ha);
     print ("\n==== DIFF concl equal: " ^ Bool.toString (aconv ca cb) ^ "\n");
     if aconv ca cb then () else
       let fun cs t = strip_conj (snd (strip_exists (snd (strip_forall t))))
       in print "\n==== DIFF concl hand-only ====\n";
          List.app (fn t => (print_term t; print "\n--\n")) (missing (cs ca) (cs cb));
          print "\n==== DIFF concl built-only ====\n";
          List.app (fn t => (print_term t; print "\n--\n")) (missing (cs cb) (cs ca)) end;
     print ("\n==== DIFF bound vars: " ^ String.concatWith " " (map (fst o dest_var) (fst (strip_forall a))) ^
            " / " ^ String.concatWith " " (map (fst o dest_var) (fst (strip_forall b))) ^ "\n")
  end;
val () = if aconv source_replay_new selected_request_replay_padded_text then ()
         else (text_diff source_replay_new selected_request_replay_padded_text;
               raise Fail "replay source text differs from the built text");
val () = if aconv source_outcome_new codegen_outcome_padded_text then ()
         else (text_diff source_outcome_new codegen_outcome_padded_text;
               raise Fail "outcome source text differs from the built text");
val () = List.app (uncurry print_text)
  [("SOURCE H1-H2 focus_finalizer_selected_request_replay_own", source_replay_new),
   ("SOURCE H3 codegen_request_cut_outcome", source_outcome_new)];

(* Round 28: lemmas from the proved pieces to the window texts. L1, the
   producer: from the symbolic plan at the excused configuration, the
   pinned walk on the padded, clipped state gives the read trace with the
   recording exit; the trace branches at each uncovered read (asm MLOAD or
   SHA3, every word), the walk at the same read takes that word. *)
val producer_text =
  let
    val M = codegen_pred (mk_var ("cpl", hd (fst (strip_fun (type_of ``source_memory_reads_disjoint``)))))
    val pin = pinned_ext M ``RQ:call_request list`` ``SZ:bytes32`` ``rq:call_request``
                ``^RD_v ++ pad``
  in ``
    !rpolicy unit cpl prog lo env vs0 es0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0
     ast0 ss0 bb j n pad RQ SZ rq ^RD_v.
      generate_context_plan unit.cu_context = SOME cpl /\
      codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
      codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl /\
      codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
      code_labels_agree prog lo /\
      (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
      asm_data_env_lo_ok lo prog env vs0.vs_code /\
      focus_s7_symbolic_context_own T unit prog /\
      joint_config_reachable vs0 unit.cu_context
        (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0) /\
      normal_frame_symbolic_plan_own T lo env vs0.vs_code rpolicy unit cpl prog vs0 es0
        (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0) ast0 ss0 /\
      lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
      create_halt_run ^pin fn0 bb j {}
        (s0 with <|vs_gas_readings := s0.vs_gas_readings ++ pad;
                   vs_outcomes := TAKE n s0.vs_outcomes|>) ==>
      ?h. asm_own_read_trace ^(exit_at ``vs0.vs_code``) (\a. T) prog env vs0.vs_code h ss0``
  end;
val () = if null (free_vars producer_text) then () else raise Fail "L1 has free variables";
val () = print_text "R28 L1 window read-trace producer" producer_text;


(* ===== R33/R34: the excuse case without the halt cause, with termination
   (rulings fa622552, 9972ccf0).  The source line keeps only the halt; the
   cause stays at DFT.  The compiled run terminates at the pipeline's fuel
   map wherever the source run does. *)
fun halt_line_free C vs = ``
  !n. terminates (run_context n ^C ^vs) ==>
    ?u. run_context n ^C ^vs = Abort ExHalt_abort u``;
val excuse_mem_text = ``
  ?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
    mem_inv (\ctx fn inst s. create_halt_exempt (lowered_mem_fact eom ctx) fn s \/
                             lowered_mem_fact eom ctx fn inst s) out.po_unit.cu_context vs_out``;
val excuse_halt_free_text = halt_line_free ``unit.cu_context`` ``vs_in:venom_state``;
val excuse_terminates_text = ``
  !fuel. terminates (run_context fuel unit.cu_context vs_in) ==>
    terminates (run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
                  out.po_unit.cu_context vs_out)``;
val excuse_free_text =
  list_mk_conj [excuse_mem_text, excuse_halt_free_text, excuse_terminates_text];
val excuse_free_kept_text = mk_conj (excuse_mem_text, excuse_halt_free_text);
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
val () = List.app (fn (l, t) =>
  if can (find_term (same_const ``oversized_create_abort``)) t
  then raise Fail ("cause left in " ^ l)
  else if null (free_vars t) orelse aconv t stage_facts_root_free_text then print_text l t
  else raise Fail ("free variable in " ^ l))
  [("ROOT pipeline theorem, cause-free, terminating", pipeline_root_free_text),
   ("COROLLARY plain-named pipeline theorem, cause-free", pipeline_plain_free_text),
   ("ROOT stage facts over the walk, cause-free, terminating", stage_facts_root_free_text),
   ("merged bounded theorem, cause-free, terminating", merged_run_bounded_free_text)];

(* The request stage 7 records at k at a create the read was scheduled
   above agrees with the request the stage 9 window pins at its exit on
   that create, the request the assembly appends there. *)
val window_exit_request_agrees_text = ``
  !D rp view C7 C8 C9 orc vs0 p d fn7 bb7 y sy u7 m k packet
   stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8
   stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9 M bb j pad RQ SZ rq RD.
    dead_wf D /\
    LIST_REL (\f g. g = dft_fn f) C7.ctx_functions C8.ctx_functions /\
    LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
    C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
    ctx_labels_bound C7 vs0.vs_labels /\ o1_initial_state_ok vs0 /\
    vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0 /\
    ctx_pass_stage rp (CFP_Simple VP_CFGNormalization) view C8 C9 /\
    cfg_norm_joint_cursors C8 C9 packet
      (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
      (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
    ev_reachable orc vs0 C8 p d fn8 inst8
      (s8 with vs_gas_readings := vs0.vs_gas_readings) /\
    inv_memory_observation inst8.inst_opcode /\
    fn8 = dft_fn fn7 /\
    ev_reachable orc vs0 C7 p d fn7 y sy /\
    sy.vs_current_bb = s8.vs_current_bb /\
    lookup_block sy.vs_current_bb fn7.fn_blocks = SOME bb7 /\
    get_instruction bb7 (SUC sy.vs_inst_idx + m) = SOME inst8 /\
    MEM y.inst_opcode [CREATE; CREATE2] /\
    LENGTH sy.vs_requests = k /\ ev_step orc p d 0 C7 y sy = OK u7 /\
    k < LENGTH u7.vs_requests /\
    LENGTH s9.vs_requests <= k /\
    lookup_block s9.vs_current_bb fn9.fn_blocks = SOME bb /\
    j < LENGTH bb.bb_instructions /\ (EL j bb.bb_instructions).inst_id = y.inst_id /\
    create_halt_run (\fn (i:instruction) st.
        M fn i st /\
        (st.vs_inst_idx = j ==>
         st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
         st.vs_gas_readings = RD ++ pad /\
         ?value off.
           eval_operand (EL 0 i.inst_operands) st = SOME value /\
           eval_operand (EL 1 i.inst_operands) st = SOME off /\
           venom_create_request st value off SZ
             (if i.inst_opcode = CREATE then NONE
              else eval_operand (EL 3 i.inst_operands) st) = rq))
      fn9 bb j {}
      (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>) /\
    gas_ahead_agree_upto orc p d fn8
      (s8 with <|vs_gas_readings := s8.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes|>)
      (k - LENGTH s8.vs_requests) ==>
    LENGTH RQ = k /\ request_agree_except D (EL k u7.vs_requests) rq``;
val () =
  if null (free_vars window_exit_request_agrees_text)
  then print_text "window exit request agreement (c)" window_exit_request_agrees_text
  else raise Fail "free variable in window exit request agreement";

(* Lemma A (request_cut_observation_or_static_write at c7c9182bb1) with its
   third disjunct exporting, for each index the crossed creates record, the
   crossed create's C7 configuration and OK step, in the shape text (c)
   consumes. *)
val lemma_a_crossed_requests_text = ``
  !C7 C8 initial orc p d fn8 inst t.
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C8 p d fn8 inst t /\
  inv_memory_observation inst.inst_opcode /\ inst.inst_opcode <> DRET ==>
  (?fn7 u. ev_reachable orc initial C7 p d fn7 inst u /\ fn8 = dft_fn fn7 /\
    u.vs_current_bb = t.vs_current_bb /\ u.vs_initial_fmp = t.vs_initial_fmp /\
    (?extra. (u.vs_requests = t.vs_requests ++ extra /\
              u.vs_outcomes = DROP (LENGTH extra) t.vs_outcomes) \/
             (t.vs_requests = u.vs_requests ++ extra /\
              t.vs_outcomes = DROP (LENGTH extra) u.vs_outcomes)) /\
    (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op t)) \/
  (in_static_abort_prefix fn8 t /\ ?fn7 op s.
    ev_reachable orc initial C7 p d fn7 op s /\
    static_abort_terminal_opcode op.inst_opcode /\ s.vs_call_ctx.cc_static /\
    IS_SOME (eval_operands op.inst_operands s)) \/
  (~initial.vs_call_ctx.cc_static /\ ?fn7 bb create s n.
    fn8 = dft_fn fn7 /\ s.vs_current_bb = t.vs_current_bb /\
    lookup_block s.vs_current_bb fn7.fn_blocks = SOME bb /\
    get_instruction bb (SUC s.vs_inst_idx + n) = SOME inst /\
    ev_reachable orc initial C7 p d fn7 create s /\
    MEM create.inst_opcode [CREATE; CREATE2] /\
    ev_step orc p d 0 C7 create s =
      Abort ExHalt_abort (halt_state (set_returndata [] s)) /\
    !k. LENGTH t.vs_requests <= k /\ k < LENGTH s.vs_requests ==>
      ?y sy u7 m.
        ev_reachable orc initial C7 p d fn7 y sy /\
        sy.vs_current_bb = t.vs_current_bb /\
        get_instruction bb (SUC sy.vs_inst_idx + m) = SOME inst /\
        MEM y.inst_opcode [CREATE; CREATE2] /\
        LENGTH sy.vs_requests = k /\ ev_step orc p d 0 C7 y sy = OK u7 /\
        k < LENGTH u7.vs_requests)``;
val () =
  if null (free_vars lemma_a_crossed_requests_text)
  then print_text "lemma A crossed requests" lemma_a_crossed_requests_text
  else raise Fail "free variable in lemma A crossed requests";

(* S3 (guard_selected_request_replay) with its callback restated by the
   replay conclusion's two changes: the request at k recorded natively at
   stage 9 or matched directly in the EVM call trace (H1), and the memory
   guard excusing a create-halt window (H2).  S3's conclusion unchanged. *)
val s3_callback_h1_h2_text = ``
  !tops marks am tx C C' vs vs0 es0.
  (!tail res am' rqs obs obs_pre rq outcome sfx H.
  call_external_trace (SOME vs.vs_outcomes)
    (gas_explicit marks vs.vs_gas_readings ++ tail) am tx =
    (res,am',rqs,obs) /\
  ~source_exempt tops (res,am',rqs) /\
  obs = obs_pre ++ StorageOutcome rq outcome :: sfx /\
  valid_horizon
    (initial_evaluation_context am.sources am.layouts tx NONE)
    (initial_state am []) H obs_pre ==>
  (computed_precompile rq ==>
     outcome.co_accounts = rq.cr_accounts /\
     outcome.co_tStorage = rq.cr_tStorage) /\
  (~computed_precompile rq ==>
     recorded_outcomes_count obs_pre < LENGTH rqs /\
     EL (recorded_outcomes_count obs_pre) rqs = rq /\
     raw_safe_rq_upto
       (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
       0 (recorded_outcomes_count obs_pre) C vs /\
     ?fn inst s fuel s'.
       raw_reachable vs C fn inst s /\
       inst.inst_opcode <> INVOKE /\
       LENGTH s.vs_requests = recorded_outcomes_count obs_pre /\
       step_inst fuel C inst s = OK s' /\
       recorded_outcomes_count obs_pre < LENGTH s'.vs_requests /\
       request_agree H tx.target rq (EL (recorded_outcomes_count obs_pre) s'.vs_requests) /\
       outcome = (if s.vs_outcomes = [] then failed_outcome rq else HD s.vs_outcomes))) /\
  (!H:(bool # bytes32 # type_value) list # num list. !k fn inst s fuel s'.
     raw_safe_rq_upto (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE)) 0 k C vs /\
     raw_reachable vs C fn inst s /\ inst.inst_opcode <> INVOKE /\
     LENGTH s.vs_requests = k /\ step_inst fuel C inst s = OK s' /\
     k < LENGTH s'.vs_requests /\ s.vs_outcomes <> [] ==>
     ((?fn' inst' t fuel' t'.
        raw_reachable vs0 C' fn' inst' t /\ inst'.inst_opcode <> INVOKE /\
        LENGTH t.vs_requests = k /\ step_inst fuel' C' inst' t = OK t' /\
        k < LENGTH t'.vs_requests /\
        request_agree_except (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE)) (EL k s'.vs_requests) (EL k t'.vs_requests) /\
        t.vs_outcomes = s.vs_outcomes) \/
      k < LENGTH (call_requests es0) /\
      request_agree_except (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
        (EL k s'.vs_requests) (EL k (call_requests es0)) /\
      s.vs_outcomes <> [] /\
      MEM (EL k (call_requests es0), HD s.vs_outcomes) (call_trace es0)) /\
     ctx_rq_upto (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE)) k C C' vs vs0 /\
     (?eom. max_live_eom C' = SOME eom /\
        mem_inv (\ctx fn inst t. (request_cut k t /\ ~in_static_abort_prefix fn t) ==>
          lowered_mem_ok eom (w2n t.vs_initial_fmp) ctx fn inst t \/
          ?pad. create_halt_exempt (lowered_mem_fact eom ctx) fn
                  (t with <|vs_gas_readings := t.vs_gas_readings ++ pad;
                            vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>))
          C' vs0) /\
     code_end_offset_ok (\ctx fn inst t. raw_reachable vs0 ctx fn inst t /\
       request_cut k t /\ ~in_static_abort_prefix fn t) C') ==>
  !tail res am' rqs obs obs_pre rq outcome sfx H.
  call_external_trace (SOME vs.vs_outcomes)
    (gas_explicit marks vs.vs_gas_readings ++ tail) am tx =
    (res,am',rqs,obs) /\
  ~source_exempt tops (res,am',rqs) /\
  obs = obs_pre ++ StorageOutcome rq outcome :: sfx /\
  valid_horizon
    (initial_evaluation_context am.sources am.layouts tx NONE)
    (initial_state am []) H obs_pre ==>
  (computed_precompile rq ==>
     outcome.co_accounts = rq.cr_accounts /\
     outcome.co_tStorage = rq.cr_tStorage) /\
  (~computed_precompile rq ==>
     recorded_outcomes_count obs_pre < LENGTH rqs /\
     EL (recorded_outcomes_count obs_pre) rqs = rq /\
     raw_safe_rq_upto
       (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
       0 (recorded_outcomes_count obs_pre) C vs /\
     (?fn inst s fuel s' fn' inst' t fuel' t'.
        raw_reachable vs C fn inst s /\
        inst.inst_opcode <> INVOKE /\
        LENGTH s.vs_requests = recorded_outcomes_count obs_pre /\
        step_inst fuel C inst s = OK s' /\
        recorded_outcomes_count obs_pre < LENGTH s'.vs_requests /\
        request_agree H tx.target
          rq (EL (recorded_outcomes_count obs_pre) s'.vs_requests) /\
        outcome =
          (if s.vs_outcomes = [] then failed_outcome rq
           else HD s.vs_outcomes) /\
        raw_reachable vs0 C' fn' inst' t /\
        inst'.inst_opcode <> INVOKE /\
        LENGTH t.vs_requests = recorded_outcomes_count obs_pre /\
        step_inst fuel' C' inst' t = OK t' /\
        recorded_outcomes_count obs_pre < LENGTH t'.vs_requests /\
        request_agree_except
          (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
          (EL (recorded_outcomes_count obs_pre) s'.vs_requests)
          (EL (recorded_outcomes_count obs_pre) t'.vs_requests) /\
        t.vs_outcomes = s.vs_outcomes) /\
     ctx_rq_upto
       (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
       (recorded_outcomes_count obs_pre) C C' vs vs0 /\
     (?eom. max_live_eom C' = SOME eom /\
       mem_inv (\ctx fn inst s. (request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s) ==>
         lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s) C' vs0) /\
     code_end_offset_ok (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
       request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s) C')``;
val () =
  if null (free_vars s3_callback_h1_h2_text)
  then print_text "S3 with the H1/H2 callback" s3_callback_h1_h2_text
  else raise Fail "free variable in S3 with the H1/H2 callback";

(* Case B, route 3 cut to an oversized CREATE: a stage-7 reachable create
   within the request cut whose initcode is oversized walks back to a
   source reachable create with the same request count and an oversized
   initcode, under request_cut_pre_dft_recording's pipeline hypotheses. *)
val oversized_create_walk_text = ``
  !rp unit pre supply entry stage D v7 fmp vi clip k fn i t.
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
  raw_reachable v7 (stage 7) fn i t /\ MEM i.inst_opcode [CREATE; CREATE2] /\
  LENGTH t.vs_requests <= k /\ ~inst_create_size_ok i t ==>
  ?f j s. raw_reachable vi unit.cu_context f j s /\
    MEM j.inst_opcode [CREATE; CREATE2] /\
    LENGTH s.vs_requests = LENGTH t.vs_requests /\ ~inst_create_size_ok j s``;

(* The missing single-path fact: an aborting reachable step ends the run,
   so no reachable step records past its requests. *)
val abort_step_requests_bound_text = ``
  !vs C f j u fuel' a h fn inst s fuel s'.
  EVERY wf_function C.ctx_functions /\
  raw_reachable vs C f j u /\ j.inst_opcode <> INVOKE /\
  step_inst fuel' C j u = Abort a h /\
  raw_reachable vs C fn inst s /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel C inst s = OK s' ==>
  LENGTH s'.vs_requests <= LENGTH u.vs_requests``;
val () = List.app (fn (l, t) =>
  if null (free_vars t) then print_text l t else raise Fail ("free variable in " ^ l))
  [("case B oversized create walk", oversized_create_walk_text),
   ("abort step requests bound", abort_step_requests_bound_text)];

(* ===== R41: the gas link statement's request clause (H5, H6) and
   S3's conclusion (H7, H8), old texts at d94c82766d ===== *)
val r41_gaslink_old = ``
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
                (?fn inst s fuel s' fn' inst' t fuel' t'.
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
                   t.vs_outcomes = s.vs_outcomes) /\
                ctx_rq_upto
                  (cx_dead H (initial_evaluation_context am.sources am.layouts (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) NONE))
                  (recorded_outcomes_count obs_pre)
                  unit.cu_context out.po_unit.cu_context
                  vs (opt_entry_state_own prog prog' cp es) /\
                (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
                  mem_inv (\ctx fn inst s. (request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s) ==>
                    lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s) out.po_unit.cu_context (opt_entry_state_own prog prog' cp es)) /\
                code_end_offset_ok (\ctx fn inst s. raw_reachable (opt_entry_state_own prog prog' cp es) ctx fn inst s /\
                    request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s) out.po_unit.cu_context))``;
val r41_gaslink_new = ``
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
                    request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s) out.po_unit.cu_context))``;
val r41_s3_old = ``
!tops marks am tx C C' vs vs0.
  (!tail res am' rqs obs obs_pre rq outcome sfx H.
  call_external_trace (SOME vs.vs_outcomes)
    (gas_explicit marks vs.vs_gas_readings ++ tail) am tx =
    (res,am',rqs,obs) /\
  ~source_exempt tops (res,am',rqs) /\
  obs = obs_pre ++ StorageOutcome rq outcome :: sfx /\
  valid_horizon
    (initial_evaluation_context am.sources am.layouts tx NONE)
    (initial_state am []) H obs_pre ==>
  (computed_precompile rq ==>
     outcome.co_accounts = rq.cr_accounts /\
     outcome.co_tStorage = rq.cr_tStorage) /\
  (~computed_precompile rq ==>
     recorded_outcomes_count obs_pre < LENGTH rqs /\
     EL (recorded_outcomes_count obs_pre) rqs = rq /\
     raw_safe_rq_upto
       (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
       0 (recorded_outcomes_count obs_pre) C vs /\
     ?fn inst s fuel s'.
       raw_reachable vs C fn inst s /\
       inst.inst_opcode <> INVOKE /\
       LENGTH s.vs_requests = recorded_outcomes_count obs_pre /\
       step_inst fuel C inst s = OK s' /\
       recorded_outcomes_count obs_pre < LENGTH s'.vs_requests /\
       request_agree H tx.target rq (EL (recorded_outcomes_count obs_pre) s'.vs_requests) /\
       outcome = (if s.vs_outcomes = [] then failed_outcome rq else HD s.vs_outcomes))) /\
  (!H:(bool # bytes32 # type_value) list # num list. !k fn inst s fuel s'.
     raw_safe_rq_upto (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE)) 0 k C vs /\
     raw_reachable vs C fn inst s /\ inst.inst_opcode <> INVOKE /\
     LENGTH s.vs_requests = k /\ step_inst fuel C inst s = OK s' /\
     k < LENGTH s'.vs_requests /\ s.vs_outcomes <> [] ==>
     (?fn' inst' t fuel' t'.
        raw_reachable vs0 C' fn' inst' t /\ inst'.inst_opcode <> INVOKE /\
        LENGTH t.vs_requests = k /\ step_inst fuel' C' inst' t = OK t' /\
        k < LENGTH t'.vs_requests /\
        request_agree_except (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE)) (EL k s'.vs_requests) (EL k t'.vs_requests) /\
        t.vs_outcomes = s.vs_outcomes) /\
     ctx_rq_upto (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE)) k C C' vs vs0 /\
     (?eom. max_live_eom C' = SOME eom /\
        mem_inv (\ctx fn inst t. (request_cut k t /\ ~in_static_abort_prefix fn t) ==>
          lowered_mem_ok eom (w2n t.vs_initial_fmp) ctx fn inst t) C' vs0) /\
     code_end_offset_ok (\ctx fn inst t. raw_reachable vs0 ctx fn inst t /\
       request_cut k t /\ ~in_static_abort_prefix fn t) C') ==>
  !tail res am' rqs obs obs_pre rq outcome sfx H.
  call_external_trace (SOME vs.vs_outcomes)
    (gas_explicit marks vs.vs_gas_readings ++ tail) am tx =
    (res,am',rqs,obs) /\
  ~source_exempt tops (res,am',rqs) /\
  obs = obs_pre ++ StorageOutcome rq outcome :: sfx /\
  valid_horizon
    (initial_evaluation_context am.sources am.layouts tx NONE)
    (initial_state am []) H obs_pre ==>
  (computed_precompile rq ==>
     outcome.co_accounts = rq.cr_accounts /\
     outcome.co_tStorage = rq.cr_tStorage) /\
  (~computed_precompile rq ==>
     recorded_outcomes_count obs_pre < LENGTH rqs /\
     EL (recorded_outcomes_count obs_pre) rqs = rq /\
     raw_safe_rq_upto
       (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
       0 (recorded_outcomes_count obs_pre) C vs /\
     (?fn inst s fuel s' fn' inst' t fuel' t'.
        raw_reachable vs C fn inst s /\
        inst.inst_opcode <> INVOKE /\
        LENGTH s.vs_requests = recorded_outcomes_count obs_pre /\
        step_inst fuel C inst s = OK s' /\
        recorded_outcomes_count obs_pre < LENGTH s'.vs_requests /\
        request_agree H tx.target
          rq (EL (recorded_outcomes_count obs_pre) s'.vs_requests) /\
        outcome =
          (if s.vs_outcomes = [] then failed_outcome rq
           else HD s.vs_outcomes) /\
        raw_reachable vs0
          C' fn' inst' t /\
        inst'.inst_opcode <> INVOKE /\
        LENGTH t.vs_requests = recorded_outcomes_count obs_pre /\
        step_inst fuel' C' inst' t = OK t' /\
        recorded_outcomes_count obs_pre < LENGTH t'.vs_requests /\
        request_agree_except
          (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
          (EL (recorded_outcomes_count obs_pre) s'.vs_requests)
          (EL (recorded_outcomes_count obs_pre) t'.vs_requests) /\
        t.vs_outcomes = s.vs_outcomes) /\
     ctx_rq_upto
       (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
       (recorded_outcomes_count obs_pre)
       C C'
       vs vs0 /\
     (?eom. max_live_eom C' = SOME eom /\
       mem_inv (\ctx fn inst s. (request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s) ==>
         lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s) C' vs0) /\
     code_end_offset_ok (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
       request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s) C')``;
val r41_s3_new = ``
!tops marks am tx C C' vs vs0 es0.
  (!tail res am' rqs obs obs_pre rq outcome sfx H.
  call_external_trace (SOME vs.vs_outcomes)
    (gas_explicit marks vs.vs_gas_readings ++ tail) am tx =
    (res,am',rqs,obs) /\
  ~source_exempt tops (res,am',rqs) /\
  obs = obs_pre ++ StorageOutcome rq outcome :: sfx /\
  valid_horizon
    (initial_evaluation_context am.sources am.layouts tx NONE)
    (initial_state am []) H obs_pre ==>
  (computed_precompile rq ==>
     outcome.co_accounts = rq.cr_accounts /\
     outcome.co_tStorage = rq.cr_tStorage) /\
  (~computed_precompile rq ==>
     recorded_outcomes_count obs_pre < LENGTH rqs /\
     EL (recorded_outcomes_count obs_pre) rqs = rq /\
     raw_safe_rq_upto
       (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
       0 (recorded_outcomes_count obs_pre) C vs /\
     ?fn inst s fuel s'.
       raw_reachable vs C fn inst s /\
       inst.inst_opcode <> INVOKE /\
       LENGTH s.vs_requests = recorded_outcomes_count obs_pre /\
       step_inst fuel C inst s = OK s' /\
       recorded_outcomes_count obs_pre < LENGTH s'.vs_requests /\
       request_agree H tx.target rq (EL (recorded_outcomes_count obs_pre) s'.vs_requests) /\
       outcome = (if s.vs_outcomes = [] then failed_outcome rq else HD s.vs_outcomes))) /\
  (!H:(bool # bytes32 # type_value) list # num list. !k fn inst s fuel s'.
     raw_safe_rq_upto (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE)) 0 k C vs /\
     raw_reachable vs C fn inst s /\ inst.inst_opcode <> INVOKE /\
     LENGTH s.vs_requests = k /\ step_inst fuel C inst s = OK s' /\
     k < LENGTH s'.vs_requests /\ s.vs_outcomes <> [] ==>
     ((?fn' inst' t fuel' t'.
        raw_reachable vs0 C' fn' inst' t /\ inst'.inst_opcode <> INVOKE /\
        LENGTH t.vs_requests = k /\ step_inst fuel' C' inst' t = OK t' /\
        k < LENGTH t'.vs_requests /\
        request_agree_except (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE)) (EL k s'.vs_requests) (EL k t'.vs_requests) /\
        t.vs_outcomes = s.vs_outcomes) \/
      k < LENGTH (call_requests es0) /\
      request_agree_except (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
        (EL k s'.vs_requests) (EL k (call_requests es0)) /\
      s.vs_outcomes <> [] /\
      MEM (EL k (call_requests es0), HD s.vs_outcomes) (call_trace es0)) /\
     ctx_rq_upto (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE)) k C C' vs vs0 /\
     (?eom. max_live_eom C' = SOME eom /\
        mem_inv (\ctx fn inst t. (request_cut k t /\ ~in_static_abort_prefix fn t) ==>
          lowered_mem_ok eom (w2n t.vs_initial_fmp) ctx fn inst t \/
          ?pad. create_halt_exempt (lowered_mem_fact eom ctx) fn
                  (t with <|vs_gas_readings := t.vs_gas_readings ++ pad;
                            vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>))
          C' vs0) /\
     code_end_offset_ok (\ctx fn inst t. raw_reachable vs0 ctx fn inst t /\
       request_cut k t /\ ~in_static_abort_prefix fn t) C') ==>
  !tail res am' rqs obs obs_pre rq outcome sfx H.
  call_external_trace (SOME vs.vs_outcomes)
    (gas_explicit marks vs.vs_gas_readings ++ tail) am tx =
    (res,am',rqs,obs) /\
  ~source_exempt tops (res,am',rqs) /\
  obs = obs_pre ++ StorageOutcome rq outcome :: sfx /\
  valid_horizon
    (initial_evaluation_context am.sources am.layouts tx NONE)
    (initial_state am []) H obs_pre ==>
  (computed_precompile rq ==>
     outcome.co_accounts = rq.cr_accounts /\
     outcome.co_tStorage = rq.cr_tStorage) /\
  (~computed_precompile rq ==>
     recorded_outcomes_count obs_pre < LENGTH rqs /\
     EL (recorded_outcomes_count obs_pre) rqs = rq /\
     raw_safe_rq_upto
       (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
       0 (recorded_outcomes_count obs_pre) C vs /\
     (?fn inst s fuel s'.
        raw_reachable vs C fn inst s /\
        inst.inst_opcode <> INVOKE /\
        LENGTH s.vs_requests = recorded_outcomes_count obs_pre /\
        step_inst fuel C inst s = OK s' /\
        recorded_outcomes_count obs_pre < LENGTH s'.vs_requests /\
        request_agree H tx.target
          rq (EL (recorded_outcomes_count obs_pre) s'.vs_requests) /\
        outcome =
          (if s.vs_outcomes = [] then failed_outcome rq
           else HD s.vs_outcomes) /\
        ((?fn' inst' t fuel' t'.
           raw_reachable vs0
             C' fn' inst' t /\
           inst'.inst_opcode <> INVOKE /\
           LENGTH t.vs_requests = recorded_outcomes_count obs_pre /\
           step_inst fuel' C' inst' t = OK t' /\
           recorded_outcomes_count obs_pre < LENGTH t'.vs_requests /\
           request_agree_except
             (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
             (EL (recorded_outcomes_count obs_pre) s'.vs_requests)
             (EL (recorded_outcomes_count obs_pre) t'.vs_requests) /\
           t.vs_outcomes = s.vs_outcomes) \/
         recorded_outcomes_count obs_pre < LENGTH (call_requests es0) /\
         request_agree_except
           (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
           (EL (recorded_outcomes_count obs_pre) s'.vs_requests)
           (EL (recorded_outcomes_count obs_pre) (call_requests es0)) /\
         s.vs_outcomes <> [] /\
         MEM (EL (recorded_outcomes_count obs_pre) (call_requests es0), HD s.vs_outcomes)
           (call_trace es0))) /\
     ctx_rq_upto
       (cx_dead H (initial_evaluation_context am.sources am.layouts tx NONE))
       (recorded_outcomes_count obs_pre)
       C C'
       vs vs0 /\
     (?eom. max_live_eom C' = SOME eom /\
       mem_inv (\ctx fn inst s. (request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s) ==>
         lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s \/
         ?pad. create_halt_exempt (lowered_mem_fact eom ctx) fn
                 (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                           vs_outcomes := TAKE (recorded_outcomes_count obs_pre - LENGTH s.vs_requests) s.vs_outcomes|>))
         C' vs0) /\
     code_end_offset_ok (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
       request_cut (recorded_outcomes_count obs_pre) s /\ ~in_static_abort_prefix fn s) C')``;
val () =
  if aconv r41_gaslink_old (rhs (concl (SPEC_ALL call_guard_gas_link_stmt_def)))
  then print "R41 gas link old text: ACONV call_guard_gas_link_stmt_def\n"
  else raise Fail "R41 gas link old text differs from the definition";
val () =
  if aconv (snd (strip_forall r41_s3_old)) (concl guard_selected_request_replay)
  then print "R41 S3 old text: ACONV guard_selected_request_replay\n"
  else raise Fail "R41 S3 old text differs from the theorem";
val () =
  if null (free_vars r41_gaslink_new)
  then print_text "R41 gas link statement, new (H5, H6)" r41_gaslink_new
  else raise Fail "free variable in R41 gas link new text";
val () =
  if null (free_vars r41_s3_old) andalso null (free_vars r41_s3_new)
  then print_text "R41 S3, new (callback H1, H2; conclusion H7, H8)" r41_s3_new
  else raise Fail "R41 S3 texts: free variables";


(* R42: CFG normalization's memory-invariant transport with the padded,
   clipped create-halt exemption beside the lowered fact.  A second lemma
   beside cfg_norm_stage_mem_inv_lowered_abort_under_requests: that one moves
   a per-state fact along mem_corr, which does not carry a block walk. *)
val cfg_norm_mem_inv_create_halt_text = ``
  !rpolicy view C C' vs eom k P.
    ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
    o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
    vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
    mem_inv (\ctx fn inst s.
      (in_static_abort_prefix fn s \/ ~P s.vs_requests) \/
      lowered_mem_fact eom ctx fn inst s \/
      ?pad. create_halt_exempt (lowered_mem_fact eom ctx) fn
              (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                        vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes|>)) C vs ==>
    mem_inv (\ctx fn inst s.
      (in_static_abort_prefix fn s \/ ~P s.vs_requests) \/
      lowered_mem_fact eom ctx fn inst s \/
      ?pad. create_halt_exempt (lowered_mem_fact eom ctx) fn
              (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                        vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes|>)) C' vs``;
val () =
  if null (free_vars cfg_norm_mem_inv_create_halt_text)
  then print_text "R42 CFG normalization mem_inv transport with the exemption"
         cfg_norm_mem_inv_create_halt_text
  else raise Fail "free variable in R42 text";


(* R43: a cursor pair at every stage-9 joint-trace end, with a stage-8
   joint trace ending at the paired config.  Same schedules for every run,
   chosen before vs0, as cfg_norm_joint_cursors_initial chooses them.  The
   stage-8 end is raw-reachable by joint_trace_reachable and joint_config_raw. *)
val cfg_norm_joint_trace_cursors_text = ``
  !rp view C8 C9.
    ctx_pass_stage rp (CFP_Simple VP_CFGNormalization) view C8 C9 /\
    o1_ctx_shape C8 /\ EVERY wf_ssa C8.ctx_functions ==>
    ?schedules.
      !vs0 q9_0 es9 qs9 q9.
        vs0.vs_vars = FEMPTY /\ ~vs0.vs_halted /\
        joint_trace vs0 C9 q9_0 es9 qs9 q9 ==>
        ?q8_0 es8 qs8 q8 current saved.
          joint_trace vs0 C8 q8_0 es8 qs8 q8 /\
          cfg_norm_joint_cursors C8 C9 (schedules,current,saved) q8 q9``;
val () =
  if null (free_vars cfg_norm_joint_trace_cursors_text)
  then print_text "R43 cursor pair at every stage-9 joint-trace end"
         cfg_norm_joint_trace_cursors_text
  else raise Fail "free variable in R43 text";


(* R44: case B's walk, one pass at a time.  The composition
   (oversized_create_walk_text) goes from stage 7 back to the source, so
   each pass's fact goes from a reached create in its output stage to the
   matched create in its input stage, with the same size value (so an
   oversized create matches an oversized one), the same outcomes and the
   same request count.  Hypotheses are each pass's own, as in the
   o1CreateSizeTransport walk lemmas; the request count is the new part. *)
fun create_walk_text pass_hyps vt CT v C =
  let val concl_tm = ``
        ?f i s a p z sl. raw_reachable ^v ^C f i s /\
          ((i.inst_opcode = CREATE /\ i.inst_operands = [a;p;z]) \/
           (i.inst_opcode = CREATE2 /\ i.inst_operands = [a;p;z;sl])) /\
          eval_operand z s = SOME nbytes /\
          s.vs_outcomes = t.vs_outcomes /\
          LENGTH s.vs_requests = LENGTH t.vs_requests``
      val hyps = list_mk_conj (
        ``!rq rqs. record_request rq rqs = rqs ++ [rq]`` :: pass_hyps @ [
        ``raw_reachable ^vt ^CT g j t``,
        ``(j.inst_opcode = CREATE /\ j.inst_operands = [value;off;sz]) \/
          (j.inst_opcode = CREATE2 /\ j.inst_operands = [value;off;sz;salt])``,
        ``eval_operand sz t = SOME nbytes``])
      val tm = mk_imp (hyps, concl_tm)
  in list_mk_forall (free_vars tm, tm) end;
val C_tm = ``C:venom_context`` and CT_tm = ``CT:venom_context``
and v_tm = ``v:venom_state``;
val walk_make_ssa_text = create_walk_text
  [``ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C CT``,
   ``o1_ctx_shape C``, ``EVERY make_ssa_input_ok C.ctx_functions``,
   ``v.vs_vars = FEMPTY``, ``~v.vs_halted``] v_tm CT_tm v_tm C_tm;
val walk_sue_text = create_walk_text
  [``ctx_pass_stage rp (CFP_Simple VP_SingleUseExpansion) view C CT``,
   ``o1_ctx_shape C``, ``EVERY wf_ssa C.ctx_functions``,
   ``EVERY (o1_fn_row 6) C.ctx_functions``,
   ``v.vs_vars = FEMPTY``, ``~v.vs_halted``] v_tm CT_tm v_tm C_tm;
val walk_lower_dload_text = create_walk_text
  [``ctx_pass_stage rp (CFP_Simple VP_LowerDload) view C CT``,
   ``dead_wf D``, ``o1_ctx_shape C``, ``o1_initial_state_ok v``,
   ``v.vs_fmp = v.vs_initial_fmp``, ``code_layout_valid v``,
   ``o1_src_inv D C v``, ``callee_first names C.ctx_functions``,
   ``t.vs_outcomes = []``] v_tm CT_tm v_tm C_tm;
val walk_concretize_text = create_walk_text
  [``ctx_pass_stage rp (CFP_Simple VP_ConcretizeMemLoc) (o1_walk_view rp 2) C CT``,
   ``o1_ctx_shape C``, ``o1_ctx_shape CT``, ``o1_initial_state_ok v``,
   ``v.vs_fmp = v.vs_initial_fmp``, ``code_layout_valid v``,
   ``o1_inv D 2 C v``, ``max_live_eom CT = SOME eom``, ``eom < 2 ** 254``,
   ``ctx_has_dalloca C ==> eom <= w2n v.vs_initial_fmp``] v_tm CT_tm v_tm C_tm;
val walk_fmp_text = create_walk_text
  [``fmp_stage_ctx rp D C CT v vt fmp eom``, ``o1_ctx_shape CT``]
  ``vt:venom_state`` CT_tm v_tm C_tm;
val walk_simplify_cfg_text = create_walk_text
  [``ctx_pass_stage rp (CFP_Simple VP_SimplifyCFG) view C CT``,
   ``o1_ctx_shape C``, ``EVERY simplify_cfg_fn_ok C.ctx_functions``,
   ``v.vs_vars = FEMPTY``, ``~v.vs_halted``] v_tm CT_tm v_tm C_tm;
val () = List.app (fn (l, t) =>
  if type_of t = bool andalso null (free_vars t) then print_text l t
  else raise Fail ("not a closed proposition: " ^ l))
  [("R44 walk, MakeSSA (passes 0 and 4)", walk_make_ssa_text),
   ("R44 walk, SingleUseExpansion (pass 6)", walk_sue_text),
   ("R44 walk, LowerDload (pass 1)", walk_lower_dload_text),
   ("R44 walk, ConcretizeMemLoc (pass 2)", walk_concretize_text),
   ("R44 walk, FmpLowering (pass 3)", walk_fmp_text),
   ("R44 walk, SimplifyCFG (pass 5)", walk_simplify_cfg_text)];

(* R45: the request count in the walks comes from the reach invariant,
   raw form of frame_reachable_oracle_length (through
   ptr_raw_reachable_frame).  The pre-walk's external-operand walk keeps
   the outcomes list: its last step, simplify_cfg_reached_external_operands,
   already concludes it, and the prune step keeps the state. *)
val raw_reachable_oracle_length_text = ``
  !vs C fn inst s.
    raw_reachable vs C fn inst s ==>
    (!rq rqs. record_request rq rqs = rqs ++ [rq]) ==>
    LENGTH s.vs_requests + LENGTH s.vs_outcomes =
    LENGTH vs.vs_requests + LENGTH vs.vs_outcomes``;
val pre_walk_outcomes_text = ``
  !rp unit sup0 pre sup' entry C0 vs g i t.
  run_pipeline_stages rp o1_pipeline_spec.ps_pre_walk_stages unit sup0 =
    SOME (pre,sup') /\ o1_ctx_shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_inst_ok sup0 /\
  EVERY fn_defs_reach_uses unit.cu_context.ctx_functions /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) unit.cu_context.ctx_functions /\
  pre.cu_context.ctx_entry = SOME entry /\
  C0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  raw_reachable vs C0 g i t /\ is_ext_call_op i.inst_opcode ==>
  ?f s. raw_reachable vs unit.cu_context f i s /\
    s.vs_outcomes = t.vs_outcomes /\
    !op. eval_operand op s = eval_operand op t``;
val () = List.app (fn (l, t) =>
  if type_of t = bool andalso null (free_vars t) then print_text l t
  else raise Fail ("not a closed proposition: " ^ l))
  [("R45 raw-form request-count invariant", raw_reachable_oracle_length_text),
   ("R45 pre-walk walk keeps outcomes", pre_walk_outcomes_text)];

(* R46: the create with no outcome left, beside
   asm_frame_create_failure_starved: with no outcome the EVM create step
   cannot succeed (a successful one steps the assembly to AsmOK, while the
   assembly create faults on an empty outcome list), so the starved lemma
   applies. *)
val no_outcome_create_fails_text = ``
  !prog data es0 a s salt_opt value off sz stk c rb rest.
    asm_frame_prog_ok prog /\ asm_frame_rel prog data es0 a s /\
    a.as_pc < LENGTH prog /\
    EL a.as_pc prog = AsmOp (case salt_opt of NONE => "CREATE" | SOME salt => "CREATE2") /\
    a.as_stack = value::off::sz::
      (case salt_opt of NONE => stk | SOME salt => salt::stk) /\
    s.contexts = (c,rb)::rest /\ ~c.msgParams.static /\
    a.as_outcomes = [] ==>
    ?e u. step_create (IS_SOME salt_opt) s = (INR e,u)``;
val () = List.app (fn (l, t) =>
  if type_of t = bool andalso null (free_vars t) then print_text l t
  else raise Fail ("not a closed proposition: " ^ l))
  [("R46 no-outcome create fails", no_outcome_create_fails_text)];

(* R47: the general exit lemma of the window route.  It is
   asm_own_read_trace_recording_exit without k < LENGTH (call_requests es0)
   and without ~frame_resource_starved, concluding three ways: the frame is
   starved; or the assembly run from b reverts or faults, with asm_frame_run's
   outcome and the frame's requests a prefix of the run's, which are a prefix
   of RQ; or the recording step.  The recording-exit lemma is its corollary
   with its text unchanged: ~frame_resource_starved rules out the first
   disjunct, and k < LENGTH (call_requests es0) with LENGTH RQ <= k rules out
   the second.  G_fin is the same over an accepted finaliser, the shape of
   accepted_finalizer_read_trace_recording_exit. *)
fun window_exit_tm own = ``
  \p r.
    ((?out. r = SymRevert out /\ out.sym_base.as_requests <<= RQ) \/
     (?out. r = SymFault out /\ out.sym_base.as_requests <<= RQ) \/
     (?c c' v off stk.
        r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
        MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
        c.sym_stack = Val v :: Val off :: Val SZ :: stk /\
        LENGTH c.sym_base.as_requests = LENGTH RQ /\
        c.sym_base.as_gas_readings = RD /\
        sym_steps_own p env ^own 1 c = SymOK c' /\
        c'.sym_base.as_requests = RQ ++ [rq])) \/
     (?a. r = SymOK a /\ a.sym_base.as_pc < LENGTH p /\
        EL a.sym_base.as_pc p = AsmOp "GAS" /\ a.sym_base.as_gas_readings = [])``;
fun general_exit_concl q b = ``
  frame_resource_starved es0 r0 final \/
  (?n out.
     ((asm_steps (SND (compute_label_offsets ^q)) (build_offset_to_pc ^q) ^q n ^b =
         AsmRevert out /\
       (?lgs. frame_outcome es0 r0 final (SOME Reverted) out.as_returndata lgs) /\
       frame_inst_raises es0 Reverted Revert) \/
      (asm_steps (SND (compute_label_offsets ^q)) (build_offset_to_pc ^q) ^q n ^b =
         AsmFault out /\
       ?exc lgs. exc <> Reverted /\ frame_outcome es0 r0 final (SOME exc) [] lgs)) /\
     call_requests es0 <<= out.as_requests /\ out.as_requests <<= RQ) \/
  (?n c c'.
     asm_steps (SND (compute_label_offsets ^q)) (build_offset_to_pc ^q) ^q n ^b = AsmOK c /\
     asm_steps (SND (compute_label_offsets ^q)) (build_offset_to_pc ^q) ^q (n + 1) ^b =
       AsmOK c' /\
     LENGTH c.as_requests = LENGTH RQ /\ c.as_gas_readings = RD /\
     (?v off stk. c.as_stack = v :: off :: SZ :: stk) /\ w2n SZ <= 2 * max_code_size /\
     c'.as_requests = RQ ++ [rq] /\ c'.as_requests <<= call_requests es0)``;
fun close_tm t = list_mk_forall (free_vars t, t);
(* The general texts are the two recording-exit lemmas with
   k < LENGTH (call_requests es0), LENGTH RQ <= k and
   ~frame_resource_starved es0 r0 final dropped and the conclusion widened. *)
fun general_of th qn bn =
  let
    val (vs, body) = strip_forall (concl th)
    val (hs, _) = dest_imp body
    val fv = free_vars (concl th)
    fun named n = valOf (List.find (fn v => fst (dest_var v) = n) (vs @ fv))
    val drop = [``k < LENGTH (call_requests ^(named "es0"))``,
                ``LENGTH ^(named "RQ") <= k``,
                ``~frame_resource_starved ^(named "es0") ^(named "r0") ^(named "final")``]
    val hs' = filter (fn h => not (List.exists (aconv h) drop)) (strip_conj hs)
    val () = if length hs' + 3 = length (strip_conj hs) then ()
             else raise Fail "recording-exit hypotheses not as read"
    val c = general_exit_concl (named qn) (named bn)
    val c = subst [mk_var ("es0", type_of (named "es0")) |-> named "es0"] c
  in close_tm (mk_imp (list_mk_conj hs', c)) end;
val general_exit_text = general_of asm_own_read_trace_recording_exit "q" "b";
val general_exit_fin_text =
  general_of accepted_finalizer_read_trace_recording_exit "prog'" "E";
val () = List.app (fn (l, t) =>
  if type_of t = bool andalso null (free_vars t) then print_text l t
  else raise Fail ("not a closed proposition: " ^ l))
  [("R47 general window exit", general_exit_text),
   ("R47 general window exit, accepted finaliser", general_exit_fin_text)];


(* R48: the three consumers, each closed from the general exit lemma's
   three conclusions.  The recording disjunct is excluded by the count when
   the outcome list is the frame's own whole trace and none is left, and by
   the size for an oversized create; on the call side it is the cut's direct
   disjunct, through the recording-exit corollary. *)
val g_concl = general_exit_concl ``q:asm_inst list`` ``b:asm_state``;
fun g_var n = valOf (List.find (fn v => fst (dest_var v) = n) (free_vars g_concl));
val (g_RQ, g_SZ) = (g_var "RQ", g_var "SZ");

(* The deploy gas pair's outcome half (no-outcome kind; the oversized kind is
   exempt by name on that top). *)
val deploy_gas_outcome_close_text = close_tm (mk_imp (list_mk_conj [
  g_concl, ``LENGTH ^g_RQ = LENGTH (call_requests es0)``],
  ``?exc out lgs. frame_outcome es0 r0 final exc out lgs /\
      (exc = NONE ==> LENGTH out <= max_len)``));

(* The deploy correctness chain's excuse arm: the general lemma on the shadow
   frame, then deploy_shadow_exception and exception_outcome_rel. *)
val deploy_correct_excuse_close_text = close_tm (mk_imp (list_mk_conj [
  let val es0 = valOf (List.find (fn v => fst (dest_var v) = "es0") (free_vars g_concl))
  in subst [es0 |-> mk_comb (``shadow_head``, mk_var ("es", type_of es0))] g_concl end,
  ``2 * max_code_size < w2n ^g_SZ \/ LENGTH ^g_RQ = LENGTH (call_requests (shadow_head es))``,
  ``wf_state es``, ``es.contexts = (entry,rb)::rest``,
  ``entry.msgParams.outputTo = Code a``,
  ``run_call (shadow_head es) = SOME (r0,final)``],
  ``?r es'. run_call es = SOME (r,es') /\
      exception_outcome_rel (Error (RuntimeError m)) es r es'``));

(* The call-side link: under the link's ~frame_resource_starved and the
   source's k < LENGTH (call_requests es0), the general lemma gives the
   recording-exit lemma's conclusion, read off as the cut's direct disjunct
   as the count's lineup does today. *)
val call_link_close_text = close_tm (mk_imp (list_mk_conj [
  g_concl, ``~frame_resource_starved es0 r0 final``,
  ``k < LENGTH (call_requests es0)``, ``LENGTH ^g_RQ <= k``],
  ``?n c c'.
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b = AsmOK c /\
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q (n + 1) b = AsmOK c' /\
     LENGTH c.as_requests = LENGTH ^g_RQ /\ c.as_gas_readings = RD /\
     c'.as_requests = ^g_RQ ++ [rq]``));

(* The recording-exit lemma, text unchanged, from the general one. *)
val recording_corollary_text =
  close_tm (mk_imp (general_exit_text, concl asm_own_read_trace_recording_exit));
val recording_fin_corollary_text =
  close_tm (mk_imp (general_exit_fin_text, concl accepted_finalizer_read_trace_recording_exit));

val () = List.app (fn (l, t) =>
  if type_of t = bool andalso null (free_vars t) then print_text l t
  else raise Fail ("not a closed proposition: " ^ l))
  [("R48 deploy gas outcome half from the general exit", deploy_gas_outcome_close_text),
   ("R48 deploy correctness excuse arm from the general exit", deploy_correct_excuse_close_text),
   ("R48 call-side link from the general exit", call_link_close_text),
   ("R48 recording exit as corollary", recording_corollary_text),
   ("R48 recording exit as corollary, accepted finaliser", recording_fin_corollary_text)];

(* R49, gas side.  The surplus cut point is asm_frame_gas_surplus itself:
   both branches of codegen_gas_surplus_finalized_own end by instantiating it
   with the bounded run from entry, so that theorem keeps its text and proof.
   What the excuse case adds is a supplier of that bounded run on the program
   that runs, for both finalisers: E_fin.  E_prot is E with the bound kept in
   the protected-window form, from which the optimised program's run is
   bounded with no codegen obligation (asm_opt_finalizer_protected_within,
   asm_protected_within_run_bounded).  The excuse surplus, in
   codegen_gas_surplus_finalized_own's shape, follows from E_fin and
   asm_frame_gas_surplus (proved below). *)
val E_text = snd (dest_imp (snd (dest_imp (concl excuse_run_from_prefix_window_bound))));
val (E_outer_vs, E_body) = strip_forall E_text;
val (E_outer, E_ex) = dest_imp E_body;
val (E_N, E_inner) = dest_exists E_ex;
val (E_in_vs, E_imp) = strip_forall E_inner;
val (E_hyps, _) = dest_imp E_imp;
fun e_var n =
  case List.find (fn v => fst (dest_var v) = n) (E_outer_vs @ E_in_vs) of
    SOME v => v | NONE => raise Fail ("no E variable " ^ n);
val [e_rp, e_unit, e_cpl, e_prog, e_fuel, e_env, e_vs0, e_es0, e_lo] =
  map e_var ["rpolicy", "unit", "cpl", "prog", "fuel", "env", "vs0", "es0", "lo"];

(* R50: P's gas prefix on the symbolic steps, the form
   sym_protected_within_prepend asks, from the concrete prefix P states.
   Generic in the program; asm_sym_steps_mode_sim gives the concrete state at
   each symbolic step, and sym_gas_ok_def reads the gas check off it. *)
val sym_gas_prefix_text = ``
  !lo p env own n a ss H.
    asm_static_wf p /\ code_labels_agree p lo /\
    asm_sym_rel_own lo p env own a (sym_init a) /\
    sym_steps_own p env own n (sym_init a) = SymOK ss /\
    (!m b. m < n /\ asm_steps lo (build_offset_to_pc p) p m a = AsmOK b ==>
       asm_inst_gas_ok H (EL b.as_pc p) b.as_stack) ==>
    !m t. m < n /\ sym_steps_own p env own m (sym_init a) = SymOK t ==>
      t.sym_base.as_pc < LENGTH p /\
      sym_gas_ok H (EL t.sym_base.as_pc p) t.sym_stack``;
val () = if null (free_vars sym_gas_prefix_text)
         then print_text "R50 symbolic gas prefix from the concrete one" sym_gas_prefix_text
         else raise Fail "free variable in R50 text";

(* R51: the two consumer site facts at the window's halting create, one
   lemma.  The window pin (create_window_general's first case) fixes RQ and
   SZ at the walk's state at j; there block_step aborts with ExHalt_abort, so
   in a frame that is not static (a static create also aborts so, at
   venomExecSemantics:1192), by exec_create_abort_iff the size is over the
   bound or no outcome is left,
   and the walk keeps requests plus outcomes (each create on it records one
   request and takes one outcome). *)
val window_halt_kind_text = ``
  !M fn bb j tv s0 RQ SZ rq RD.
    (!rq rqs. record_request rq rqs = rqs ++ [rq]) /\
    EVERY inst_wf bb.bb_instructions /\ ~s0.vs_call_ctx.cc_static /\
    create_halt_run
      (\fn i st. M fn i st /\
         (st.vs_inst_idx = j ==>
            st.vs_requests = RQ /\
            eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
            st.vs_gas_readings = RD /\
            ?value off.
              eval_operand (EL 0 i.inst_operands) st = SOME value /\
              eval_operand (EL 1 i.inst_operands) st = SOME off /\
              venom_create_request st value off SZ
                (if i.inst_opcode = CREATE then NONE
                 else eval_operand (EL 3 i.inst_operands) st) = rq))
      fn bb j tv s0 ==>
    2 * max_code_size < w2n SZ \/
    LENGTH RQ = LENGTH s0.vs_requests + LENGTH s0.vs_outcomes``;
val () = if null (free_vars window_halt_kind_text)
         then print_text "R51 window halt kind: oversized or the full count" window_halt_kind_text
         else raise Fail "free variable in R51 text";

(* R52: the entry count R51's right side starts from, stated once for the
   entry constructor both tops use (the deploy top adds only vs_alloca_next).
   request_cut_gas_count proves it inline today. *)
Theorem opt_entry_state_own_count:
  !prog prog' cplan es.
    (opt_entry_state_own prog prog' cplan es).vs_requests = [] /\
    LENGTH (opt_entry_state_own prog prog' cplan es).vs_outcomes =
      LENGTH (call_requests es)
Proof
  simp[opt_entry_state_own_def, entry_venom_state_def, call_requests_def]
QED

(* R53, point 1: the least configuration of a joint trace failing a
   predicate, with the trace up to it a joint trace.  Stated for any
   predicate on configurations; the excuse bound takes the plain memory
   fact.  A failing state of the frame's run is on some joint trace by
   raw_reachable_joint_trace. *)
val least_failing_text = ``
  !vs0 ctx q0 evs qs q (P:joint_config -> bool) i.
    joint_trace vs0 ctx q0 evs qs q /\ i <= LENGTH evs /\ ~P (EL i (q0::qs)) ==>
    ?j0. j0 <= i /\ ~P (EL j0 (q0::qs)) /\
      (!i'. i' < j0 ==> P (EL i' (q0::qs))) /\
      joint_trace vs0 ctx q0 (TAKE j0 evs) (TAKE j0 qs) (EL j0 (q0::qs))``;

(* R54: request_cut_codegen_setup lifted.  The call-only hypotheses
   (supported_program, source_typing_ok, lower_vyper_runtime_unit,
   call_state_rel, vs0 = opt_entry_state_own ..) give way to the unit
   predicates they were used for and the entry relation; the conclusion is
   unchanged.  Users: the call top through lower_vyper_runtime_unit_* and
   opt_entry_asm_rels_own, the deploy top through the deploy shape lemmas
   and opt_deploy_asm_rels_own_mods at the shadow head. *)
val setup_lifted_text = ``
  !rpolicy unit out prog cplan fin prog' vs0 es.
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    o1_source_unit_ok unit /\ unit_entry_no_params unit /\
    unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
    label_flow_own_ok unit.cu_context /\
    (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
               ~MEM (Label "code_end") inst.inst_operands) /\
    EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                      ds.ds_items) unit.cu_data_segment /\
    ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                MEM inst (fn_insts fn) /\
                MEM (Label "runtime_begin") inst.inst_operands) ==>
     EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment) /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    vs0.vs_code = assemble prog' ++ vs0.vs_data_section /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs0
      (entry_asm_state vs0 es) /\
    asm_frame_rel prog' vs0.vs_data_section es (entry_asm_state vs0 es) es ==>
    unit_shape_ok out.po_unit /\
    codegen_context_obligations (\_ _ _ _. F) out.po_unit.cu_context cplan /\
    focus_s7_symbolic_context_own T out.po_unit prog /\
    asm_static_wf prog /\
    asm_frame_prog_ok prog' /\
    code_labels_agree prog (lo_reloc prog prog') /\
    (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM (asm_data_env prog' vs0.vs_code)) /\
    asm_data_env_lo_ok (lo_reloc prog prog') prog (asm_data_env prog' vs0.vs_code) vs0.vs_code /\
    vs0.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
    (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l))``;

(* R55: request_cut_window_outcomes with the frame's outcome count in place
   of the call's request count; the call user takes it with
   opt_entry_state_own_count. *)
val window_outcomes_generic_text = ``
  !vs0 C q0 evs qs q j0 stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0 k.
    joint_trace vs0 C q0 evs qs q /\
    j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0 /\
    vs0.vs_requests = [] /\
    LENGTH u0.vs_requests <= k /\ k < LENGTH vs0.vs_outcomes ==>
    k - LENGTH u0.vs_requests < LENGTH u0.vs_outcomes``;

(* R56: R54's hypotheses at the deploy gas site of
   e2e_deploy_gas_sufficient_mods, from that site's own facts. *)
val setup_lifted_deploy_text = ``
  !fin rpolicy mods exps runtime_bc deploy_unit deploy_out prog cplan prog'
     am tx art es vs0.
    fin IN accepted_finalizers /\
    check_contract T am.layouts tx.target mods = SOME art /\
    lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc = SOME deploy_unit /\
    o1PipelineCorrect$o1_pipeline rpolicy deploy_unit = SOME deploy_out /\
    codegen_assembly rpolicy deploy_out.po_unit = SOME prog /\
    generate_context_plan deploy_out.po_unit.cu_context = SOME cplan /\
    fin rpolicy prog = SOME prog' /\
    deploy_state_rel_mods mods exps (assemble prog') am tx es /\
    vs0 = (opt_entry_state_own prog prog' cplan es with
             vs_alloca_next := imm_len_mods mods) ==>
    o1PipelineCorrect$o1_pipeline rpolicy deploy_unit = SOME deploy_out /\
    o1_source_unit_ok deploy_unit /\ unit_entry_no_params deploy_unit /\
    unit_defs_reach_uses deploy_unit /\ unit_fmp_unsealed deploy_unit /\
    label_flow_own_ok deploy_unit.cu_context /\
    (!fn inst. MEM fn deploy_unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
               ~MEM (Label "code_end") inst.inst_operands) /\
    EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                      ds.ds_items) deploy_unit.cu_data_segment /\
    ((?fn inst. MEM fn deploy_unit.cu_context.ctx_functions /\
                MEM inst (fn_insts fn) /\
                MEM (Label "runtime_begin") inst.inst_operands) ==>
     EXISTS (\ds. ds.ds_label = "runtime_begin") deploy_unit.cu_data_segment) /\
    codegen_assembly rpolicy deploy_out.po_unit = SOME prog /\
    generate_context_plan deploy_out.po_unit.cu_context = SOME cplan /\
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    vs0.vs_code = assemble prog' ++ vs0.vs_data_section /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs0
      (entry_asm_state vs0 (shadow_head es)) /\
    asm_frame_rel prog' vs0.vs_data_section (shadow_head es)
      (entry_asm_state vs0 (shadow_head es)) (shadow_head es)``;

(* R57: the call correctness arm of the halting-create case.  The general
   exit lemma's recording disjunct is excluded by the size (oversized kind)
   or by the count (no outcome left); the frame then fails, the form
   call_at_horizon_static_abort_composition takes. *)
val call_correct_excuse_close_text = close_tm (mk_imp (list_mk_conj [
  g_concl, ``~frame_resource_starved es0 r0 final``,
  ``2 * max_code_size < w2n ^g_SZ \/ LENGTH ^g_RQ = LENGTH (call_requests es0)``],
  ``?exc out lgs. frame_outcome es0 r0 final (SOME exc) out lgs``));

(* R58: focus_stopped_filling_replay_for with its stage-8 raw-to-ev
   conclusion strengthened in place by gas_ahead_agree at the raw state,
   the form dft_ctx_gas_replay_witness concludes.  Everything else is the
   theorem's own statement. *)
val stopped_filling_old = concl gasFocusWalkInventoryReplayTheory.focus_stopped_filling_replay_for;
val stopped_filling_text =
  let
    val (hs, c) = dest_imp stopped_filling_old
    val (d1, d2) = dest_disj c
    val (orc, body) = dest_exists d1
    val cs = strip_conj body
    val link = List.last cs
    val (vars, b) = strip_forall link
    val (ante, ex) = dest_imp b
    val (pd, inner) = strip_exists ex
    val (fnv, sv) = (hd vars, List.last vars)
    val (pv, dv) = (hd pd, List.last pd)
    val () = if length vars = 3 andalso length pd = 2 andalso
                fst (dest_var fnv) = "fn" andalso fst (dest_var sv) = "s"
             then () else raise Fail "stopped filling link not as read"
    val link' = list_mk_forall (vars, mk_imp (ante, list_mk_exists (pd,
                  mk_conj (inner, ``gas_ahead_agree ^orc ^pv ^dv ^fnv ^sv``))))
    val body' = list_mk_conj (List.take (cs, length cs - 1) @ [link'])
  in close_tm (mk_imp (hs, mk_disj (mk_exists (orc, body'), d2))) end;

(* R59: create_window_general's third conjunct restated in place: the size
   is asked on the window's own pinned value at j, the pin taken verbatim
   from the first case.  The size walk on s0 goes whole: passed creates take
   their size from the window walk's OK step, j from the pin. *)
val cwg = concl createHaltWindowInductionTheory.create_window_general;
val (cwg_vs, cwg_body) = strip_forall cwg;
val (cwg_h, cwg_c) = dest_imp cwg_body;
val (cwg_12, cwg_3) = dest_conj cwg_c;
val cwg_pin_walk =
  let val (_, exA) = dest_imp (fst (dest_conj cwg_12))
      val (_, b) = strip_exists exA
  in snd (dest_conj b) end;
val [cwg_RQ, cwg_SZ, cwg_rq, cwg_RD] =
  map (fn n => valOf (List.find (fn v => fst (dest_var v) = n) (free_vars cwg_pin_walk)))
      ["RQ", "SZ", "rq", "RD"];
val pinned_size = list_mk_exists ([cwg_RQ, cwg_SZ, cwg_rq, cwg_RD],
  mk_conj (cwg_pin_walk, ``w2n ^cwg_SZ <= 2 * max_code_size``));
val (cwg_3h, cwg_bound) = dest_imp cwg_3;
val cwg_3hs = strip_conj cwg_3h;
val () = if length cwg_3hs = 3 andalso
            String.isSubstring "inst_create_size_ok" (term_to_string (List.last cwg_3hs))
         then () else raise Fail "third conjunct not as read";
val window_size_third_old = close_tm (mk_imp (cwg_h, cwg_3));
val window_size_third_new = close_tm (mk_imp (cwg_h,
  mk_imp (list_mk_conj (List.take (cwg_3hs, 2) @ [pinned_size]), cwg_bound)));
val window_general_new_text = list_mk_forall (cwg_vs, mk_imp (cwg_h, mk_conj (cwg_12,
  mk_imp (list_mk_conj (List.take (cwg_3hs, 2) @ [pinned_size]), cwg_bound))));

(* E after R59: the window walk on s0 keeps its window predicate only, and
   the pinned size line at n = LENGTH s0.vs_outcomes, pad = [] joins. *)
val (E_size_walk, E_window_walk, E_pinned) =
  let
    val [w] = filter (fn h => is_comb h andalso
                       String.isSubstring "create_halt_run" (term_to_string (fst (strip_comb h))) andalso
                       String.isSubstring "inst_create_size_ok" (term_to_string h))
                     (strip_conj E_hyps)
    val (f, args) = strip_comb w
    val M = hd args
    val (mvs, mb) = strip_abs M
    val M' = list_mk_abs (mvs, fst (dest_conj mb))
    val w' = list_mk_comb (f, M' :: tl args)
    fun ev n = valOf (List.find (fn v => fst (dest_var v) = n) (free_vars E_hyps))
    fun cv n = valOf (List.find (fn v => fst (dest_var v) = n) cwg_vs)
    val sub = map (fn n => cv n |-> ev n) ["cpl", "fn0", "bb", "j", "s0"] @
              [cv "n" |-> ``LENGTH ^(ev "s0").vs_outcomes``,
               cv "pad" |-> ``[]:bytes32 list``]
  in (w, w', subst sub pinned_size) end;
val E_hyps_new = list_mk_conj (List.concat (map (fn h =>
  if aconv h E_size_walk then [E_window_walk, E_pinned] else [h]) (strip_conj E_hyps)));
val E_new_text = list_mk_forall (E_outer_vs, mk_imp (E_outer, mk_exists (E_N,
  list_mk_forall (E_in_vs, mk_imp (E_hyps_new, snd (dest_imp E_imp)))))) ;

(* R66: the gas-side proof list over the pinned-size form.  The window
   supplier and its derivation restated over window_general_new_text; the
   excuse run, its bound form, E_prot, E_fin and the excuse surplus over
   E_hyps_new.  Proof scripts are the R49/W ones. *)
val supplier_old = snd (dest_imp (concl window_gas_from_general));
val (W_vars, sup_body) = strip_forall supplier_old;
val (sup_h, sup_c) = dest_imp sup_body;
val supplier_new_text = list_mk_forall (W_vars, mk_imp (list_mk_conj (List.concat (map (fn h =>
  if aconv h E_size_walk then [E_window_walk, E_pinned] else [h]) (strip_conj sup_h))), sup_c));
val () = if aconv supplier_new_text supplier_old then raise Fail "supplier unchanged"
         else if null (free_vars supplier_new_text) then ()
         else raise Fail "free variable in the new supplier";
fun cg n = valOf (List.find (fn v => fst (dest_var v) = n) cwg_vs);
val [cg_bb, cg_fn0, cg_s0, cg_n, cg_pad] = map cg ["bb", "fn0", "s0", "n", "pad"];

Theorem window_gas_from_general_pinned:
  ^(mk_imp (window_general_new_text, supplier_new_text))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `EVERY inst_wf ^cg_bb.bb_instructions` by
    (drule venomExecProofsTheory.lookup_block_MEM >> strip_tac >>
     `codegen_ready_fn ^cg_fn0` by
       (fs[fnFrameSymbolicPrefixTheory.normal_frame_symbolic_plan_own_def]
        >- (fs[fnFrameSymbolicPrefixTheory.active_frame_symbolic_plan_own_def] >>
            drule fnBlockBodyStepsTheory.body_plan_inv_facts_reloc >> simp[]) >>
        fs[fnFrameSymbolicPrefixTheory.entry_frame_symbolic_plan_own_def,
           fnFramePrefixEntryTheory.entry_frame_plan_reloc_def] >>
        metis_tac[fnBlockBodyHelpersTheory.body_fn_shape]) >>
     fs[stackPlanGenTheory.codegen_ready_fn_def] >>
     metis_tac[venomExecProofsTheory.fn_inst_wf_every_bb]) >>
  first_x_assum (mp_tac o SPECL (map (subst [cg_n |-> ``LENGTH ^cg_s0.vs_outcomes``,
                                             cg_pad |-> ``[]:bytes32 list``]) cwg_vs)) >>
  simp[venomStateTheory.venom_state_fupdcanon] >>
  disch_then (irule o CONJUNCT2) >>
  qexistsl_tac [`RQ`, `SZ`, `rq`, `RD`] >>
  fs[venomStateTheory.venom_state_fupdcanon]
QED

val P_text = fst (dest_imp (concl excuse_run_from_prefix_window_bound));
val nf_inner_vars = fst (strip_forall (snd (dest_exists (snd (dest_imp (snd (strip_forall P_text)))))));
fun nfv n = valOf (List.find (fn v => fst (dest_var v) = n) nf_inner_vars);
val [nf_j, nf_allow_own, nf_own] = map nfv ["j", "allow_own", "own"];
fun wv n = valOf (List.find (fn v => fst (dest_var v) = n) W_vars);
val [vs0, ss0] = map wv ["vs0", "ss0"];
val ast0 = mk_var ("ast0", ``:asm_state``);
val j0 = ``j0:num``;
val J_text = List.nth (fst (strip_imp_only (concl excuse_run_from_prefix_window)), 2);

Theorem excuse_run_from_prefix_window_pinned:
  ^(list_mk_imp ([P_text, supplier_new_text, J_text], E_new_text))
Proof
  ntac 3 strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!rpolicy unit cpl prog. _ ==> ?c. _`
    (qspecl_then [`rpolicy`, `unit`, `cpl`, `prog`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `c` assume_tac) >>
  reverse (Cases_on `codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl`)
  >- (qexists_tac `0` >> rpt strip_tac >> fs[]) >>
  `EVERY (\fn. ALL_DISTINCT (fn_labels fn)) unit.cu_context.ctx_functions` by
    fs[contextCodegenRelTheory.codegen_context_obligations_def,
       stackPlanGenTheory.codegen_ready_def, stackPlanGenTheory.codegen_ready_fn_def,
       venomWfTheory.wf_function_def, listTheory.EVERY_MEM] >>
  qpat_x_assum `!unit fuel. _ ==> ?B. _` (qspecl_then [`unit`, `fuel`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `B` assume_tac) >>
  qexists_tac `SUC B * c + SUC (SUC (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))) * (LENGTH prog + 8))` >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (mp_tac o SPECL (map (subst [nf_j |-> j0, nf_allow_own |-> T,
                                             nf_own |-> ``^vs0.vs_code``]) nf_inner_vars)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
  strip_tac >>
  `joint_config_reachable vs0 unit.cu_context
     (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0)` by
    (qpat_x_assum `EL j0 _ = _` (SUBST1_TAC o SYM) >>
     irule frameJointTraceTheory.joint_trace_reachable_at >> metis_tac[]) >>
  qpat_x_assum `EL j0 _ = _` (fn th => fs[th]) >>
  first_x_assum (mp_tac o SPECL (map (subst [ss0 |-> ``ss:sym_state``, ast0 |-> ``ast:asm_state``]) W_vars)) >>
  impl_tac >- (rpt conj_tac >>
               FIRST [first_assum ACCEPT_TAC,
                      qexistsl_tac [`RQ`, `SZ`, `rq`, `RD`] >> conj_tac >> first_assum ACCEPT_TAC,
                      simp[]]) >>
  strip_tac >>
  `asm_sym_rel_own lo prog env vs0.vs_code ast ss` by
    fs[fnFrameSymbolicPrefixTheory.normal_frame_symbolic_plan_own_def,
       fnFrameSymbolicPrefixTheory.active_frame_symbolic_plan_own_def,
       fnFrameSymbolicPrefixTheory.entry_frame_symbolic_plan_own_def,
       codegenSymRelTheory.sym_frame_inv_own_def] >>
  `asm_static_wf prog` by
    fs[fnFrameSymbolicPrefixTheory.focus_s7_symbolic_context_own_def] >>
  drule_all asmOwnProtectedReplayTheory.asm_protected_within_run_bounded >>
  strip_tac >>
  qpat_x_assum `_ ==> !m b. _` mp_tac >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  strip_tac >>
  `asm_run_bounded lo (build_offset_to_pc prog) prog (2 * dimword (:256))
     (n + SUC (SUC (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))) * (LENGTH prog + 8)))
     (entry_asm_state vs0 es0)` by
    (irule asmRunBoundedTheory.asm_run_bounded_prepend >>
     conj_tac >- (first_assum ACCEPT_TAC) >>
     qexists_tac `ast` >> conj_tac >> first_assum ACCEPT_TAC) >>
  `LENGTH evs <= B` by metis_tac[] >>
  `SUC j0 * c <= SUC B * c` by simp[arithmeticTheory.LE_MULT_RCANCEL] >>
  irule asmRunBoundedTheory.asm_run_bounded_mono >>
  first_assum (irule_at Any) >> decide_tac
QED

Theorem excuse_run_from_prefix_window_bound_pinned:
  ^(list_mk_imp ([P_text, supplier_new_text], E_new_text))
Proof
  ntac 2 DISCH_TAC >>
  ACCEPT_TAC (MATCH_MP (UNDISCH (UNDISCH excuse_run_from_prefix_window_pinned))
                frameJointTraceBoundTheory.joint_trace_length_bound)
QED
val e_prog' = mk_var ("prog'", type_of e_prog);
val e_fin_hyp = ``fin IN accepted_finalizers /\ fin ^e_rp ^e_prog = SOME ^e_prog'``;
val e_fin = valOf (List.find (fn v => fst (dest_var v) = "fin") (free_vars e_fin_hyp));
val [sv_s, sv_op, sv_r, sv_s'] =
  List.drop (fst (strip_forall (snd (dest_exists (snd (strip_forall (concl asm_frame_gas_surplus)))))), 5);
val E_prot_text =
  list_mk_forall (E_outer_vs, mk_imp (E_outer, mk_exists (E_N, list_mk_forall (E_in_vs,
    mk_imp (E_hyps_new, ``?h. sym_protected_within (sym_gas_ok (2 * dimword (:256))) ^e_prog ^e_env
                           ^e_vs0.vs_code h ^E_N (sym_init (entry_asm_state ^e_vs0 ^e_es0))``)))));
val E_fin_hyps = mk_conj (subst [e_lo |-> ``lo_reloc ^e_prog ^e_prog'``] E_hyps_new,
                          ``^e_env = asm_data_env ^e_prog' ^e_vs0.vs_code``);
val E_fin_in_vs = filter (fn v => not (aconv v e_lo)) E_in_vs;
val E_fin_text =
  list_mk_forall ([e_fin] @ E_outer_vs @ [e_prog'], mk_imp (mk_conj (E_outer, e_fin_hyp),
    mk_exists (E_N, list_mk_forall (E_fin_in_vs, mk_imp (E_fin_hyps,
      ``asm_frame_prog_ok ^e_prog' /\
        asm_run_bounded (SND (compute_label_offsets ^e_prog')) (build_offset_to_pc ^e_prog')
          ^e_prog' (2 * dimword (:256)) ^E_N (entry_asm_state ^e_vs0 ^e_es0)``)))));
val e_es = mk_var ("es", type_of e_es0);
val e_add = ``add_frame_gas g' ^e_es``;
val surplus_body =
  list_mk_forall ([``g':num``, e_es] @ filter (fn v => not (aconv v e_es0)) E_fin_in_vs @
                  [sv_s, sv_op, sv_r, sv_s'],
    mk_imp (list_mk_conj [``g <= g'``, ``wf_state ^e_add``, ``g' <= frame_gas_left ^e_add``,
                          subst [e_es0 |-> e_add] E_fin_hyps,
                          ``asm_frame_rel ^e_prog' ^e_vs0.vs_data_section ^e_add
                              (entry_asm_state ^e_vs0 ^e_add) ^e_add``,
                          ``frame_inst_at ^e_add ^sv_s ^sv_op``,
                          ``step_inst ^sv_op ^sv_s = (^sv_r, ^sv_s')``,
                          ``LENGTH (^sv_s').contexts = LENGTH (^sv_s).contexts``],
            ``^sv_r <> INR (SOME OutOfGas) /\ D <= frame_gas_left ^sv_s'``));
val excuse_surplus_text =
  list_mk_forall ([e_fin] @ E_outer_vs @ [e_prog', ``D:num``],
    mk_imp (mk_conj (E_outer, e_fin_hyp), mk_exists (``g:num``, surplus_body)));
val () = List.app (fn (l, t) =>
  if type_of t = bool andalso null (free_vars t) then print_text l t
  else raise Fail ("not a closed proposition: " ^ l))
  [("R66 E_prot, the excuse bound in protected-window form", E_prot_text),
   ("R66 E_fin, the excuse bound on the running program, both finalisers", E_fin_text),
   ("R66 excuse surplus, codegen_gas_surplus_finalized_own's shape", excuse_surplus_text)];

Theorem excuse_surplus_from_supplier:
  ^(mk_imp (E_fin_text, excuse_surplus_text))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`fin`, `rpolicy`, `unit`, `cpl`, `prog`, `fuel`, `prog'`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `N` assume_tac) >>
  qspecl_then [`2 * dimword (:256)`, `N`, `D`] (qx_choose_then `g` assume_tac)
    asm_frame_gas_surplus >>
  qexists_tac `g` >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  `g <= frame_gas_left (add_frame_gas g' es)` by decide_tac >>
  first_x_assum (qspecl_then [`prog'`, `vs0.vs_data_section`, `add_frame_gas g' es`,
    `entry_asm_state vs0 (add_frame_gas g' es)`, `add_frame_gas g' es`,
    `s`, `op`, `r`, `s'`] mp_tac) >>
  simp[]
QED

(* R60: the size link with the matched stage-7 create as a hypothesis.
   window_exit_request_agrees's own hypotheses without the OK step at y
   (ev_step ... = OK u7 and k < LENGTH u7.vs_requests); the conclusion is
   y's size operand at sy being the window's pinned SZ. *)
val wera = concl createWindowExitRequestTheory.window_exit_request_agrees;
val (wera_vs, wera_body) = strip_forall wera;
val (wera_h, _) = dest_imp wera_body;
fun wv n = valOf (List.find (fn v => fst (dest_var v) = n) wera_vs);
val wera_u7 = wv "u7";
val wera_kept = filter (fn h => not (free_in wera_u7 h)) (strip_conj wera_h);
val () = if length wera_kept + 2 = length (strip_conj wera_h) then ()
         else raise Fail "window_exit_request_agrees: OK step not as read";
val size_link_text =
  list_mk_forall (filter (fn v => not (aconv v wera_u7)) wera_vs,
    mk_imp (list_mk_conj wera_kept,
      ``eval_operand (EL 2 ^(wv "y").inst_operands) ^(wv "sy") = SOME ^(wv "SZ")``));

(* R61: the reservation made at the selection.  focus_walk_stopped_selection
   and _own restated in place: the packet mask raw_slots/unused stays for the
   packet lemmas; the chosen mask is the reserved one, slots/runused, with
   slots = MAP (ALOOKUP (obs ++ resv)) Kroot; a filling of it is a filling
   of the packet mask; and under such a filling the concrete oracle meets the
   stage-8 link in the form dft_ctx_replay_gas_wave_witness takes. *)
(* The hypothesis fin = asm_opt_finalizer ==> label_flow_own_ok ... made
   unconditional (ruling: #15 unconditional on the selection _own, the
   selected replay and the statements between). *)
fun is_fin_label_hyp h =
  is_imp_only h andalso
  aconv (fst (dest_imp h)) ``fin = asm_opt_finalizer`` andalso
  can (find_term (same_const ``label_flow_own_ok``)) (snd (dest_imp h));
fun unconditional_label_flow t =
  let
    val (hs, c) = dest_imp t
    val hs_l = strip_conj hs
    val hits = filter is_fin_label_hyp hs_l
    val () = if length hits = 1 then () else raise Fail "label-flow hypothesis not as read"
  in
    mk_imp (list_mk_conj (map (fn h => if is_fin_label_hyp h then snd (dest_imp h) else h) hs_l), c)
  end;
fun focus_oracle obs kroot raw =
  ``\key. case ALOOKUP (^obs ++ ZIP (^kroot, ^raw)) key of NONE => (0w:bytes32) | SOME w => w``;
fun kroot_of acts ks_tab =
  ``FLAT (MAP (\e. FLAT (THE (FLOOKUP ^ks_tab ([],e))))
       (FST (SND (SND (SND (SND (THE (FLOOKUP ^acts []))))))))``;
fun selection_reserved own th =
  let
    val base = if own then unconditional_label_flow (concl th) else concl th
    val (hs, c) = dest_imp base
    val (evs, body) = strip_exists c
    fun ev n = valOf (List.find (fn v => fst (dest_var v) = n) evs)
    val (raw_slots, sites, unused, obs, acts, ks_tab) =
      (ev "raw_slots", ev "sites", ev "unused", ev "obs", ev "acts", ev "ks_tab")
    val (p, d, fn8, inst8, s8) = (ev "p", ev "d", ev "fn8", ev "inst8", ev "s8")
    val vs0 = valOf (List.find (fn v => fst (dest_var v) = "vs0") (free_vars base))
    val stage = valOf (List.find (fn v => fst (dest_var v) = "stage") (free_vars base))
    val es0 = valOf (List.find (fn v => fst (dest_var v) = "es0") (free_vars base))
    val slots = mk_var ("slots", type_of raw_slots)
    val runused = mk_var ("runused", type_of unused)
    val resv = mk_var ("resv", type_of obs)
    val raw = mk_var ("raw", type_of unused)
    val kroot = kroot_of acts ks_tab
    val orc = focus_oracle obs kroot raw
    val fill = ``\slot (w:bytes32). slot = NONE \/ slot = SOME w``
    val link = ``!fn inst t. raw_reachable ^vs0 (^stage 8) fn inst t ==>
                   ?p' d'. ev_reachable ^orc ^vs0 (^stage 8) p' d' fn inst
                             (t with vs_gas_readings := ^vs0.vs_gas_readings) /\
                           gas_ahead_agree ^orc p' d' fn t``
    val frontier = ``!gas_bb os.
        inv_memory_observation ^inst8.inst_opcode /\ ~in_revert_forward ^fn8 ^s8 /\
        lookup_block ^s8.vs_current_bb ^fn8.fn_blocks = SOME gas_bb ==>
        gas_ahead_agree ^orc ^p ^d ^fn8
          (^s8 with <|vs_gas_readings := ^s8.vs_gas_readings ++ gas_pad ^orc ^p ^d gas_bb ^s8;
                      vs_outcomes := os|>)``
    val added = list_mk_conj [
      ``^slots = MAP (ALOOKUP (^obs ++ ^resv)) ^kroot``,
      ``LENGTH ^slots = LENGTH ^sites``,
      ``PERM (MAP THE (FILTER IS_SOME ^slots) ++ ^runused) (gas_readings ^es0)``,
      ``!^raw. LIST_REL ^fill ^slots ^raw ==>
           LIST_REL ^fill ^raw_slots ^raw /\ ^link /\ ^frontier``]
  in close_tm (mk_imp (hs, list_mk_exists ([slots, runused, resv] @ evs,
       mk_conj (body, added)))) end;
val selection_reserved_text =
  selection_reserved false gasFocusWalkInventoryReplayTheory.focus_walk_stopped_selection;
val selection_reserved_own_text =
  selection_reserved true gasFocusWalkInventoryReplayTheory.focus_walk_stopped_selection_own;
(* The one-directional step: a filling of the reserved mask is a filling of
   the packet mask (ALOOKUP_APPEND: an observed key keeps its word). *)
val reserved_fill_packet_fill_text = ``
  !obs resv keys raw.
    LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
      (MAP (ALOOKUP (obs ++ resv)) keys) raw ==>
    LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
      (MAP (ALOOKUP obs) keys) raw``;

(* R62: shape (i).  The oracle producer names its oracle; the statement
   above it re-abstracts with the wave-form link; #15 unconditional along
   the selection's callers. *)
val producer_th = gasFocusWalkInventoryReplayTheory.focus_stopped_filling_replay_for;
val producer_named_text =
  let
    val t = concl producer_th
    val (hs, c) = dest_imp t
    val (named_arm, static_arm) = dest_disj c
    val (orc_v, body) = dest_exists named_arm
    val () = if fst (dest_var orc_v) = "orc" then () else raise Fail "producer: no ?orc"
    val orc = focus_oracle (var_named t "obs")
                (kroot_of (var_named t "acts") (var_named t "ks_tab")) (var_named t "raw")
    val body' = rhs (concl (QCONV (DEPTH_CONV BETA_CONV) (subst [orc_v |-> orc] body)))
  in close_tm (mk_imp (hs, mk_disj (body', static_arm))) end;
(* The one proof-side definition the three uses share (text only, not
   defined here). *)
val oracle_def_text =
  let
    val pt = concl producer_th
    val obs = var_named pt "obs"
    val raw = var_named pt "raw"
    val keys = mk_var ("keys", type_of (kroot_of (var_named pt "acts") (var_named pt "ks_tab")))
    val key = mk_var ("key", hd (snd (dest_type (type_of keys))))
    val f = mk_var ("focus_gas_oracle",
      list_mk_fun ([type_of obs, type_of keys, type_of raw], type_of key --> ``:bytes32``))
  in
    list_mk_forall ([obs, keys, raw],
      mk_eq (list_mk_comb (f, [obs, keys, raw]),
        ``\^key. case ALOOKUP (^obs ++ ZIP (^keys, ^raw)) ^key of NONE => 0w | SOME w => w``))
  end;
fun add_wave_gas t =
  let
    fun fix conj =
      let val (vs, b) = strip_forall conj in
        if not (is_imp_only b) then conj else
        let val (a, r) = dest_imp b in
          if not (is_app_of ``raw_reachable`` a) orelse not (is_exists r) then conj else
          let val (pd, ev) = strip_exists r
              val () = if length pd = 2 andalso is_app_of ``ev_reachable`` ev then ()
                       else raise Fail "stage-8 link not as read"
              val args = snd (strip_comb ev)
              val orc = hd args and fnv = el 6 args and st = last vs
              val gas = list_mk_icomb (prim_mk_const {Thy = "dftGasAheadDefs", Name = "gas_ahead_agree"}, [orc, el 1 pd, el 2 pd, fnv, st])
          in list_mk_forall (vs, mk_imp (a, list_mk_exists (pd, mk_conj (ev, gas)))) end
        end
      end
  in list_mk_conj (map fix (strip_conj t)) end;
val select_replay_own_named_text =
  let
    val t = unconditional_label_flow
              (concl gasFocusPrefixDriverTheory.focus_finalizer_select_replay_own)
    fun walk u =
      if is_exists u andalso fst (dest_var (fst (dest_exists u))) = "orc" then
        let val (v, b) = dest_exists u in mk_exists (v, add_wave_gas b) end
      else if is_abs u then let val (v, b) = dest_abs u in mk_abs (v, walk b) end
      else if is_comb u then mk_comb (walk (rator u), walk (rand u))
      else u
    val t' = walk t
    val () = if aconv t t' then raise Fail "select_replay_own: no stage-8 link" else ()
  in close_tm t' end;
val selected_replay_unconditional_text =
  close_tm (unconditional_label_flow (concl focus_finalizer_selected_request_replay_own));
val static_own_unconditional_text =
  close_tm (unconditional_label_flow
    (concl gasFocusStaticPrefixDriverTheory.focus_producer_finalizer_static_own));
val () = print_text "R62 definition text (not defined): the focus gas oracle" oracle_def_text;

val () = List.app (fn (l, t) =>
  if type_of t = bool andalso null (free_vars t) then print_text l t
  else raise Fail ("not a closed proposition: " ^ l))
  [("R53 least failing configuration on a joint trace", least_failing_text),
   ("R54 request_cut_codegen_setup lifted", setup_lifted_text),
   ("R55 request_cut_window_outcomes, frame outcome count", window_outcomes_generic_text),
   ("R56 R54 hypotheses at the deploy gas site", setup_lifted_deploy_text),
   ("R57 call correctness excuse arm from the general exit", call_correct_excuse_close_text),
   ("R58 focus_stopped_filling_replay_for, link with gas_ahead_agree", stopped_filling_text),
   ("R59 old: create_window_general third conjunct", window_size_third_old),
   ("R59 new: third conjunct with the size on the window pin", window_size_third_new),
   ("R59 create_window_general restated", window_general_new_text),
   ("R59 E after the change", E_new_text),
   ("R60 pinned size is the matched stage-7 create's size", size_link_text),
   ("R61 focus_walk_stopped_selection, reserved mask and gas link", selection_reserved_text),
   ("R61 focus_walk_stopped_selection_own, reserved mask and gas link", selection_reserved_own_text),
   ("R61 a filling of the reserved mask fills the packet mask", reserved_fill_packet_fill_text),
   ("R62 focus_stopped_filling_replay_for, oracle named", producer_named_text),
   ("R62 focus_finalizer_select_replay_own, wave-form link, #15 unconditional", select_replay_own_named_text),
   ("R62 focus_finalizer_selected_request_replay_own, #15 unconditional", selected_replay_unconditional_text),
   ("R62 focus_producer_finalizer_static_own, #15 unconditional", static_own_unconditional_text)];

(* R63: the size clause in the excuse's predicate (ruling S1/S4).  The
   window's predicate lowered_mem_fact eom ctx becomes
     \fn i u. lowered_mem_fact eom ctx fn i u /\ (X \/ inst_create_size_ok i u)
   with X one fixed proposition: a stage-7 reachable create whose size is
   over the limit, in the form oversized_create_walk takes. *)
fun strengthen_excuse X t =
  let
    fun is_old u =
      is_comb u andalso
      (case strip_comb u of
         (c, [M, _, _]) => same_const c ``create_halt_exempt`` andalso
                           is_comb M andalso same_const (fst (strip_comb M)) ``lowered_mem_fact``
       | _ => false)
    fun new_M M =
      let val [f, i, u] = map (fn (n, ty) => mk_var (n, ty))
            (zip ["fn'", "i", "u"] (fst (strip_fun (type_of M))))
      in list_mk_abs ([f, i, u],
           mk_conj (list_mk_comb (M, [f, i, u]),
                    mk_disj (X, ``inst_create_size_ok ^i ^u``))) end
    fun walk u =
      if is_old u then
        let val (c, [M, fnv, s]) = strip_comb u in list_mk_comb (c, [new_M M, fnv, s]) end
      else if is_comb u then mk_comb (walk (rator u), walk (rand u))
      else if is_abs u then let val (v, b) = dest_abs u in mk_abs (v, walk b) end
      else u
  in changed t (walk t) end;

val X_dft = ``?f j u. raw_reachable (vs' with vs_gas_readings := rds) C f j u /\
                      MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u``;
val wave_witness_size_text =
  strengthen_excuse X_dft (concl dftWaveStaticGasContractTheory.dft_ctx_replay_gas_wave_witness);
val X_pipeline = ``
  ?pre supply entry stage gs f j u.
    run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
    stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
    (!k. k < LENGTH o1_fn_passes ==>
      ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
    (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
    (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
    stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
    raw_reachable (vs_out with vs_gas_readings := gs) (stage 7) f j u /\
    MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u``;
val pipeline_root_size_text = strengthen_excuse X_pipeline pipeline_root_free_text;
val pipeline_plain_size_text = strengthen_excuse X_pipeline pipeline_plain_free_text;
(* At the tops X is refuted (oversized_create_walk, then the tops' source
   size facts), so the gas site takes the predicate with X dropped. *)
val site_mem_inv_size_text = ``
  mem_inv (\ctx fn inst s.
     create_halt_exempt (\fn' i u. lowered_mem_fact eom ctx fn' i u /\ inst_create_size_ok i u) fn s \/
     lowered_mem_fact eom ctx fn inst s) unit.cu_context vs0``;
val () = List.app (uncurry print_text)
  [("R63 X at DFT (free in the wave witness's C vs' rds)", X_dft),
   ("R63 dft_ctx_replay_gas_wave_witness, size clause in the excuse predicate", wave_witness_size_text),
   ("R63 X at the pipeline (free in rpolicy unit out vs_out)", X_pipeline),
   ("R63 pipeline root, third case with X", pipeline_root_size_text),
   ("R63 plain pipeline theorem, third case with X", pipeline_plain_size_text),
   ("R63 gas site's mem_inv hypothesis, X weakened at the top", site_mem_inv_size_text)];

(* R64: the exit lemma beside the producer chain, with the label-flow
   hypothesis unconditional as on focus_finalizer_select_replay_own. *)
val own_exit_unconditional_text =
  close_tm (unconditional_label_flow (concl focus_producer_finalizer_own_exit));
val () = print_text "R64 focus_producer_finalizer_own_exit, #15 unconditional"
  own_exit_unconditional_text;

(* R65 (F4+S3): the core restated in place.  The window predicate carries
   the size clause; its other disjunct is the scheduled-above stage-7
   create, in the frontier form #192 negates, with its size over the limit.
   The frozen text follows by create_halt_exempt_mono. *)
fun scheduled_above_oversized core_tm = let
    val [orc, s, C, p, d, fnt, inst, t] =
      map (var_named core_tm) ["orc", "s", "C", "p", "d", "fn'", "inst", "t"]
  in ``?fn7 bb create stop n.
         ^fnt = dft_fn fn7 /\ stop.vs_current_bb = ^t.vs_current_bb /\
         lookup_block stop.vs_current_bb fn7.fn_blocks = SOME bb /\
         get_instruction bb (SUC stop.vs_inst_idx + n) = SOME ^inst /\
         ev_reachable ^orc ^s ^C ^p ^d fn7 create stop /\
         MEM create.inst_opcode [CREATE; CREATE2] /\
         ~inst_create_size_ok create stop`` end;
val core_tm = concl dftCreateHaltCoreTheory.dft_create_halt_core;
val core_size_text = close_tm (strengthen_excuse (scheduled_above_oversized core_tm) core_tm);
val under_requests_tm = concl dftWaveStaticMemoryInvTheory.lowered_inv_under_requests;
val under_requests_size_text =
  close_tm (strengthen_excuse (scheduled_above_oversized under_requests_tm) under_requests_tm);
val exempt_mono_text = ``
  !M1 M2 fn s.
    (!bb. MEM bb fn.fn_blocks ==> EVERY inst_wf bb.bb_instructions) /\
    (!f i u. M1 f i u ==> M2 f i u) /\ create_halt_exempt M1 fn s ==>
    create_halt_exempt M2 fn s``;
val () = List.app (uncurry print_text)
  [("R65 dft_create_halt_core restated: size clause, scheduled-above create exported", core_size_text),
   ("R65 lowered_inv_under_requests restated the same way", under_requests_size_text),
   ("R65 create_halt_exempt_mono (missing; the frozen core follows by it)", exempt_mono_text)];

(* R67: step A, the top-side drop of X (rulings 41e70353, 2ad8ea69), and
   the facts under it.  Fact 1 sits beside create_halt_exempt's lemmas; the
   no-create branch consumes it at the output context. *)
val exempt_has_create_text = ``
  !M fn s. create_halt_exempt M fn s ==>
    ?i. MEM i (fn_insts fn) /\ MEM i.inst_opcode [CREATE; CREATE2]``;
val no_create_drop_text = ``
  !M1 M2 L ctx vs.
    (!fn inst. MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) ==>
       inst.inst_opcode <> CREATE /\ inst.inst_opcode <> CREATE2) /\
    mem_inv (\ctx fn inst s. create_halt_exempt (M1 ctx) fn s \/ L ctx fn inst s) ctx vs ==>
    mem_inv (\ctx fn inst s. create_halt_exempt (M2 ctx) fn s \/ L ctx fn inst s) ctx vs``;
val pre_walk_clip_text = ``
  o1_ctx_shape C /\ o1_pre_walk_inv D C v /\
  mem_inv (\ctx fn i s. inst_dload_in_section i s /\
    s.vs_code = v.vs_code /\ s.vs_data_section = v.vs_data_section) C v /\
  v.vs_outcomes = short ++ tail ==>
  (?lo. fixed_region_reserved lo C /\
        raw_safe_rq_upto D lo (LENGTH short + LENGTH v.vs_requests) C v) /\
  o1_pre_walk_inv D C (v with vs_outcomes := short)``;
local
  val vs_out = valOf (List.find (fn v => fst (dest_var v) = "vs_out") (free_vars X_pipeline))
  val unit_v = valOf (List.find (fn v => fst (dest_var v) = "unit") (free_vars X_pipeline))
  val out_v = valOf (List.find (fn v => fst (dest_var v) = "out") (free_vars X_pipeline))
  val third_old = ``
    mem_inv (\ctx fn inst s. create_halt_exempt (lowered_mem_fact eom ctx) fn s \/
                             lowered_mem_fact eom ctx fn inst s) out.po_unit.cu_context vs_out``
  val third_X = strengthen_excuse X_pipeline third_old
  val site_vs0 = valOf (List.find (fn v => fst (dest_var v) = "vs0") (free_vars site_mem_inv_size_text))
  fun at u o' vs t = subst [unit_v |-> u, out_v |-> o', vs_out |-> vs, site_vs0 |-> vs] t
  val vs = ``vs:venom_state``
  (* a constant named tops is in scope here; the tops' own variable name is kept *)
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
  val site_out = subst [``unit:compilation_unit`` |-> ``out.po_unit``] site_mem_inv_size_text
  val site_dout = subst [``unit:compilation_unit`` |-> ``dout.po_unit``] site_mem_inv_size_text
in
  val call_step_a_text = close_tm (mk_imp (mk_conj (call_hyps, at unit_v out_v vs third_X),
                                           at unit_v out_v vs site_out))
  val deploy_step_a_text = close_tm (mk_imp (mk_conj (deploy_hyps,
                                       at ``dunit:compilation_unit`` ``dout:pipeline_output`` vs third_X),
                                     at ``dunit:compilation_unit`` ``dout:pipeline_output`` vs site_dout))
end;
val () = List.app (fn (l, t) =>
  if type_of t = bool andalso null (free_vars t) then print_text l t
  else raise Fail ("not a closed proposition: " ^ l))
  [("R67 fact 1 create_halt_exempt_has_create (createHaltRun, beside the definition's lemmas)",
    close_tm exempt_has_create_text),
   ("R67 its consumer: the no-create branch drops any excuse predicate", no_create_drop_text),
   ("R67 create_size_pre_walk_clip restated in place (exports its lo with raw_safe_rq_upto, no longer local)",
    close_tm pre_walk_clip_text),
   ("R67 step A, call top: third case with X gives the site hypothesis", call_step_a_text),
   ("R67 step A, deploy top: third case with X gives the site hypothesis", deploy_step_a_text)];

Theorem no_create_drop_from_fact:
  ^(mk_imp (exempt_has_create_text, no_create_drop_text))
Proof
  rpt strip_tac >> fs[mem_inv_raw_reachable] >> rpt strip_tac >>
  `MEM fn' ctx.ctx_functions` by metis_tac[contextRawReachableTheory.raw_reachable_members] >>
  `~create_halt_exempt (M1 ctx) fn' s` by
    (strip_tac >> qpat_x_assum `!M fn s. create_halt_exempt M fn s ==> _` drule >>
     strip_tac >> fs[] >> metis_tac[]) >>
  metis_tac[]
QED

(* R67: the gas site's pinned size line.  From a halting run whose
   predicate carries inst_create_size_ok, the pinned run of
   create_halt_run_pin with its size bounded: the supplier's pinned_size
   conjunct at M := the window predicate and pad = [] (E's form, by APPEND_NIL). *)
val pin_size_text =
  let
    val pad_v = valOf (List.find (fn v => fst (dest_var v) = "pad") (free_vars pinned_size))
    val pinned0 = rhs (concl (PURE_REWRITE_CONV [listTheory.APPEND_NIL]
                    (subst [pad_v |-> ``[]:bytes32 list``] pinned_size)))
    val (qs, body) = strip_exists pinned0
    val (run, szb) = dest_conj body
    val (c, [P, f0, bb0, j0, tv0, st0]) = strip_comb run
    val (pvs, pb) = strip_abs P
    val (Mb, pin) = dest_conj pb
    val M = mk_var ("M", type_of (list_mk_abs (pvs, Mb)))
    val tv = mk_var ("tv", type_of tv0)
    val s = mk_var ("s", type_of st0)
    val P' = list_mk_abs (pvs, mk_conj (list_mk_comb (M, pvs), pin))
    val Mok = list_mk_abs (pvs, mk_conj (list_mk_comb (M, pvs),
                ``inst_create_size_ok ^(el 2 pvs) ^(el 3 pvs)``))
    val concl' = list_mk_exists (qs, mk_conj (list_mk_comb (c, [P', f0, bb0, j0, tv, s]), szb))
    val t = close_tm (mk_imp (mk_conj (``EVERY inst_wf ^bb0.bb_instructions``,
                                       list_mk_comb (c, [Mok, f0, bb0, j0, tv, s])), concl'))
    val back = beta_norm (subst [M |-> list_mk_abs (pvs, Mb), tv |-> tv0, s |-> st0] concl')
  in if aconv back pinned0 then t else raise Fail "pin size line does not give pinned_size" end;
val () = print_text "R67 create_halt_run_pin_size (new, createHaltRunPin beside create_halt_run_pin)"
  pin_size_text;

(* R68 (F4 whole): the core also names its selected create in both of its
   cases, with the window's halting index at that create's stage-8
   position.  Abort is in the frontier form #192 negates; OK carries the
   request count at k, the form window_exit_request_agrees takes. *)
fun with_selected_create core_tm text =
  let
    val [orc, s, C, p, d, fnt, inst, t, k] =
      map (var_named core_tm) ["orc", "s", "C", "p", "d", "fn'", "inst", "t", "k"]
    fun is_target u =
      is_exists u andalso
      (let val (_, b) = dest_exists u
       in is_conj b andalso
          same_const (fst (strip_comb (snd (dest_conj b)))) ``create_halt_exempt`` end)
    fun add u =
      let
        val (bbv, b) = dest_exists u
        val (look, ex) = dest_conj b
        val (_, [M, _, st]) = strip_comb ex
        val sel = ``?j fn7 bb7 c sr q.
          create_halt_run ^M ^fnt ^bbv j {} ^st /\ get_instruction ^bbv j = SOME c /\
          ^fnt = dft_fn fn7 /\ sr.vs_current_bb = ^t.vs_current_bb /\
          lookup_block sr.vs_current_bb fn7.fn_blocks = SOME bb7 /\
          get_instruction bb7 (SUC sr.vs_inst_idx + q) = SOME ^inst /\
          ev_reachable ^orc ^s ^C ^p ^d fn7 c sr /\ MEM c.inst_opcode [CREATE; CREATE2] /\
          LENGTH sr.vs_requests <= ^k /\
          (ev_step ^orc ^p ^d 0 ^C c sr = Abort ExHalt_abort (halt_state (set_returndata [] sr)) \/
           LENGTH sr.vs_requests = ^k /\
           ?u. ev_step ^orc ^p ^d 0 ^C c sr = OK u /\ ^k < LENGTH u.vs_requests)``
      in mk_exists (bbv, list_mk_conj [look, ex, sel]) end
    fun walk u =
      if is_target u then add u
      else if is_comb u then mk_comb (walk (rator u), walk (rand u))
      else if is_abs u then let val (v, b) = dest_abs u in mk_abs (v, walk b) end
      else u
  in changed text (walk text) end;
val core_selected_text = with_selected_create core_tm core_size_text;
val under_requests_selected_text = with_selected_create under_requests_tm under_requests_size_text;

(* The consumer at the endpoint: with the stage-7 cover and #192's
   negation, the selected create is in its OK case, in the shape of
   window_exit_request_agrees's hypotheses on y, sy, u7. *)
val endpoint_sel_hyp = ``
  fn8 = dft_fn fn7 /\ sr.vs_current_bb = s8.vs_current_bb /\
  lookup_block sr.vs_current_bb fn7.fn_blocks = SOME bb7 /\
  get_instruction bb7 (SUC sr.vs_inst_idx + q) = SOME inst8 /\
  ev_reachable orc vs0 C7 p d fn7 c sr /\ MEM c.inst_opcode [CREATE; CREATE2] /\
  LENGTH sr.vs_requests <= k /\
  (ev_step orc p d 0 C7 c sr = Abort ExHalt_abort (halt_state (set_returndata [] sr)) \/
   LENGTH sr.vs_requests = k /\
   ?u. ev_step orc p d 0 C7 c sr = OK u /\ k < LENGTH u.vs_requests)``;
val endpoint_ok_arm_text = ``
  ^endpoint_sel_hyp /\ ~vs0.vs_call_ctx.cc_static /\
  (!a b f i u. ev_reachable orc vs0 C7 a b f i u /\ LENGTH u.vs_requests <= k ==>
     ?ws. raw_reachable v7 C7 f i (u with vs_gas_readings := ws)) /\
  ~(~vs0.vs_call_ctx.cc_static /\
    ?fn7 bb create stop n ws.
      fn8 = dft_fn fn7 /\ stop.vs_current_bb = s8.vs_current_bb /\
      lookup_block stop.vs_current_bb fn7.fn_blocks = SOME bb /\
      get_instruction bb (SUC stop.vs_inst_idx + n) = SOME inst8 /\
      raw_reachable v7 C7 fn7 create (stop with vs_gas_readings := ws) /\
      ev_reachable orc vs0 C7 p d fn7 create stop /\
      MEM create.inst_opcode [CREATE; CREATE2] /\
      ev_step orc p d 0 C7 create stop =
        Abort ExHalt_abort (halt_state (set_returndata [] stop))) ==>
  ?u7. LENGTH sr.vs_requests = k /\ ev_step orc p d 0 C7 c sr = OK u7 /\
       k < LENGTH u7.vs_requests``;

(* F3: the walk's end is determined by its start (the real path lies in
   both runs; one aborts at the earlier index where the other steps OK). *)
val halt_run_end_text = ``
  !M1 M2 fn bb j1 j2 tv1 tv2 s.
    create_halt_run M1 fn bb j1 tv1 s /\ create_halt_run M2 fn bb j2 tv2 s ==> j1 = j2``;
(* Its consumer at the endpoint: the guard's run (#198) and the core's
   window carried to stage 9 at the same start state end together. *)
val halt_run_end_use_text = ``
  create_halt_run (lowered_mem_fact eom C9) fn9 bb j' {}
    (s9 with <|vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes;
               vs_gas_readings := s9.vs_gas_readings ++ excused_pad|>) /\
  create_halt_run M fn9 bb j {}
    (s9 with <|vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes;
               vs_gas_readings := s9.vs_gas_readings ++ excused_pad|>) ==> j' = j``;
val () = List.app (fn (l, t) =>
  if type_of t = bool andalso null (free_vars t) then print_text l t
  else raise Fail ("not a closed proposition: " ^ l))
  [("R68 dft_create_halt_core restated: size clause and the selected create, one text", core_selected_text),
   ("R68 lowered_inv_under_requests restated the same way", under_requests_selected_text),
   ("R68 endpoint consumer: the selected create's OK case", close_tm endpoint_ok_arm_text),
   ("R68 F3 create_halt_run_end_unique (createHaltRun)", halt_run_end_text),
   ("R68 F3 consumer at the endpoint", close_tm halt_run_end_use_text)];

Theorem endpoint_selected_ok_arm:
  ^endpoint_ok_arm_text
Proof
  strip_tac >> fs[] >> metis_tac[]
QED

Theorem halt_run_end_use:
  ^(mk_imp (inst (map (fn ty => ty |-> ``:ir_function``) (type_vars_in_term halt_run_end_text))
             halt_run_end_text, halt_run_end_use_text))
Proof
  rpt strip_tac >> res_tac >> simp[]
QED

(* F2: the two guard lemmas as on the worker branch, then restated once:
   the excuse disjunct gains the failing memory fact and names the input
   pad in place of ?pad. *)
val retained_guard_worker_text = ``
  (cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  inst_shape_ok inst8 /\ inst8.inst_opcode <> DRET /\ ~in_revert_forward fn9 s9 /\
  LENGTH s9.vs_requests <= k /\
  (!r. MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end ==> eom <= r.sr_spill_base /\
    r.sr_spill_end <= w2n s9.vs_initial_fmp) /\
  mem_inv (\ctx fn i s. LENGTH s.vs_requests <= k ==> lowered_mem_fact eom ctx fn i s) C7 v7 /\
  (inv_memory_observation inst8.inst_opcode ==>
    ?ws. raw_reachable v7 C7 fn7 inst8 (u with vs_gas_readings := ws) /\
      ~in_revert_forward fn7 u /\
      fn8 = dft_fn fn7 /\ u.vs_current_bb = s8.vs_current_bb /\
      ev_reachable orc initial C7 p d fn7 inst8 u /\
      ev_reachable orc initial C8 p d fn8 inst8 (s8 with vs_gas_readings := initial.vs_gas_readings))) /\
  (~in_static_abort_prefix fn9 s9 ==>
    lowered_mem_ok eom (w2n s9.vs_initial_fmp) C9 fn9 inst9 s9 \/
    create_halt_exempt (lowered_mem_fact eom C9) fn9
      (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>)) ==>
  ((decode_read_at fn7 inst8 u \/ decode_read_at fn9 inst9 s9 \/
    source_memory_reads_disjoint cpl inst9 s9) /\
   context_source_memory_writes_disjoint cpl inst9 s9) \/
  (?pad. ~in_static_abort_prefix fn9 s9 /\
    create_halt_exempt (lowered_mem_fact eom C9) fn9
      (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>))``;

val frontier_guards_worker_text = ``
  (cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  EVERY wf_function C8.ctx_functions /\ raw_reachable initial C8 fn8 inst8 s8 /\
  inst_shape_ok inst8 /\ inst8.inst_opcode <> DRET /\ ~in_revert_forward fn9 s9 /\
  LENGTH s9.vs_requests <= k /\
  (!r. MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end ==> eom <= r.sr_spill_base /\
    r.sr_spill_end <= w2n s9.vs_initial_fmp) /\
  mem_inv (\ctx fn i s. LENGTH s.vs_requests <= k ==> lowered_mem_fact eom ctx fn i s) C7 v7 /\
  (guarded ==> code_end_offset_ok
    (\ctx fn i s. raw_reachable v7 ctx fn i s /\ LENGTH s.vs_requests <= k) C7) /\
  (!off. FLOOKUP lo "code_end" = SOME off ==>
    FLOOKUP initial.vs_labels "code_end" = SOME (n2w off)) /\
  (inv_memory_observation inst8.inst_opcode /\ ~in_revert_forward fn8 s8 ==>
    (((?fn7 u ws. raw_reachable v7 C7 fn7 inst8 (u with vs_gas_readings := ws) /\
      ~in_revert_forward fn7 u /\ fn8 = dft_fn fn7 /\
      u.vs_current_bb = s8.vs_current_bb /\ ev_reachable orc initial C7 p d fn7 inst8 u) \/
     (in_static_abort_prefix fn8 s8 /\ !p d fn i t. ev_reachable orc initial C7 p d fn i t ==>
       ?ws. raw_reachable v7 C7 fn i (t with vs_gas_readings := ws))) \/
     (~initial.vs_call_ctx.cc_static /\ ?fn7 bb create s n ws.
       fn8 = dft_fn fn7 /\ s.vs_current_bb = s8.vs_current_bb /\
       lookup_block s.vs_current_bb fn7.fn_blocks = SOME bb /\
       get_instruction bb (SUC s.vs_inst_idx + n) = SOME inst8 /\
       raw_reachable v7 C7 fn7 create (s with vs_gas_readings := ws) /\
       ev_reachable orc initial C7 p d fn7 create s /\
       MEM create.inst_opcode [CREATE; CREATE2] /\
       ev_step orc p d 0 C7 create s =
         Abort ExHalt_abort (halt_state (set_returndata [] s)))) /\
    ev_reachable orc initial C8 p d fn8 inst8 (s8 with vs_gas_readings := initial.vs_gas_readings)) /\
  ((inst9.inst_opcode <> INVOKE /\
     ?post. step_inst 0 C9 inst9 s9 = Halt post \/
            ?a. step_inst 0 C9 inst9 s9 = Abort a post) \/
   (~source_memory_reads_disjoint cpl inst9 s9 \/
    ~context_source_memory_writes_disjoint cpl inst9 s9) \/
   (guarded /\ ?dst x sz src off.
     inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
     code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
     FLOOKUP lo "code_end" = SOME off /\
     ~(w2n (src - n2w off) < dimword (:256) DIV 2)))) /\
  (~in_static_abort_prefix fn9 s9 ==>
   lowered_mem_ok eom (w2n s9.vs_initial_fmp) C9 fn9 inst9 s9 \/
   create_halt_exempt (lowered_mem_fact eom C9) fn9
     (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>)) ==>
  ((inv_memory_observation inst9.inst_opcode /\ in_static_abort_prefix fn8 s8 /\
   !p d fn i t. ev_reachable orc initial C7 p d fn i t ==>
     ?ws. raw_reachable v7 C7 fn i (t with vs_gas_readings := ws)) \/
  (context_source_memory_writes_disjoint cpl inst9 s9 /\
   ((~source_memory_reads_disjoint cpl inst9 s9 /\
     ((?fn7 u ws. raw_reachable v7 C7 fn7 inst8 (u with vs_gas_readings := ws) /\
       ~in_revert_forward fn7 u /\ fn8 = dft_fn fn7 /\
       u.vs_current_bb = s8.vs_current_bb /\ ev_reachable orc initial C7 p d fn7 inst8 u /\
       decode_read_at fn7 inst8 u) \/ decode_read_at fn9 inst9 s9)) \/
    (source_memory_reads_disjoint cpl inst9 s9 /\ inst9.inst_opcode <> INVOKE /\
     ?post. step_inst 0 C9 inst9 s9 = Halt post \/
            ?a. step_inst 0 C9 inst9 s9 = Abort a post)))) \/
  (?pad. ~in_static_abort_prefix fn9 s9 /\
    create_halt_exempt (lowered_mem_fact eom C9) fn9
      (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>))``;

fun failing9 base = ``
  ~lowered_mem_ok ^(var_named base "eom") (w2n ^(var_named base "s9").vs_initial_fmp)
    ^(var_named base "C9") ^(var_named base "fn9") ^(var_named base "inst9") ^(var_named base "s9")``;

(* The excuse names the input pad and carries the failing memory fact. *)
fun failing_excused9 base = ``
  ~in_static_abort_prefix ^(var_named base "fn9") ^(var_named base "s9") /\
  ^(failing9 base) /\ ^(padded_exempt9 base)``;

fun restate_excuse t =
  let
    val (hyps, goal) = dest_imp t
    val (main, excuse) = dest_disj goal
  in
    if aconv excuse (mk_exists (pad_named "pad", excused9 t))
    then mk_imp (hyps, mk_disj (main, failing_excused9 t))
    else raise Fail "excuse disjunct is not ?pad. excused9"
  end;

val retained_guard_new_text = restate_excuse retained_guard_worker_text;
val frontier_guards_new_text = restate_excuse frontier_guards_worker_text;

(* createFrontierGuardCallerCheck's text over the restated pair. *)
val retained_guard_new_result = snd (dest_imp retained_guard_new_text);
val frontier_guard_decode_case_new_text = ``
  ^retained_guard_new_result /\
  ~decode_read_at fn7 inst8 u /\ ~source_memory_reads_disjoint cpl inst9 s9 ==>
  ^(snd (dest_imp frontier_guards_new_text)) \/ ^(snd (dest_disj retained_guard_new_result))``;

(* createObservationCallerChecks' retained_guard_local_text, built as that
   check builds it with its excuse moved the same way. *)
val retained_guard_local_new_text =
  let
    val base = ``
  cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  inst_shape_ok inst8 /\ inst8.inst_opcode <> DRET /\ ~in_revert_forward fn9 s9 /\
  LENGTH s9.vs_requests <= k /\
  (!r. MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end ==> eom <= r.sr_spill_base /\
    r.sr_spill_end <= w2n s9.vs_initial_fmp) /\
  mem_inv (\ctx fn i s. LENGTH s.vs_requests <= k ==> lowered_mem_fact eom ctx fn i s) C7 v7 /\
  (inv_memory_observation inst8.inst_opcode ==>
    ?ws. raw_reachable v7 C7 fn7 inst8 (u with vs_gas_readings := ws) /\
      ~in_revert_forward fn7 u /\
      fn8 = dft_fn fn7 /\ u.vs_current_bb = s8.vs_current_bb /\
      ev_reachable orc initial C7 p d fn7 inst8 u /\
      ev_reachable orc initial C8 p d fn8 inst8 (s8 with vs_gas_readings := initial.vs_gas_readings)) ==>
  (decode_read_at fn7 inst8 u \/ source_memory_reads_disjoint cpl inst9 s9) /\
  context_source_memory_writes_disjoint cpl inst9 s9``
    val (hyps, goal) = dest_imp base
    val (read_guard, writes) = dest_conj goal
    val (source_decode, disjoint) = dest_disj read_guard
    val scheduled_decode = ``decode_read_at
      ^(var_named base "fn9") ^(var_named base "inst9") ^(var_named base "s9")``
    val guard = mk_conj (list_mk_disj [source_decode, scheduled_decode, disjoint], writes)
  in
    mk_imp (mk_conj (hyps, local_evidence9 base),
            mk_disj (guard, failing_excused9 base))
  end;

val () = if aconv retained_guard_local_new_text retained_guard_new_text then ()
  else raise Fail "caller check text differs from the restated retained guard";

val () = List.app (fn (l, t) => print_text l (close_tm t))
  [("F2 request_cut_retained_memory_guard restated", retained_guard_new_text),
   ("F2 request_cut_frontier_guards_reloc restated", frontier_guards_new_text),
   ("F2 frontier_guard_stage9_decode_case over the restated pair", frontier_guard_decode_case_new_text)];

(* Each restated guard gives back its worker-branch conclusion. *)
val new_gives_worker_tac =
  disch_then (fn new => disch_then (fn hyps => mp_tac (MP new hyps))) >>
  disch_then (DISJ_CASES_THEN2 (fn main => disj1_tac >> ACCEPT_TAC main)
    (fn excuse => disj2_tac >> strip_assume_tac excuse >> qexists_tac `pad` >>
                  asm_rewrite_tac[]));

Theorem retained_guard_new_gives_worker:
  ^(mk_imp (retained_guard_new_text, retained_guard_worker_text))
Proof
  new_gives_worker_tac
QED

Theorem frontier_guards_new_gives_worker:
  ^(mk_imp (frontier_guards_new_text, frontier_guards_worker_text))
Proof
  new_gives_worker_tac
QED

Theorem frontier_guard_decode_case_new:
  ^frontier_guard_decode_case_new_text
Proof
  strip_tac >> Cases_on `decode_read_at fn9 inst9 s9` >> metis_tac[]
QED

(* Stage-9 tie: the CFG transport of the pinned window, as on the worker
   branch, then with the window's create kept at index j. *)
val pinned_window_cfg_norm_worker_text = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C8 C9 /\
  o1_ctx_shape C8 /\ EVERY wf_ssa C8.ctx_functions /\
  cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  LENGTH s8.vs_requests <= k /\ ~s8.vs_call_ctx.cc_static /\
  lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb8 /\
  create_halt_run
    (\fn i st. lowered_mem_fact eom C8 fn i st /\
       (st.vs_inst_idx = j ==> st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn8 bb8 j {}
    (s8 with <|vs_gas_readings := s8.vs_gas_readings ++ pad;
               vs_outcomes := TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes|>)
  ==>
  ?bb9. lookup_block s9.vs_current_bb fn9.fn_blocks = SOME bb9 /\
    create_halt_run
      (\fn i st. lowered_mem_fact eom C9 fn i st /\
         (st.vs_inst_idx = j ==> st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
      fn9 bb9 j {}
      (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>)``;

val window_create_kept = ``
  !c. get_instruction bb8 j = SOME c /\ MEM c.inst_opcode [CREATE; CREATE2] ==>
      get_instruction bb9 j = SOME c``;

val pinned_window_cfg_norm_new_text =
  let
    val (hyps, goal) = dest_imp pinned_window_cfg_norm_worker_text
    val (bb9, body) = dest_exists goal
  in
    mk_imp (hyps, mk_exists (bb9, mk_conj (body, window_create_kept)))
  end;

val () = print_text "tie request_cut_pinned_window_cfg_norm restated: the window's create stays at j"
  (close_tm pinned_window_cfg_norm_new_text);

Theorem pinned_window_cfg_norm_new_gives_worker:
  ^(mk_imp (pinned_window_cfg_norm_new_text, pinned_window_cfg_norm_worker_text))
Proof
  disch_then (fn new => disch_then (fn hyps =>
    strip_assume_tac (MP new hyps))) >>
  qexists_tac `bb9` >> conj_tac >> first_assum ACCEPT_TAC
QED

(* The pre-walk clip exports the lo its invariant holds at, and the
   oversized-create walk takes that lo (the deploy top's is imm_len).  The
   walk's own proof changes in three places: both instantiations keep lo,
   and the rebuilt row-0 invariant takes lo with fixed_region_reserved lo
   (stage 0) from the pre-walk stages keeping ctx_global_reserved. *)
val walk_0_tm = concl o1CreateSizeTransportTheory.oversized_create_walk;
val oversized_create_walk_lo_text =
  let
    val (vs, body) = strip_forall walk_0_tm
    val D = valOf (List.find (fn v => fst (dest_var v) = "D") vs)
    val vi = valOf (List.find (fn v => fst (dest_var v) = "vi") vs)
    val k = valOf (List.find (fn v => fst (dest_var v) = "k") vs)
    val unit_v = valOf (List.find (fn v => fst (dest_var v) = "unit") vs)
    val lo = mk_var ("lo", ``:num``)
    val old = ``raw_safe_rq_upto ^D 0 ^k ^unit_v.cu_context ^vi``
    val new = ``fixed_region_reserved ^lo ^unit_v.cu_context /\
                raw_safe_rq_upto ^D ^lo ^k ^unit_v.cu_context ^vi``
    val body' = subst [old |-> new] body
  in
    if aconv body' body then raise Fail "walk: raw_safe_rq_upto at 0 not found"
    else list_mk_forall (vs @ [lo], body')
  end;

val () = print_text "oversized_create_walk restated at the clip's lo" oversized_create_walk_lo_text;

Theorem oversized_create_walk_lo_gives_0:
  ^(mk_imp (oversized_create_walk_lo_text, walk_0_tm))
Proof
  disch_then (fn th => rpt gen_tac >> strip_tac >>
    mp_tac (Q.INST [`lo` |-> `0`] (SPEC_ALL th))) >>
  impl_tac
  >- (REWRITE_TAC [ptrDisciplineTheory.fixed_region_reserved_def, prim_recTheory.NOT_LESS_0] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

(* The selection's link to the stage-8 run in the covered form (ruling of
   12:30): the agreement holds only at GAS reads the tape still covers,
   spelled as gas_pad_agree's hypothesis.  Three texts move: the link in
   both R61 selection forms, the wave conjuncts of R62's
   focus_finalizer_select_replay_own, and the last hypothesis of R63's wave
   witness.  X3, the frontier agreement at the padded state, stays. *)
fun covered_agree orc p d fnv t = ``
  !bb' m.
    lookup_block ^t.vs_current_bb ^fnv.fn_blocks = SOME bb' /\
    ^t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
    (EL m bb'.bb_instructions).inst_opcode = GAS /\
    EVERY (\i. i.inst_opcode <> INVOKE)
      (TAKE (m - ^t.vs_inst_idx) (DROP ^t.vs_inst_idx bb'.bb_instructions)) /\
    LENGTH (FILTER (\i. i.inst_opcode = GAS)
      (TAKE (m - ^t.vs_inst_idx) (DROP ^t.vs_inst_idx bb'.bb_instructions))) <
      LENGTH ^t.vs_gas_readings ==>
    ^orc (^p, ^d, (EL m bb'.bb_instructions).inst_id) =
    case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                 (TAKE (m - ^t.vs_inst_idx) (DROP ^t.vs_inst_idx bb'.bb_instructions))))
              ^t.vs_gas_readings of
      [] => 0w
    | r :: _ => r``;

val gas_agree_vars =
  snd (strip_comb (lhs (concl (SPEC_ALL dftGasAheadDefsTheory.gas_ahead_agree_def))));

Theorem gas_ahead_agree_covered:
  ^(let val [o', p, d, f, t] = gas_agree_vars in
      list_mk_forall (gas_agree_vars,
        mk_imp (list_mk_comb (``gas_ahead_agree``, gas_agree_vars), covered_agree o' p d f t))
    end)
Proof
  simp[dftGasAheadDefsTheory.gas_ahead_agree_def]
QED

(* The link shape: ev_reachable ... /\ gas_ahead_agree orc p d fn t. *)
fun cover_links t =
  let
    val n = ref 0
    fun walk u =
      if is_conj u andalso is_app_of ``ev_reachable`` (fst (dest_conj u)) andalso
         is_app_of ``gas_ahead_agree`` (snd (dest_conj u)) then
        let val (ev, g) = dest_conj u
            val [o', p, d, f, s] = snd (strip_comb g)
        in n := !n + 1; mk_conj (ev, covered_agree o' p d f s) end
      else if is_comb u then mk_comb (walk (rator u), walk (rand u))
      else if is_abs u then let val (v, b) = dest_abs u in mk_abs (v, walk b) end
      else u
    val t' = walk t
  in (t', !n) end;

fun covered_text label expected t =
  let val (t', n) = cover_links t in
    if n = expected then t'
    else raise Fail (label ^ ": " ^ Int.toString n ^ " links, expected " ^ Int.toString expected)
  end;

val selection_covered_text = covered_text "selection" 1 selection_reserved_text;
val selection_covered_own_text = covered_text "selection_own" 1 selection_reserved_own_text;
val select_replay_own_covered_text = covered_text "select_replay_own" 1 select_replay_own_named_text;
val wave_witness_covered_text = covered_text "wave witness" 1 wave_witness_size_text;

(* Monotone rewriting of the link: a derivation of |- a ==> b by the
   shared structure, where at each place the two subterms agree or the old
   link gives the covered one. *)
fun mono a b =
  if aconv a b then DISCH a (ASSUME a)
  else if is_app_of ``gas_ahead_agree`` a then PART_MATCH lhand gas_ahead_agree_covered a
  else if is_exists a then
    let val (x, a1) = dest_exists a
        val b1 = subst [fst (dest_exists b) |-> x] (snd (dest_exists b))
    in DISCH a (CHOOSE (x, ASSUME a) (EXISTS (b, x) (MP (mono a1 b1) (ASSUME a1)))) end
  else if is_forall a then
    let val (x, a1) = dest_forall a
        val b1 = subst [fst (dest_forall b) |-> x] (snd (dest_forall b))
    in DISCH a (GEN x (MP (mono a1 b1) (SPEC x (ASSUME a)))) end
  else if is_conj a then
    let val (a1, a2) = dest_conj a and (b1, b2) = dest_conj b
        val th = ASSUME a
    in DISCH a (CONJ (MP (mono a1 b1) (CONJUNCT1 th)) (MP (mono a2 b2) (CONJUNCT2 th))) end
  else if is_imp_only a then
    let val (a1, a2) = dest_imp a and (b1, b2) = dest_imp b
    in DISCH a (DISCH b1 (MP (mono a2 b2) (MP (ASSUME a) (MP (mono b1 a1) (ASSUME b1))))) end
  else if is_disj a then
    let val (a1, a2) = dest_disj a and (b1, b2) = dest_disj b
    in DISCH a (DISJ_CASES (ASSUME a) (DISJ1 (MP (mono a1 b1) (ASSUME a1)) b2)
                                      (DISJ2 b1 (MP (mono a2 b2) (ASSUME a2)))) end
  else raise Fail ("mono: shapes differ at " ^ term_to_string (fst (strip_comb a)));

fun mono_tac (g as (_, w)) = let val (a, b) = dest_imp w in MATCH_ACCEPT_TAC (mono a b) g end;

val () = List.app (uncurry print_text)
  [("covered R61 focus_walk_stopped_selection, link in the covered form", selection_covered_text),
   ("covered R61 focus_walk_stopped_selection_own, link in the covered form", selection_covered_own_text),
   ("covered R62 focus_finalizer_select_replay_own, wave conjuncts in the covered form",
    select_replay_own_covered_text),
   ("covered R63 dft_ctx_replay_gas_wave_witness, last hypothesis in the covered form",
    wave_witness_covered_text)];

Theorem selection_old_gives_covered:
  ^(mk_imp (selection_reserved_text, selection_covered_text))
Proof
  mono_tac
QED

Theorem selection_own_old_gives_covered:
  ^(mk_imp (selection_reserved_own_text, selection_covered_own_text))
Proof
  mono_tac
QED

Theorem select_replay_own_old_gives_covered:
  ^(mk_imp (select_replay_own_named_text, select_replay_own_covered_text))
Proof
  mono_tac
QED

(* The witness takes the link as a hypothesis: the covered text gives the
   old one. *)
Theorem wave_witness_covered_gives_old:
  ^(mk_imp (wave_witness_covered_text, wave_witness_size_text))
Proof
  mono_tac
QED

(* Endpoint (b): window_exit_request_agrees pins the stage-9 run's readings
   at RD ++ pad, a term its proof uses only whole.  Restated with a free RD,
   the endpoint's own stage-9 run (canonical pad) supplies it through
   create_halt_run_pin and stage 9's instruction well-formedness. *)
val wera_old_tm = concl createWindowExitRequestTheory.window_exit_request_agrees;
val (wera_rd_old, wera_rd_new, window_exit_request_free_rd_text) =
  let
    val (vs, body) = strip_forall wera_old_tm
    val rd = valOf (List.find (fn v => fst (dest_var v) = "RD") vs)
    val pad = valOf (List.find (fn v => fst (dest_var v) = "pad") vs)
    val old = ``^rd ++ ^pad``
    val n = length (find_terms (aconv old) body)
    val () = if n = 1 then () else raise Fail ("RD ++ pad found " ^ Int.toString n ^ " times")
  in (old, rd, list_mk_forall (vs, subst [old |-> rd] body)) end;

val () = print_text "endpoint (b): window_exit_request_agrees with the pinned readings free"
  window_exit_request_free_rd_text;

Theorem window_exit_request_free_rd_gives_old:
  ^(mk_imp (window_exit_request_free_rd_text, wera_old_tm))
Proof
  disch_then (fn th => rpt gen_tac >>
    ACCEPT_TAC (INST [wera_rd_new |-> wera_rd_old] (SPEC_ALL th)))
QED

val endpoint_pin_supply_text =
  let
    val (_, body) = strip_forall window_exit_request_free_rd_text
    val run = hd (find_terms (fn u => is_app_of ``create_halt_run`` u andalso
                                      length (snd (strip_comb u)) = 6) (fst (dest_imp body)))
    val [pred, fnv, bbv, jv, tv, st] = snd (strip_comb run)
    val M = valOf (List.find (fn v => fst (dest_var v) = "M") (free_vars pred))
    val pinned = filter (fn v => mem (fst (dest_var v)) ["RQ", "SZ", "rq", "RD"]) (free_vars pred)
    val () = if length pinned = 4 then () else raise Fail "pin variables not as read"
  in
    close_tm (mk_imp (``EVERY inst_wf ^bbv.bb_instructions /\
                         create_halt_run ^M ^fnv ^bbv ^jv ^tv ^st``,
                      list_mk_exists (pinned, run)))
  end;

val () = print_text "endpoint (b): the stage-9 run gives the free-readings pin" endpoint_pin_supply_text;

Theorem endpoint_pin_supply:
  ^endpoint_pin_supply_text
Proof
  rpt gen_tac >> strip_tac >>
  drule_all createHaltRunPinTheory.create_halt_run_pin >> strip_tac >>
  (fn (asl, w) => MAP_EVERY EXISTS_TAC (fst (strip_exists w)) (asl, w)) >>
  first_assum ACCEPT_TAC
QED

(* The stage-8 link at the per-k oracle over the reserved mask: the stop's
   tape is reserved, in order, on the GAS keys of the stop's stage-8 block
   from the stop to the first INVOKE; under a filling of that mask the
   replay's oracle agrees with the stop's tape on the GAS reads the tape
   covers. *)
val per_k_link_text =
  let
    val trace8 = ``dftGasFromListTraceDefs$trace_blocks [] 0 N C8 root_tf root_entry``
    val hyp = ``
      dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
        acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
        (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8)
        raw_slots sites unused /\
      obs = dftGasFromListTraceDefs$trace_gas (TAKE j ^trace8) /\
      j < LENGTH ^trace8 /\
      EL j ^trace8 = ((p,d,inst8.inst_id),fn8,inst8,s8) /\
      FLOOKUP blocks (p,d) =
        SOME (bb,bt,ps,xs,ys,order,in_state,h0,body_entry,pos,OK s8,F,NONE) /\
      keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
        (FST (SND (SND (SND (SND (THE (FLOOKUP acts [])))))))) /\
      wkeys = FILTER (\key. MEM key keys)
        (MAP (\i. (p,d,i.inst_id)) (FILTER (\i. i.inst_opcode = GAS)
          (FST (SPLITP (\i. i.inst_opcode = INVOKE) (DROP pos ys))))) /\
      n = MIN (LENGTH wkeys) (LENGTH unused) /\
      resv = ZIP (TAKE n wkeys, TAKE n unused) /\
      LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
        (MAP (ALOOKUP (obs ++ resv)) keys) raw /\
      inv_memory_observation inst8.inst_opcode /\ ~in_revert_forward fn8 s8``
    fun var n = valOf (List.find (fn v => fst (dest_var v) = n) (free_vars hyp))
    val (keys, obs, raw) = (var "keys", var "obs", var "raw")
    val orc = ``\key. case ALOOKUP (^obs ++ ZIP (^keys, ^raw)) key of
                         NONE => 0w | SOME w => w``
    val t = close_tm (mk_imp (hyp,
      covered_agree orc (var "p") (var "d") (var "fn8") (var "s8")))
    val () = if length (fst (strip_forall t)) = length (free_vars hyp) then ()
             else raise Fail "per-k link: a variable split"
  in t end;
val () = print_text "per-k link: the request-cut oracle agrees with the stop's tape" per_k_link_text;

(* Endpoint (d): within one block visit of an oracle trace, no instruction
   is visited after one whose primitive step aborts. *)
val trace_abort_last_text = ``
  !orc fuel ctx s p d fn c t i u a w.
    EVERY (\f. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
      f.fn_blocks) ctx.ctx_functions /\
    MEM (TraceVisit p d fn c t) (trace_context orc fuel ctx s) /\
    MEM (TraceVisit p d fn i u) (trace_context orc fuel ctx s) /\
    c.inst_opcode <> GAS /\ c.inst_opcode <> INVOKE /\
    step_inst_base c t = Abort a w ==>
    u.vs_inst_idx <= t.vs_inst_idx``;
val () = print_text "trace: nothing visited after an aborting primitive step in its block visit"
  trace_abort_last_text;
