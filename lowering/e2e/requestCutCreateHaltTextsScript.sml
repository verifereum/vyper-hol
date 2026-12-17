Theory requestCutCreateHaltTexts
Ancestors
  requestCutSelectedReplay callGuardGasLinkProof requestCutReplayJoin
  requestCutCoveredInvariants requestCutReplaySuffix
  requestCutFrontierObservation requestCutAbortObservation[qualified]
  createHaltDefs createHaltRun dftGasAheadDefs venomCallOracleDefs
  decodeAbortDefs dftGasOracleDefs dftDefs staticAbortDefs unitMemInv
  o1PassContract e2eRequestCutDefs venomEffects venomExecSemantics
  venomInst venomState extCallOracle list words
  guardRequestCutOpt fnFrameSymbolicPrefix frameJointTrace
  guardRequestCutIdentity fnFrameRequestPrefixOpt fnFrameRequestPrefix
  requestCutFrontierGuards requestCutRetainedGuard relation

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

(* The core's GAS-ahead premise, counted to the requests left before the
   cut, at the event key of the scheduled stage's raw-to-event cover. *)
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
    val k = snd (numSyntax.dest_leq (valOf (List.find (fn x =>
              numSyntax.is_leq x andalso aconv (fst (numSyntax.dest_leq x)) ``LENGTH ^t.vs_requests``)
              (strip_conj hyp))))
    val ev' = ``^ev /\ (~(^vs0).vs_call_ctx.cc_static ==>
                  gas_ahead_agree_upto ^orc ^p ^d ^f ^t (^k - LENGTH ^t.vs_requests))``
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

fun codegen_exempt cpl k fn0 s0 = ``
  create_halt_exempt ^(codegen_pred cpl) ^fn0
    (^s0 with vs_outcomes := TAKE (LENGTH ^k.vs_requests - LENGTH ^s0.vs_requests) ^s0.vs_outcomes)``;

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
                                  mk_neg (codegen_exempt cpl k fn0 s0)))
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
  in
    list_mk_conj [hyps', excused, codegen_exempt cpl k fn0 s0]
  end;

val window_common_text =
  let
    val (cpl, k, fn0, s0) =
      (var_named window_hyps "cpl", var_named window_hyps "s",
       var_named window_hyps "fn0", var_named window_hyps "s0")
    val M = codegen_pred cpl
    val clip = ``^s0 with vs_outcomes := TAKE (LENGTH ^k.vs_requests - LENGTH ^s0.vs_requests) ^s0.vs_outcomes``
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
fun stage9_cut_inv base = ``
  mem_inv (\ctx fn inst t.
    (LENGTH t.vs_requests <= ^(var_named base "k") /\ ~in_static_abort_prefix fn t) ==>
    lowered_mem_ok ^(var_named base "eom") (w2n t.vs_initial_fmp) ctx fn inst t \/
    create_halt_exempt (lowered_mem_fact ^(var_named base "eom") ctx) fn
      (t with vs_outcomes := TAKE (^(var_named base "k") - LENGTH t.vs_requests) t.vs_outcomes))
    ^(var_named base "C9") ^(var_named base "initial")``;

fun excused9 base = ``
  ~in_static_abort_prefix ^(var_named base "fn9") ^(var_named base "s9") /\
  create_halt_exempt (lowered_mem_fact ^(var_named base "eom") ^(var_named base "C9"))
    ^(var_named base "fn9")
    (^(var_named base "s9") with vs_outcomes :=
       TAKE (^(var_named base "k") - LENGTH ^(var_named base "s9").vs_requests)
         ^(var_named base "s9").vs_outcomes)``;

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
    mk_imp (mk_conj (hyps', stage9_cut_inv base), mk_disj (goal, excused9 base))
  end;

val retained_guard_text =
  let
    val base = concl request_cut_retained_memory_guard
    val (hyps, goal) = dest_imp base
  in
    mk_imp (mk_conj (hyps, stage9_cut_inv base), mk_disj (goal, excused9 base))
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
      (s1 with vs_outcomes := TAKE (LENGTH ^t.vs_requests - LENGTH s1.vs_requests) s1.vs_outcomes) ==>
    ^(codegen_exempt cplan t ``fn1:ir_function`` ``s1:venom_state``)``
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

