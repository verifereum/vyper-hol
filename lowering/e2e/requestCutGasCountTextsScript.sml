Theory requestCutGasCountTexts
Ancestors
  guardRequestCutAlignment createHaltDefs createHaltRunPin o1PassContract
  frameJointTrace e2eRequestCutDefs staticAbortDefs unitMemInv stackPlanGen
  asmSymSem asmOptOwnReadTraceRecordingExit asmOwnReadTraceRecordingExit
  asmOwnReadTraceClosure asmFrameRun frameOutcome
  venomExecSemantics venomState venomInst list rich_list words

(* Draft statement texts for ruling A on the create-halt window: the GAS
   count over the window, the alignment texts restated with it, and its
   supplier at codegen_request_cut_outcome's hypotheses. Nothing here is a
   theorem: each text is checked to be a proposition and printed. *)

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

(* The cut predicate with the exemption holding under some pad. *)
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


val RD_v = mk_var ("RD", type_of ``(c:sym_state).sym_base.as_gas_readings``);
val RDv_v = RD_v;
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


(* Round 28, ruling A: no GAS the native path runs before the create at j
   meets an empty readings list, as a count of the block's GAS sites from
   the window start up to j. *)
fun gas_count bb s j = ``
  LENGTH (FILTER (\i. i.inst_opcode = GAS)
            (TAKE (^j - ^s.vs_inst_idx) (DROP ^s.vs_inst_idx ^bb.bb_instructions)))
  <= LENGTH ^s.vs_gas_readings``;

fun with_gas_count t =
  let
    val (vs, body) = strip_forall t
    val (hyps, concl_) = dest_imp body
    fun bound n = valOf (List.find (fn v => fst (dest_var v) = n) vs)
    val (bb, s, j) = (bound "bb", bound "s", bound "j")
  in list_mk_forall (vs, mk_imp (mk_conj (hyps, gas_count bb s j), concl_)) end;
val align_count_gas_text = with_gas_count align_count_text;
val align_witness_gas_text = with_gas_count align_witness_text;

(* The supplier, at codegen_request_cut_outcome's own hypotheses (H3 form):
   on the joint trace of the scheduled step that records request k, at the
   first configuration whose memory fact is excused, the excusing walk's
   block has no more GAS sites before its create than readings left. *)
val supplier_text =
  let
    val (vs, body) = strip_forall (with_padded_exemption (concl codegen_request_cut_outcome))
    val (hyps, _) = dest_imp body
    val C9 = ``out.po_unit.cu_context``
    val fact = ``lowered_mem_fact eom ^C9``
    val tys = fst (strip_fun (type_of ``create_halt_run``))
    val bb = mk_var ("bb", el 3 tys)
    val u0 = ``u0:venom_state``
  in ``
    ^hyps /\ max_live_eom ^C9 = SOME eom /\
    joint_trace vs0 ^C9 q0 evs qs (JointConfig stk PG G tn fn' inst' t oms om hs h) /\
    (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
       i < j0 /\
       EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
       request_cut k s1 /\ ~in_static_abort_prefix fn1 s1 ==>
       lowered_mem_ok eom (w2n s1.vs_initial_fmp) ^C9 fn1 inst1 s1) /\
    j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 ^u0 oms0 om0 hs0 h0 /\
    lookup_block ^u0.vs_current_bb fn0.fn_blocks = SOME ^bb /\
    create_halt_run ^fact fn0 ^bb j {}
      (^u0 with <|vs_gas_readings := ^u0.vs_gas_readings ++ pad;
                  vs_outcomes := TAKE (k - LENGTH ^u0.vs_requests) ^u0.vs_outcomes|>) ==>
    ^(gas_count bb u0 ``j:num``)``
  end;
val () = List.app (uncurry print_text)
  [("R28 A supplier at codegen_request_cut_outcome's hypotheses", supplier_text),
   ("R28 A (c1) restated with the GAS count", align_count_gas_text),
   ("R28 A (c2) restated with the GAS count", align_witness_gas_text)];

(* Round 29 item 2: the optimising finaliser's line-up of the window's GAS
   sites. A read trace on prog whose exits also include a GAS reached with
   no readings left still gives the recording exit on prog''s real run:
   the real run never reaches a GAS with no readings left
   (asm_frame_prefix_gas_available_tail), and the revert and fault exits
   are excluded by the request count. *)
fun is_exit_lam t =
  is_abs t andalso fst (dest_var (bvar t)) = "p" andalso is_abs (body t) andalso
  can (find_term (fn x => is_const x andalso fst (dest_const x) = "SymRevert")) t;

fun with_gas_exit lam =
  let
    val (p, b) = dest_abs lam
    val (r, body) = dest_abs b
    val gas_exit = ``?a. ^r = SymOK a /\ a.sym_base.as_pc < LENGTH ^p /\
                         EL a.sym_base.as_pc ^p = AsmOp "GAS" /\
                         a.sym_base.as_gas_readings = []``
  in mk_abs (p, mk_abs (r, mk_disj (body, gas_exit))) end;

val gas_lineup_text =
  let
    val landed = concl accepted_finalizer_read_trace_recording_exit
    val (vs, body) = strip_forall landed
    val (hyp, c) = dest_imp body
    val hyp' = case find_terms is_exit_lam hyp of
                   [lam] => Term.subst [lam |-> with_gas_exit lam] hyp
                 | ls => raise Fail ("exit predicates: " ^ Int.toString (length ls))
    val es0 = valOf (List.find (fn v => fst (dest_var v) = "es0") vs)
    val starve = ``run_call ^es0 = SOME (r0,final) /\ ~frame_resource_starved ^es0 r0 final``
  in list_mk_forall (vs, mk_imp (mk_conj (hyp', starve), c)) end;

val () = print_text "R29 item 2 GAS line-up across accepted finalisers" gas_lineup_text;

(* Ruling (d), route (i): the fourth exit, a GAS with no reading left, on
   the recording-exit lemma and on the window closure. The closure is built
   by the transport's own condition list; built on the landed exit it must
   give the landed closure. *)
fun beta_norm t = rhs (concl (Conv.QCONV (DEPTH_CONV BETA_CONV) t));
fun exit_closed Exit R p q = beta_norm ``
  !a b. ^R a b /\ ^Exit ^p (SymOK a) /\ b.sym_base.as_pc < LENGTH ^q /\
        EL b.sym_base.as_pc ^q = EL a.sym_base.as_pc ^p ==> ^Exit ^q (SymOK b)``;
fun closed_between Exit Cond Mark fours p q = beta_norm (list_mk_conj (
  [``!r. ^Exit ^p r ==> sym_terminal r \/ ?a. r = SymOK a``,
   ``!r r'. sym_terminal r /\ sym_result_rel r r' /\ ^Exit ^p r ==> ^Exit ^q r'``,
   ``!a. ^Exit ^p (SymOK a) ==>
         a.sym_base.as_pc < LENGTH ^p /\ ^Mark (EL a.sym_base.as_pc ^p)``] @ fours @
  [``!a b. a.sym_base.as_requests = b.sym_base.as_requests /\ ^Cond a ==> ^Cond b``]));
val pc_rel = ``\a b. b = sym_with_pc b.sym_base.as_pc a``;
fun closed_all_at Exit Cond =
  let val p = ``p:asm_inst list`` and q = ``q:asm_inst list``
  in ``!p q. ^(closed_between Exit Cond ``asm_own_protected_mark``
         [exit_closed Exit pc_rel p q, ``!x y. ^(exit_closed Exit ``rn_rel x y`` p q)``] p q)`` end;

val (rec_vs, rec_body) = strip_forall (concl asm_own_read_trace_recording_exit);
val rec_exit = case find_terms is_exit_lam rec_body of
                   [lam] => lam
                 | ls => raise Fail ("recording exits: " ^ Int.toString (length ls));
val rec_exit_gas = with_gas_exit rec_exit;

val () = if aconv (closed_all_at rec_exit ``\a:sym_state. T``)
                  (concl asm_own_read_trace_window_closed) then ()
         else raise Fail "closure builder does not give the landed closure";

val closure_gas_text = closed_all_at rec_exit_gas ``\a:sym_state. T``;

val recording_exit_gas_text =
  let
    val (hyp, c) = dest_imp rec_body
    val es0 = valOf (List.find (fn v => fst (dest_var v) = "es0") rec_vs)
    val starve = ``run_call ^es0 = SOME (r0,final) /\ ~frame_resource_starved ^es0 r0 final``
  in list_mk_forall (rec_vs,
       mk_imp (mk_conj (Term.subst [rec_exit |-> rec_exit_gas] hyp, starve), c)) end;

val () = List.app (uncurry print_text)
  [("R29 (d) recording-exit lemma with the GAS exit", recording_exit_gas_text),
   ("R29 (d) window closure with the GAS exit", closure_gas_text)];

(* Round 29 item 3: the window induction. One induction over the symbolic
   run of prog from the frame's plan at the excused configuration. Its pair
   of Venom states is the walk's with the pad stripped and the outcomes
   unclipped; read steps take every word (read_selected_numeric_own), the
   other steps the ordinary plan step. With the count, every GAS in the
   window finds a reading and the run reaches the walk's create; without
   it, every branch stops at a GAS with no reading left. *)
fun var_named t n =
  case List.find (fn v => fst (dest_var v) = n) (free_vars t) of
      SOME v => v
    | NONE => raise Fail ("no free variable " ^ n);

fun codegen_pred cpl = ``
  \(fn:ir_function) i u. decode_read_at fn i u \/ source_memory_reads_disjoint ^cpl i u``;

fun exit_gas_at env own RQ SZ rq RD =
  let fun named n = var_named rec_exit_gas n
  in Term.subst [named "env" |-> env, named "own" |-> own, named "RQ" |-> RQ,
                 named "SZ" |-> SZ, named "rq" |-> rq, named "RD" |-> RD] rec_exit_gas end;

val cpl_v = mk_var ("cpl", hd (fst (strip_fun (type_of ``source_memory_reads_disjoint``))));
val bb_v = mk_var ("bb", el 3 (fst (strip_fun (type_of ``create_halt_run``))));
val (RQ_v, SZ_v, rq_v) = (``RQ:call_request list``, ``SZ:bytes32``, ``rq:call_request``);

fun trace_from env own st RQ SZ rq RD h =
  ``asm_own_read_trace ^(exit_gas_at env own RQ SZ rq RD) (\a. T) prog ^env ^own ^h ^st``;

fun window_conclusion clip s0 j st =
  let
    val (env, own) = (var_named rec_exit_gas "env", ``vs0.vs_code``)
    val pin = beta_norm (pinned_ext (codegen_pred cpl_v) RQ_v SZ_v rq_v ``^RD_v ++ pad``)
  in ``
    (^(gas_count bb_v s0 j) ==>
       ?ht RQ SZ rq ^RD_v. ^(trace_from env own st RQ_v SZ_v rq_v RD_v ``ht:num``) /\
         create_halt_run ^pin fn0 ^bb_v ^j {} ^clip) /\
    (~^(gas_count bb_v s0 j) ==>
       ?ht RQ. LENGTH RQ <= LENGTH ^s0.vs_requests + n /\
         !SZ rq ^RD_v. ^(trace_from env own st RQ_v SZ_v rq_v RD_v ``ht:num``))``
  end;

val induction_text =
  let
    val s0 = ``s0:venom_state``
    val clip = ``^s0 with <|vs_gas_readings := ^s0.vs_gas_readings ++ pad;
                            vs_outcomes := TAKE n ^s0.vs_outcomes|>``
  in ``
    !rpolicy unit cpl prog lo env vs0 es0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0
     ast0 ss0 ^bb_v j n pad.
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
      lookup_block s0.vs_current_bb fn0.fn_blocks = SOME ^bb_v /\
      create_halt_run ^(codegen_pred cpl_v) fn0 ^bb_v j {} ^clip /\
      n < LENGTH s0.vs_outcomes ==>
      ^(window_conclusion clip s0 ``j:num`` ``ss0:sym_state``)``
  end;

(* The window texts on ruling A: the asm-readiness hypothesis of round 27
   gives way to the count, with the excusing walk named. *)
val window_hyps_A =
  let
    val (hyps, _) = dest_imp (concl fnFrameRequestPrefixOptTheory.codegen_request_source_window_own)
    val (cpl, k) = (var_named hyps "cpl", var_named hyps "s")
    fun is_imp_only t = is_imp t andalso not (is_neg t)
    fun is_guard_row t =
      is_forall t andalso is_imp_only (snd (strip_forall t)) andalso
      can (find_term (same_const ``focus_s7_symbolic_guard_own``)) t
    fun before_j0 row =
      let
        val (vs, body) = strip_forall row
        val (ant, c) = dest_imp body
        val ant' = list_mk_conj (map (fn x =>
                     if numSyntax.is_leq x then ``^(fst (numSyntax.dest_leq x)) < (j0:num)`` else x)
                     (strip_conj ant))
      in list_mk_forall (vs, mk_imp (ant', c)) end
    val hyps' = changed hyps (map_matching is_guard_row before_j0 hyps)
    val (es, q0, qs) = (var_named hyps "es", var_named hyps "q0", var_named hyps "qs")
    val s0 = ``s0:venom_state``
    val clip = ``^s0 with <|vs_gas_readings := ^s0.vs_gas_readings ++ pad;
                  vs_outcomes := TAKE (LENGTH ^k.vs_requests - LENGTH ^s0.vs_requests) ^s0.vs_outcomes|>``
  in ``
    ^hyps' /\ j0 <= LENGTH ^es /\
    EL j0 (^q0::^qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 ^s0 oms0 om0 hs0 h0 /\
    ~^s0.vs_call_ctx.cc_static /\
    lookup_block ^s0.vs_current_bb fn0.fn_blocks = SOME ^bb_v /\
    create_halt_run ^(codegen_pred cpl) fn0 ^bb_v j {} ^clip /\
    ^(gas_count bb_v s0 ``j:num``)``
  end;

val window_trace_A_text =
  let
    val (k, s', s0) = (var_named window_hyps_A "s", var_named window_hyps_A "s'", ``s0:venom_state``)
    val clip = ``^s0 with <|vs_gas_readings := ^s0.vs_gas_readings ++ pad;
                  vs_outcomes := TAKE (LENGTH ^k.vs_requests - LENGTH ^s0.vs_requests) ^s0.vs_outcomes|>``
    val pin = beta_norm (pinned_ext (codegen_pred cpl_v) RQ_v SZ_v rq_v ``^RD_v ++ pad``)
    val E = ``sym_init (entry_asm_state vs0 es0)``
  in ``
    ^window_hyps_A ==>
    ?ht RQ SZ rq ^RD_v.
      j = ^k.vs_inst_idx /\ create_halt_run ^pin fn0 ^bb_v j {} ^clip /\
      RQ = ^k.vs_requests /\ ^s'.vs_requests = RQ ++ [rq] /\
      ^(trace_from (var_named rec_exit_gas "env") ``vs0.vs_code`` E RQ_v SZ_v rq_v RD_v ``ht:num``)``
  end;

val jc_v = ``jc:num``;
val window_trace_A_text = Term.subst [``j:num`` |-> jc_v] window_trace_A_text;

val window_request_A_text =
  let
    val (hyps, body) = dest_imp window_trace_A_text
    val (vs, conj_) = strip_exists body
    val keep = List.filter (fn c => not (is_eq c andalso is_var (lhs c) andalso fst (dest_var (lhs c)) = "jc")
                                    andalso not (can (find_term (same_const ``create_halt_run``)) c))
                 (strip_conj conj_)
  in mk_imp (hyps, list_mk_exists (vs, list_mk_conj keep)) end;

val () = if null (free_vars induction_text) then ()
         else raise Fail "induction text has free variables";
(* The induction's outcome hypothesis at the cut: the recording step has an
   outcome, and both outcome lists are drops of the entry state's, so the
   window state keeps more outcomes than its clip takes. record_request is
   append by record_request_def, so it is no hypothesis here. *)
val outcome_left_text = ``
  !vs0 C q0 evs qs stk PG G tn fn' inst' t oms om hs h fuel' t' k
   j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
    inst'.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
    step_inst fuel' C inst' t = OK t' /\ k < LENGTH t'.vs_requests /\
    joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn' inst' t oms om hs h) /\
    j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 ==>
    k - LENGTH s0.vs_requests < LENGTH s0.vs_outcomes``;

val () = List.app (uncurry print_text)
  [("R29 item 3 window induction", induction_text),
   ("R29 item 3 outcome left at the window's create, at the cut", outcome_left_text),
   ("R29 item 3 corollary: window trace, common part (ruling A)", window_trace_A_text),
   ("R29 item 3 corollary: window trace, matching request (ruling A)", window_request_A_text)];

(* The count corollary for the optimising finaliser, as one implication from
   the still unproved pieces, each closed, to the R28 A supplier text with
   fin fixed. The identity finaliser is left out: the symbolic prefix to the
   excused configuration needs the code_end clause of the guard, which the
   cut theorem supplies only when fin = asm_opt_finalizer. *)
fun close t = list_mk_forall (free_vars t, t);
val count_corollary_opt_text =
  let
    val (hyps, c) = dest_imp supplier_text
    val fin = var_named hyps "fin"
  in
    mk_imp (list_mk_conj (map close [induction_text, outcome_left_text, gas_lineup_text]),
            close (mk_imp (mk_conj (``^fin = asm_opt_finalizer``, hyps), c)))
  end;
val () = if null (free_vars count_corollary_opt_text) then ()
         else raise Fail "count corollary has free variables";
val () = print_text "R29 count corollary, optimising finaliser" count_corollary_opt_text;

(* The prefix lemma's guard rows before the excused configuration, from the
   supplier's memory rows and the cut's code_end clause; the before-j0 twin
   of guardRequestCutOpt's local request_cut_trace_guard_reloc. *)
val guard_before_j0_text = ``
  !ctx cplan vs0 lo eom k t q0 evs qs stk PG G tn fn inst oms om hs h j0 i
   stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
    generate_context_plan ctx = SOME cplan /\
    EVERY wf_function ctx.ctx_functions /\
    vs0.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
    (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
    max_live_eom ctx = SOME eom /\
    (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
       i < j0 /\
       EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
       request_cut k s1 /\ ~in_static_abort_prefix fn1 s1 ==>
       lowered_mem_ok eom (w2n s1.vs_initial_fmp) ctx fn1 inst1 s1) /\
    code_end_offset_ok (\ctx fn inst u.
      raw_reachable vs0 ctx fn inst u /\
      request_cut k u /\ ~in_static_abort_prefix fn u) ctx /\
    joint_trace vs0 ctx q0 evs qs (JointConfig stk PG G tn fn inst t oms om hs h) /\
    LENGTH t.vs_requests = k /\ active_inst fn inst t /\
    MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
    ~(t.vs_call_ctx.cc_static /\ MEM inst.inst_opcode [CREATE; CREATE2]) /\
    i < j0 /\ j0 <= LENGTH evs /\
    EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
    ~in_revert_forward fn1 s1 /\ focus_s7_symbolic_guard_own lo cplan fn1 inst1 s1``;
val () = print_text "R29 count corollary step: guard rows before j0" guard_before_j0_text;
