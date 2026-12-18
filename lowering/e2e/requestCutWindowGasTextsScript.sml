(* Scratch texts, no theorems: the create window's gas bound at the gas tops,
   supplied through the code generation window induction.  The supplier
   text is create_window_induction's own statement with its clipped, padded
   walk replaced by the real one, the outcome hypothesis dropped and the
   trace conclusion replaced by the bound; the build fails if either
   hypothesis is not found. *)
Theory requestCutWindowGasTexts
Ancestors
  createHaltWindowInduction asmOwnProtectedWithin asmOwnProtectedBoundTransport asmSymWithin venomRunBounded
  createHaltDefs decodeAbortDefs venomState list
  dftWaveStaticMemoryInv dftGasRequestContract dftContractGas dftGasAheadDefs gasFocusWalkInventoryReplay
  o1ContractCfgNorm ptrDiscipline o1PassContract frameJointTraceBound

val (vs, body) = strip_forall (concl create_window_induction);
val hyps = fst (dest_imp body);

fun var_named n =
  case List.find (fn v => fst (dest_var v) = n) vs of
    SOME v => v | NONE => raise Fail ("no variable " ^ n);
val [cpl, prog, env, vs0, unit, fn0, bb, j, s0, ss0, n, pad] =
  map var_named ["cpl", "prog", "env", "vs0", "unit", "fn0", "bb", "j", "s0",
                 "ss0", "n", "pad"];

val clipped_walk = ``create_halt_run
  (\fn i s. decode_read_at fn i s \/ source_memory_reads_disjoint ^cpl i s)
  ^fn0 ^bb ^j {}
  (^s0 with <| vs_gas_readings := ^s0.vs_gas_readings ++ ^pad;
               vs_outcomes := TAKE ^n ^s0.vs_outcomes |>)``;
val outcome_left = ``^n < LENGTH ^s0.vs_outcomes``;

val real_walk = ``create_halt_run
  (\fn i v. (decode_read_at fn i v \/ source_memory_reads_disjoint ^cpl i v) /\
            inst_create_size_ok i v)
  ^fn0 ^bb ^j {} ^s0``;

val bound = ``sym_protected_within (sym_gas_ok (2 * dimword (:256))) ^prog ^env
  ^vs0.vs_code (SUC (^j - ^s0.vs_inst_idx))
  (SUC (SUC (LENGTH (FLAT (MAP fn_insts ^unit.cu_context.ctx_functions))) *
        (LENGTH ^prog + 8))) ^ss0``;

val supplier_hyps =
  let val hs = strip_conj hyps
  in if List.exists (aconv clipped_walk) hs andalso List.exists (aconv outcome_left) hs
     then list_mk_conj (List.mapPartial (fn h =>
            if aconv h clipped_walk then SOME real_walk
            else if aconv h outcome_left then NONE else SOME h) hs)
     else raise Fail "create_window_induction's hypotheses are not as read"
  end;

val window_gas_supplier_text =
  list_mk_forall (filter (fn v => not (aconv v n orelse aconv v pad)) vs,
                  mk_imp (supplier_hyps, bound));

val () = if null (free_vars window_gas_supplier_text) then ()
         else raise Fail "the supplier text has a free variable";
val () = (print "\n==== window gas supplier, real state ====\n";
          print_term window_gas_supplier_text; print "\n");

(* The prefix the gas tops need before the window: from the frame's entry to
   the window entry, a step count uniform in the entry state with every step
   under the word ceiling.  normal_frame_symbolic_trace_prefix_own at
   allow_own = T, with that count and the gas prefix added. *)
val prefix_th = Q.SPEC `T` fnFrameSymbolicPrefixTheory.normal_frame_symbolic_trace_prefix_own;
val (pvs, pbody) = strip_forall (concl prefix_th);
val (phyps, pconcl) = dest_imp pbody;
val pfree = free_vars (concl prefix_th);
fun pvar n =
  case List.find (fn v => fst (dest_var v) = n) (pvs @ pfree) of
    SOME v => v | NONE => raise Fail ("no prefix variable " ^ n);
val [p_unit, p_prog, p_cpl, p_rp, p_env, p_own, p_vs0, p_es0] =
  map pvar ["unit", "prog", "cpl", "rpolicy", "env", "own", "vs0", "es0"];
val outer = [``generate_context_plan ^p_unit.cu_context = SOME ^p_cpl``,
             ``codegen_assembly ^p_rp ^p_unit = SOME ^p_prog``,
             ``unit_shape_ok ^p_unit``];
val inner_hyps = filter (fn h => not (List.exists (aconv h) outer)) (strip_conj phyps);
val () = if length inner_hyps + 3 = length (strip_conj phyps) then ()
         else raise Fail "prefix hypotheses not as read";
val (cvs, cbody) = strip_exists pconcl;
val [cn] = filter (fn v => fst (dest_var v) = "n") cvs;
val N = ``N:num``;
val fuel = ``fuel:num``;
val prefix_count_text =
  list_mk_forall ([p_rp, p_unit, p_cpl, p_prog, fuel],
    mk_imp (list_mk_conj outer,
      mk_exists (N,
        list_mk_forall (filter (fn v => not (List.exists (aconv v) [p_rp, p_unit, p_cpl, p_prog]))
                               (pvs @ pfree),
          mk_imp (list_mk_conj (inner_hyps @
                    [``terminates (run_context ^fuel ^p_unit.cu_context ^p_vs0)``]),
                  list_mk_exists (cvs,
                    list_mk_conj [``^cn <= ^N``,
                      ``own_gas_prefix ^p_prog ^p_env ^p_own (2 * dimword (:256)) ^cn
                          (sym_init (entry_asm_state ^p_vs0 ^p_es0))``, cbody]))))));
val () = if null (free_vars prefix_count_text) then ()
         else raise Fail "the prefix text has a free variable";
val () = (print "\n==== prefix count before the window ====\n";
          print_term prefix_count_text; print "\n");

(* The general window theorem above create_window_induction: its statement
   with n <= LENGTH s0.vs_outcomes in place of n < LENGTH s0.vs_outcomes
   (the create met with no outcome left, where the assembly faults), and one
   more conjunct: with no outcome clipped and no pad, and every create on
   the walk within the initcode bound, the window runs within the step
   budget under the word gas ceiling to a fault or revert, past any GAS read
   that finds no reading left. *)
val frozen = concl create_window_induction;
val (fhyps, fconcl) = dest_imp body;

val general_hyps =
  let val hs = strip_conj fhyps
  in if List.exists (aconv outcome_left) hs
     then list_mk_conj (map (fn h => if aconv h outcome_left
                                     then ``^n <= LENGTH ^s0.vs_outcomes`` else h) hs)
     else raise Fail "create_window_induction's outcome hypothesis is not as read"
  end;

val size_walk = ``create_halt_run (\fn i v. inst_create_size_ok i v) ^fn0 ^bb ^j {} ^s0``;

val gas_conj =
  mk_imp (list_mk_conj [``^n = LENGTH ^s0.vs_outcomes``, ``^pad = []``, size_walk], bound);

val create_window_general_text =
  list_mk_forall (vs, mk_imp (general_hyps, mk_conj (fconcl, gas_conj)));

val () = if null (free_vars create_window_general_text) then ()
         else raise Fail "the general text has a free variable";
val () = (print "\n==== general window theorem ====\n";
          print_term create_window_general_text; print "\n");

(* User checks, the general text taken as a hypothesis. *)
Theorem frozen_from_general:
  ^(mk_imp (create_window_general_text, frozen))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (mp_tac o SPECL vs) >>
  impl_tac >- simp[] >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

Theorem window_gas_from_general:
  ^(mk_imp (create_window_general_text, window_gas_supplier_text))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `EVERY inst_wf ^bb.bb_instructions` by
    (drule venomExecProofsTheory.lookup_block_MEM >> strip_tac >>
     `codegen_ready_fn ^fn0` by
       (fs[fnFrameSymbolicPrefixTheory.normal_frame_symbolic_plan_own_def]
        >- (fs[fnFrameSymbolicPrefixTheory.active_frame_symbolic_plan_own_def] >>
            drule fnBlockBodyStepsTheory.body_plan_inv_facts_reloc >> simp[]) >>
        fs[fnFrameSymbolicPrefixTheory.entry_frame_symbolic_plan_own_def,
           fnFramePrefixEntryTheory.entry_frame_plan_reloc_def] >>
        metis_tac[fnBlockBodyHelpersTheory.body_fn_shape]) >>
     fs[stackPlanGenTheory.codegen_ready_fn_def] >>
     metis_tac[venomExecProofsTheory.fn_inst_wf_every_bb]) >>
  first_x_assum (mp_tac o SPECL (map (subst [n |-> ``LENGTH ^s0.vs_outcomes``,
                                             pad |-> ``[]:bytes32 list``]) vs)) >>
  simp[venomStateTheory.venom_state_fupdcanon] >>
  impl_tac
  >- (irule createHaltRunTheory.create_halt_run_mono >> simp[] >>
      first_assum (irule_at Any) >> simp[]) >>
  disch_then (irule o CONJUNCT2) >> simp[] >>
  irule createHaltRunTheory.create_halt_run_mono >> simp[] >>
  first_assum (irule_at Any) >> simp[]
QED

(* The three users with no text yet, after dft_ev_lowered_inv and its wave
   forms go. *)

(* The violation lemma keeps only its static half, which
   inv_wave_static_observation_classification proves; non-static users go
   through lowered_inv_under_requests. *)
val violation_static_text =
  let val (h, c) = dest_imp (concl dft_ev_lowered_mem_violation_source_write_available)
      val s = mk_var ("s", ``:venom_state``)
  in mk_imp (mk_conj (h, ``^s.vs_call_ctx.cc_static``), c) end;

(* The real-state excuse exactly as dft_ctx_sim_gas_oracle_excuse states it. *)
val excuse_of =
  let val (_, body) = strip_forall (concl dft_ctx_sim_gas_oracle_excuse)
      val (_, ex) = dest_imp body
      val (evs, cs) = strip_exists ex
      val [x] = List.mapPartial (fn c =>
                  if is_imp_only c andalso is_disj (snd (dest_imp c))
                  then SOME (snd (dest_disj (snd (dest_imp c)))) else NONE) (strip_conj cs)
      val vs = hd evs
  in fn v => subst [vs |-> v] x end;

fun is_ev_cover t =
  is_forall t andalso length (fst (strip_forall t)) = 3 andalso
  (let val body = snd (strip_forall t) in
     is_imp_only body andalso is_exists (snd (dest_imp body)) andalso
     (let val (vs, b) = strip_exists (snd (dest_imp body)) in
        length vs = 2 andalso same_const (fst (strip_comb b)) ``ev_reachable`` end)
   end);

(* The cover's event key agrees with the readings ahead of the raw state,
   where the frame is not static. *)
fun gas_agree_cover cover =
  let
    val (xs, body) = strip_forall cover
    val (hyp, ex) = dest_imp body
    val (pd, ev) = strip_exists ex
    val args = snd (strip_comb ev)
    val (orc, v0, f, t) = (el 1 args, el 2 args, el 6 args, rand (el 8 args))
  in
    list_mk_forall (xs, mk_imp (hyp, list_mk_exists (pd,
      ``^ev /\ (~(^v0).vs_call_ctx.cc_static ==>
                gas_ahead_agree ^orc ^(el 1 pd) ^(el 2 pd) ^f ^t)``)))
  end;

fun map_one p f tm =
  case find_terms p tm of
      [x] => subst [x |-> f x] tm
    | xs => raise Fail ("matches: " ^ Int.toString (length xs));

val rq_gas_excuse_text =
  let
    val th = concl dft_ctx_replay_rq_gas
    val (h, c) = dest_imp th
    val h' = map_one is_ev_cover gas_agree_cover h
    val [sim, abort_rq, inv] = strip_conj c
    val (pre, post) = dest_imp inv
    val vs_rds = rand pre
    val inv' = mk_imp (pre, mk_disj (post, excuse_of vs_rds))
  in mk_imp (h', list_mk_conj [sim, abort_rq, inv']) end;

(* focus_static_replay_invariants is [local]: its text is copied from
   gasFocusWalkInventoryReplayScript.sml:7308.  Changed: the cover's event key
   agrees with the readings ahead, and the stage-9 invariant admits the
   real-state create exemption. *)
val focus_static_invariants_text = ``
  ctx_pass_stage rp (CFP_Simple VP_DFT) dft_view C7 C8 /\ o1_pre 7 C7 C8 /\
  ctx_pass_stage rp (CFP_Simple VP_CFGNormalization) cfg_view C8 C9 /\
  o1_ctx_shape C7 /\ EVERY wf_ssa C7.ctx_functions /\ o1_ctx_shape C8 /\
  ctx_labels_bound C7 vs0.vs_labels /\ o1_initial_state_ok vs0 /\
  vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0 /\
  (!fn inst t. raw_reachable vs0 C8 fn inst t /\ ~in_static_abort_prefix fn t ==>
    ?p d. ev_reachable orc vs0 C8 p d fn inst
      (t with vs_gas_readings := vs0.vs_gas_readings) /\
      (~vs0.vs_call_ctx.cc_static ==> gas_ahead_agree orc p d fn t)) /\
  (!p d fn inst s. ev_reachable orc vs0 C7 p d fn inst s ==>
    ?ws. raw_reachable source C7 fn inst (s with vs_gas_readings := ws)) /\
  mem_inv (lowered_mem_fact eom) C7 source /\
  max_live_eom C7 = SOME eom /\
  (guarded ==> code_end_offset_ok (raw_reachable source) C7) /\
  C8.ctx_entry = SOME nm /\ lookup_function nm C8.ctx_functions = SOME root /\
  fn_entry_label root = SOME lbl ==>
  (guarded ==> code_end_offset_ok
    (\ctx fn i s. raw_reachable vs0 ctx fn i s /\ ~in_static_abort_prefix fn s) C9) /\
  max_live_eom C9 = SOME eom /\
  mem_inv (\ctx fn i s. in_static_abort_prefix fn s \/
      create_halt_exempt (lowered_mem_fact eom ctx) fn s \/
      lowered_mem_fact eom ctx fn i s) C9 vs0``;

val () = List.app (fn (n, t) =>
  (print ("\n==== " ^ n ^ " ====\n"); print_term t; print "\n"))
  [("violation lemma, static half", violation_static_text),
   ("dft_ctx_replay_rq_gas with the excuse", rq_gas_excuse_text),
   ("focus_static_replay_invariants with the exemption", focus_static_invariants_text)];

(* P: the per-configuration prefix with a count and the gas of each step.
   normal_frame_symbolic_trace_prefix_own with its program arguments taken
   outside a count constant c, and two added conclusions; the present
   lemma is its corollary. *)
val nf_th = fnFrameSymbolicPrefixTheory.normal_frame_symbolic_trace_prefix_own;
val (nf_bvs, nf_body) = strip_forall (concl nf_th);
val (nf_hyps, nf_concl) = dest_imp nf_body;
fun nf_var n =
  case List.find (fn v => fst (dest_var v) = n) (nf_bvs @ free_vars (concl nf_th)) of
    SOME v => v | NONE => raise Fail ("no prefix variable " ^ n);
val [nf_rp, nf_unit, nf_cpl, nf_prog, nf_j, nf_lo, nf_vs0, nf_es0, nf_q0, nf_qs] =
  map nf_var ["rpolicy", "unit", "cpl", "prog", "j", "lo", "vs0", "es0", "q0", "qs"];
val nf_outer = [``generate_context_plan ^nf_unit.cu_context = SOME ^nf_cpl``,
                ``codegen_assembly ^nf_rp ^nf_unit = SOME ^nf_prog``,
                ``unit_shape_ok ^nf_unit``];
val nf_inner =
  let val hs = strip_conj nf_hyps
      val rest = filter (fn h => not (List.exists (aconv h) nf_outer)) hs
  in if length rest + 3 = length hs then list_mk_conj rest
     else raise Fail "prefix hypotheses not as read" end;
val (nf_evs, nf_cbody) = strip_exists nf_concl;
val nf_n = hd nf_evs;
val size_before = ``!i stk PG G tn fn inst s oms om hs h.
  i < ^nf_j /\ EL i (^nf_q0::^nf_qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
  inst_create_size_ok inst s``;
val gas_prefix = ``!m b. m < ^nf_n /\
  asm_steps ^nf_lo (build_offset_to_pc ^nf_prog) ^nf_prog m (entry_asm_state ^nf_vs0 ^nf_es0) = AsmOK b ==>
  asm_inst_gas_ok (2 * dimword (:256)) (EL b.as_pc ^nf_prog) b.as_stack``;
val c_var = ``c:num``;
val nf_inner_vars =
  filter (fn v => not (List.exists (aconv v) [nf_rp, nf_unit, nf_cpl, nf_prog]))
         (nf_bvs @ free_vars (concl nf_th));
val prefix_general_text =
  list_mk_forall ([nf_rp, nf_unit, nf_cpl, nf_prog],
    mk_imp (list_mk_conj nf_outer,
      mk_exists (c_var, list_mk_forall (nf_inner_vars,
        mk_imp (nf_inner, list_mk_exists (nf_evs,
          list_mk_conj [``^nf_n <= SUC ^nf_j * ^c_var``,
                        mk_imp (size_before, gas_prefix), nf_cbody]))))));
val () = if null (free_vars prefix_general_text) then ()
         else raise Fail "the prefix text has a free variable";

Theorem prefix_from_general:
  ^(mk_imp (prefix_general_text, concl nf_th))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`rpolicy`, `unit`, `cpl`, `prog`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `c` assume_tac) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  metis_tac[]
QED

(* J: a joint trace of a run that ends within fuel is bounded in length,
   under block label uniqueness (active_inst picks a block by label). *)
val trace_bound_text = ``
  !unit fuel. EVERY (\fn. ALL_DISTINCT (fn_labels fn)) unit.cu_context.ctx_functions ==>
  ?B. !vs0 q0 evs qs q.
    terminates (run_context fuel unit.cu_context vs0) /\
    joint_trace vs0 unit.cu_context q0 evs qs q ==> LENGTH evs <= B``;

(* E: what each gas-top site needs in the excuse case, the frame's run
   bounded from its entry: P up to the window's configuration j0, then W. *)
val j0 = ``j0:num``;
val E_hyps =
  let
    fun mentions c t = can (find_term (same_const c)) t
    val wh = filter (fn h => not (mentions ``normal_frame_symbolic_plan_own`` h orelse
                                  mentions ``joint_config_reachable`` h))
               (strip_conj (fst (dest_imp (snd (strip_forall window_gas_supplier_text)))))
    val ph = subst [nf_j |-> j0, nf_var "allow_own" |-> T, nf_var "own" |-> ``^vs0.vs_code``]
               (list_mk_conj [nf_inner, size_before])
    fun dedupe [] = []
      | dedupe (x :: xs) = x :: dedupe (filter (fn y => not (aconv x y)) xs)
    val keep = filter (fn h => not (List.exists (aconv h) nf_outer) andalso
                               not (is_eq h andalso aconv (lhs h) (rhs h)))
  in list_mk_conj (keep (dedupe (wh @ strip_conj ph)) @
       [``EL ^j0 (^nf_q0::^nf_qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 ^s0 oms0 om0 hs0 h0``,
        ``terminates (run_context fuel ^unit.cu_context ^vs0)``])
  end;
val E_text =
  let val outer_vs = [nf_rp, nf_unit, nf_cpl, nf_prog, ``fuel:num``]
      val inner_vs = filter (fn v => not (List.exists (aconv v) outer_vs)) (free_vars E_hyps)
  in list_mk_forall (outer_vs, mk_imp (list_mk_conj nf_outer,
       mk_exists (``N:num``, list_mk_forall (inner_vs, mk_imp (E_hyps,
         ``asm_run_bounded ^nf_lo (build_offset_to_pc ^prog) ^prog (2 * dimword (:256)) N
             (entry_asm_state ^vs0 ^nf_es0)``)))))
  end;
val () = if null (free_vars E_text) then ()
         else raise Fail "the excuse run text has a free variable";

val () = List.app (fn (n, t) =>
  (print ("\n==== " ^ n ^ " ====\n"); print_term t; print "\n"))
  [("P, prefix with count and gas", prefix_general_text),
   ("J, trace length bound", trace_bound_text),
   ("E, the frame's run in the excuse case", E_text)];

(* The four gas-top sites' excuse case, closed from P, W and J. *)
val W_vars = filter (fn v => not (aconv v n orelse aconv v pad)) vs;
val ast0 = mk_var ("ast0", type_of (mk_var ("ast", ``:asm_state``)));

Theorem excuse_run_from_prefix_window:
  ^(list_mk_imp ([prefix_general_text, window_gas_supplier_text, trace_bound_text], E_text))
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
  first_x_assum (mp_tac o SPECL (map (subst [nf_j |-> j0, nf_var "allow_own" |-> T,
                                             nf_var "own" |-> ``^vs0.vs_code``]) nf_inner_vars)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
  strip_tac >>
  `joint_config_reachable vs0 unit.cu_context
     (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0)` by
    (qpat_x_assum `EL j0 _ = _` (SUBST1_TAC o SYM) >>
     irule frameJointTraceTheory.joint_trace_reachable_at >> metis_tac[]) >>
  qpat_x_assum `EL j0 _ = _` (fn th => fs[th]) >>
  first_x_assum (mp_tac o SPECL (map (subst [ss0 |-> ``ss:sym_state``, ast0 |-> ``ast:asm_state``]) W_vars)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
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

(* E from P and W alone, with J discharged by joint_trace_length_bound. *)
Theorem excuse_run_from_prefix_window_bound:
  ^(list_mk_imp ([prefix_general_text, window_gas_supplier_text], E_text))
Proof
  ntac 2 DISCH_TAC >>
  ACCEPT_TAC (MATCH_MP (UNDISCH (UNDISCH excuse_run_from_prefix_window))
                joint_trace_length_bound)
QED

(* R34 (i): the DFT stage's excuse case gains termination at the stage's
   fuel map (I).  It follows from the theorem's own unconditional ctx_sim_fuel
   conjunct, whose proof uses clean lemmas only. *)
Theorem dft_ctx_sim_gas_oracle_excuse_terminates:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ C'.ctx_global_reserved = C.ctx_global_reserved /\
  o1_ctx_shape C /\
  ctx_labels_bound C vs'.vs_labels /\ o1_run_state_ok vs' ==>
  ?vs orc. gas_variant vs vs' /\ ctx_sim_fuel I D C C' vs vs' /\
       (!fuel s. run_context fuel C vs = Abort Revert_abort s ==>
          ?t. run_context fuel C' vs' = Abort Revert_abort t /\
              t.vs_returndata = s.vs_returndata) /\
       (o1_lowered_inv C vs ==>
          o1_lowered_inv C' vs' \/
          ((?eom. max_live_eom C' = SOME eom /\
             mem_inv (\ctx fn inst s. create_halt_exempt (lowered_mem_fact eom ctx) fn s \/
                                      lowered_mem_fact eom ctx fn inst s) C' vs') /\
           (!n. terminates (run_context n C vs) ==>
               ?u. run_context n C vs = Abort ExHalt_abort u /\
                 (oversized_create_abort C (Abort ExHalt_abort u) \/
                  u.vs_outcomes = [] /\ ~u.vs_call_ctx.cc_static /\
                  ?fn bb inst. MEM fn C.ctx_functions /\
                    lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
                    get_instruction bb u.vs_inst_idx = SOME inst /\
                    MEM inst.inst_opcode [CREATE; CREATE2])) /\
           !fuel. terminates (run_context fuel C vs) ==>
                  terminates (run_context fuel C' vs'))) /\
       (!fn inst t. raw_reachable vs' C' fn inst t ==>
         ?p d. ev_reachable orc vs' C' p d fn inst
           (t with vs_gas_readings := vs'.vs_gas_readings)) /\
       (!p d fn inst t. ev_reachable orc vs' C p d fn inst t ==>
         ?ws. raw_reachable vs C fn inst (t with vs_gas_readings := ws))
Proof
  strip_tac >>
  drule_all dftContractGasTheory.dft_ctx_sim_gas_oracle_excuse >>
  disch_then (qspec_then `D` (qx_choosel_then [`vs`, `orc`] strip_assume_tac)) >>
  qexistsl_tac [`vs`, `orc`] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  strip_tac >>
  qpat_x_assum `o1_lowered_inv C vs ==> _` (fn th => DISJ_CASES_TAC (UNDISCH th))
  >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  disj2_tac >> fs[] >> rpt strip_tac >>
  qpat_x_assum `ctx_sim_fuel I D C C' vs vs'`
    (mp_tac o SIMP_RULE std_ss [o1PassContractTheory.ctx_sim_fuel_def]) >>
  disch_then drule >> simp[] >>
  metis_tac[o1PassContractTheory.dead_result_rel_terminates]
QED

(* R34 (ii): the termination conjunct through CFG normalization, the stage
   after DFT, at its fuel map. *)
Theorem cfg_norm_stage_terminates:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C8 C9 /\
  o1_ctx_shape C8 /\ EVERY wf_ssa C8.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  (!fuel. terminates (run_context fuel C vs0) ==>
          terminates (run_context fuel C8 vs)) ==>
  !fuel. terminates (run_context fuel C vs0) ==>
         terminates (run_context (cfg_norm_fuel C9 fuel) C9 vs)
Proof
  rpt strip_tac >>
  `terminates (run_context fuel C8 vs)` by metis_tac[] >>
  drule_all o1ContractCfgNormTheory.cfg_norm_stage_run_fuel >>
  disch_then (qspec_then `D` assume_tac) >>
  metis_tac[o1PassContractTheory.dead_result_rel_terminates]
QED

(* R35 (ruling 9972ccf0 item 2(iii)): the gas-top site's excuse case from
   case 3 (create_halt_exempt or the lowered memory fact at every reachable
   configuration, and termination).  Along the compiled run's joint trace
   either no configuration fails the prefix guard (branch B: the prefix runs
   to the trace's last configuration, where the run ends), or a first one j0
   does (branch A).  At j0 the memory line gives the exemption (E, through
   W) or the lowered fact, whose ranges disjunct gives the guard, so j0 is a
   decode read (E_dec, through decode_active_protected_suffix) or forwards a
   revert. *)
fun mentions_any vs t = List.exists (fn v => List.exists (aconv v) (free_vars t)) vs;
fun has_const c t = can (find_term (same_const c)) t;
val E_conjs = strip_conj E_hyps;
val window_only = filter (fn h => has_const ``create_halt_run`` h orelse mentions_any [bb, j] h) E_conjs;
fun branch_A_text at_j0 =
  let val hyps = list_mk_conj (filter (fn h => not (List.exists (aconv h) window_only)) E_conjs @
                               [at_j0])
      val outer_vs = [nf_rp, nf_unit, nf_cpl, nf_prog, ``fuel:num``]
      val inner_vs = filter (fn v => not (List.exists (aconv v) outer_vs)) (free_vars hyps)
  in list_mk_forall (outer_vs, mk_imp (list_mk_conj nf_outer,
       mk_exists (``N:num``, list_mk_forall (inner_vs, mk_imp (hyps,
         ``asm_run_bounded ^nf_lo (build_offset_to_pc ^prog) ^prog (2 * dimword (:256)) N
             (entry_asm_state ^vs0 ^nf_es0)``)))))
  end;
val E_dec_text = branch_A_text ``decode_read_at fn0 inst0 ^s0``;
val E_rf_text = branch_A_text ``in_revert_forward fn0 ^s0``;

val nf_qlast = nf_var "qlast";
val nf_evs_v = nf_var "evs";
val B_inner = subst [nf_j |-> ``LENGTH ^nf_evs_v``, nf_var "allow_own" |-> T,
                     nf_var "own" |-> ``^vs0.vs_code``]
                (list_mk_conj [nf_inner, subst [nf_j |-> ``SUC (LENGTH ^nf_evs_v)``] size_before]);
val B_hyps = list_mk_conj (filter (fn h => not (List.exists (aconv h) nf_outer) andalso
                                         not ((is_eq h orelse numSyntax.is_leq h) andalso
                                              aconv (rand (rator h)) (rand h)))
                                  (strip_conj B_inner) @
  [``^nf_qlast = JointConfig stk PG G tn fn inst s oms om hs h``,
   ``~in_revert_forward fn s /\ focus_s7_symbolic_guard_own ^nf_lo ^nf_cpl fn inst s``,
   ``!e q'. ~joint_transition ^nf_unit.cu_context ^nf_qlast e q'``,
   ``terminates (run_context fuel ^nf_unit.cu_context ^vs0)``]);
val E_B_text =
  let val outer_vs = [nf_rp, nf_unit, nf_cpl, nf_prog, ``fuel:num``]
      val inner_vs = filter (fn v => not (List.exists (aconv v) outer_vs)) (free_vars B_hyps)
  in list_mk_forall (outer_vs, mk_imp (list_mk_conj nf_outer,
       mk_exists (``N:num``, list_mk_forall (inner_vs, mk_imp (B_hyps,
         ``asm_run_bounded ^nf_lo (build_offset_to_pc ^prog) ^prog (2 * dimword (:256)) N
             (entry_asm_state ^vs0 ^nf_es0)``)))))
  end;

val site_vars = [nf_rp, nf_unit, nf_cpl, nf_prog, nf_lo, ``env:string |-> word8 list``,
                 vs0, nf_es0, ``fuel:num``];
val site_hyps =
  list_mk_conj (filter (fn h => null (filter (fn v => not (List.exists (aconv v) site_vars))
                                              (free_vars h)) andalso
                               not (List.exists (aconv h) nf_outer))
                       E_conjs @
  [``max_live_eom ^nf_unit.cu_context = SOME eom``,
   ``mem_inv (\ctx fn inst s. create_halt_exempt (lowered_mem_fact eom ctx) fn s \/
                              lowered_mem_fact eom ctx fn inst s) ^nf_unit.cu_context ^vs0``,
   ``mem_inv (\ctx fn inst s. inst_create_size_ok inst s) ^nf_unit.cu_context ^vs0``,
   ``code_end_offset_ok (\ctx fn inst u. raw_reachable ^vs0 ctx fn inst u /\
                           ~in_static_abort_prefix fn u) ^nf_unit.cu_context``]);
val site_text =
  let val outer_vs = [nf_rp, nf_unit, nf_cpl, nf_prog, ``fuel:num``]
      val inner_vs = filter (fn v => not (List.exists (aconv v) outer_vs)) (free_vars site_hyps)
  in list_mk_forall (outer_vs, mk_imp (list_mk_conj nf_outer,
       mk_exists (``N:num``, list_mk_forall (inner_vs, mk_imp (site_hyps,
         ``asm_run_bounded ^nf_lo (build_offset_to_pc ^prog) ^prog (2 * dimword (:256)) N
             (entry_asm_state ^vs0 ^nf_es0)``)))))
  end;
val () = List.app (fn (l, t) =>
  if null (free_vars t) then (print ("\n==== " ^ l ^ " ====\n"); print_term t; print "\n")
  else raise Fail ("free variable in " ^ l))
  [("E_dec, branch A at a decode read", E_dec_text),
   ("E_rf, branch A at a revert forward", E_rf_text),
   ("E_B, branch B, no failing configuration", E_B_text),
   ("SITE, the gas top's excuse case from case 3", site_text)];
