Theory focusCreateWrapperTexts
Ancestors
  gasFocusWalkInventoryReplay dftWaveStaticMemoryInv

(* Statement texts for the focus replay under the CREATE effects row: the
   failing-visit bound the stopped-filling replay uses, the exit join without
   the static flag, and the replay's statement with the create case.
   Nothing here is a theorem: each text is checked to be a closed
   proposition and printed. *)

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else if not (null (free_vars t)) then raise Fail ("free variables in " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");

fun close_tm t = list_mk_forall (free_vars t, t);

fun check label b = if b then () else raise Fail label;

(* Byte copies of oversize_cause and excuse_trace in requestCutTraceTextsScript.sml. *)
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

fun excuse_trace_x X C vs = ``
  ?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
    max_live_eom ^C = SOME eom /\
    joint_trace ^vs ^C q0 evs qs qlast /\ j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
    (!i stk PG G tn fn inst s oms om hs h.
       i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
       lowered_mem_fact eom ^C fn inst s /\ inst_create_size_ok inst s) /\
    ~lowered_mem_fact eom ^C fn0 inst0 s0 /\
    create_halt_exempt (\fn' i u. lowered_mem_fact eom ^C fn' i u /\
                                   (^X \/ inst_create_size_ok i u))
      fn0 s0``;

fun excuse_trace C vs = excuse_trace_x (oversize_cause C vs) C vs;

(* ===== 1. A failing target visit, create-aware.  The use of
   dft_ev_lowered_mem_violation_source_write_available in the replay's
   memory_before_visit, restated: its non-static arm rests on the admitted
   step of dft_ev_lowered_inv_under_requests, whose restatement adds a
   source create.  This text is lowered_inv_under_requests at
   k = LENGTH t.vs_requests with the available lemma's full source cover,
   which gives the clipped one; a static frame keeps the lemma's static
   source write, a non-static one gets the halting source create or the
   cut case at k.  Gas agreement is asked at the failing visit only. *)
val avail = concl dftWaveStaticMemoryInvTheory.dft_ev_lowered_mem_violation_source_write_available;
val avail_hyps = strip_conj (fst (dest_imp avail));
val avail_static = snd (dest_imp avail);
val luir = snd (strip_forall (concl dftWaveStaticMemoryInvTheory.lowered_inv_under_requests));
val luir_hyps = strip_conj (fst (dest_imp luir));
val () = check "available lemma: 11 hypotheses" (length avail_hyps = 11);
val () = check "lowered_inv_under_requests: 12 hypotheses" (length luir_hyps = 12);
val () = check "shared frame hypotheses"
  (ListPair.all (uncurry aconv) (List.take (avail_hyps, 8), List.take (luir_hyps, 8)));
val () = check "available lemma: failing fact as read"
  (aconv (List.nth (avail_hyps, 10)) ``~lowered_mem_fact eom C' fn' inst t``);
val () = check "lowered_inv_under_requests: target visit as read"
  (aconv (List.nth (luir_hyps, 9))
     ``ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings)``);
val () = check "lowered_inv_under_requests: gas premise 11th"
  (is_imp (List.nth (luir_hyps, 10)));

val violation_text = close_tm (mk_imp (list_mk_conj (List.take (avail_hyps, 9) @ [
  List.nth (luir_hyps, 9), List.nth (avail_hyps, 10), List.nth (luir_hyps, 10)]),
  mk_disj (avail_static, ``
    ~s.vs_call_ctx.cc_static /\
    ?fn7 c sr. fn' = dft_fn fn7 /\ ev_reachable orc s C p d fn7 c sr /\
      MEM c.inst_opcode [CREATE; CREATE2] /\
      LENGTH sr.vs_requests <= LENGTH t.vs_requests /\
      (ev_step orc p d 0 C c sr = Abort ExHalt_abort (halt_state (set_returndata [] sr)) \/
       LENGTH sr.vs_requests = LENGTH t.vs_requests /\
       ?u. ev_step orc p d 0 C c sr = OK u /\ LENGTH t.vs_requests < LENGTH u.vs_requests)``)));
val () = print_text "1: failing target visit, static source write or source create"
  violation_text;

(* ===== 2. The exit join without the static flag and the memory facts:
   focus_selected_static_exit_join with its static hypothesis and its
   memory hypothesis and conclusion removed.  The static join is this
   plus the memory conversion; the create finish carries the excuse
   beside it. *)
val join = concl gasFocusWalkInventoryReplayTheory.focus_selected_static_exit_join;
val join_hyps = strip_conj (fst (dest_imp join));
val join_concl = strip_conj (snd (dest_imp join));
val () = check "join: 11 hypotheses" (length join_hyps = 11);
val () = check "join: 6 conclusions" (length join_concl = 6);
val static_v = ``vs0.vs_call_ctx.cc_static``;
val () = check "join: static first" (aconv (hd join_hyps) static_v andalso
                                     aconv (hd join_concl) static_v);
val () = check "join: memory hypothesis 8th" (is_exists (List.nth (join_hyps, 7)));
val () = check "join: memory conclusion 5th" (is_exists (List.nth (join_concl, 4)));
fun drop_nth n l = List.take (l, n) @ List.drop (l, n + 1);
val join_text = close_tm (mk_imp (
  list_mk_conj (drop_nth 6 (tl join_hyps)),
  list_mk_conj (drop_nth 3 (tl join_concl))));
val () = print_text "2: exit join without the static flag and memory" join_text;

(* ===== 3. focus_stopped_filling_replay_for with the create case.  The
   oracle and static branches are unchanged; the third branch is the
   static one in a non-static frame with the shared excuse text at the
   output context in place of the memory facts. *)
val replay = concl gasFocusWalkInventoryReplayTheory.focus_stopped_filling_replay_for;
val (replay_hyps, replay_concl) = dest_imp replay;
val (oracle_branch, static_branch) = dest_disj replay_concl;
val static_parts = strip_conj static_branch;
val () = check "replay: static branch has 6 parts" (length static_parts = 6);
val () = check "replay: static flag first" (aconv (hd static_parts) static_v);
val () = check "replay: memory 5th" (is_exists (List.nth (static_parts, 4)));
val create_branch = list_mk_conj (
  mk_neg static_v :: List.take (tl static_parts, 3) @
  [excuse_trace ``out.po_unit.cu_context`` ``vs0:venom_state``, List.nth (static_parts, 5)]);
val replay_text = close_tm (mk_imp (replay_hyps,
  list_mk_disj [oracle_branch, static_branch, create_branch]));
val () = print_text "3: stopped-filling replay with the create case" replay_text;

(* ===== Against the create branch of the combined replay text: that branch
   is [~static, static_parts 3, excuse_trace, static_parts 5].  Text 2's
   conclusion, after the simulation and abort-request lines, gives the
   guarded off-static code-end fact and the source ExHalt line. *)
val join_text_concl = strip_conj (snd (dest_imp (snd (strip_forall join_text))));
val () = check "text 2: 4 conclusions" (length join_text_concl = 4);
val () = check "text 2 code-end = create branch line 2"
  (aconv (List.nth (join_text_concl, 2)) (List.nth (static_parts, 3)));
val () = check "text 2 ExHalt line = create branch line 4"
  (aconv (List.nth (join_text_concl, 3)) (List.nth (static_parts, 5)));
val () = print "TEXT 2 CONCLUSION GIVES CREATE BRANCH LINES 2 AND 4\n";
