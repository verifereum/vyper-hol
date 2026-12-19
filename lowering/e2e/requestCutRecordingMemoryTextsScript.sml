Theory requestCutRecordingMemoryTexts
Ancestors
  requestCutSelectedReplay requestCutReplayJoin requestCutCoveredInvariants
  requestCutReplaySuffix dftWaveStaticMemoryInv jointRequestCut e2eRequestCutDefs

(* Statement texts for the request-cut recording route without the admitted
   all-visit step: the recording branch takes its per-request memory conjunct
   from the replay's own trace rows, and the chain below it states its memory
   conjunct for static runs only.  Terms and checks only; statements read at
   be2d136faa. *)

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else if not (null (free_vars t)) then raise Fail ("free variables in " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");
fun close_tm t = list_mk_forall (free_vars t, t);
fun body t = snd (strip_forall t);
fun one label xs = case xs of [x] => x | _ => raise Fail (label ^ ": " ^ Int.toString (length xs));
fun mem_tm t ts = List.exists (aconv t) ts;
fun minus xs ys = List.filter (fn x => not (mem_tm x ys)) xs;
fun mentions name t = can (find_term (fn x => is_const x andalso fst (dest_const x) = name)) t;
fun show tag ts = app (fn t => print ("  [" ^ tag ^ "] " ^ term_to_string t ^ "\n")) ts;
fun split_stmt t = let val (a, c) = dest_imp (body t) in (strip_conj a, strip_conj c) end;

(* Byte copy of request_cut_trace_before_memory_failure[local] at be2d136faa, requestCutSelectedReplayScript.sml:239 *)
val before_failure_stored = ``  EVERY wf_function C.ctx_functions /\
  joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\
  joint_trace vs0 C q1 evs' qs' q' /\
  ~lowered_mem_ok eom (w2n s.vs_initial_fmp) C fn inst s /\
  j <= LENGTH evs' /\
  (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
    i < j /\ EL i (q1::qs') = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
    lowered_mem_ok eom (w2n s1.vs_initial_fmp) C fn1 inst1 s1) ==>
  j <= LENGTH evs``;
(* Byte copy of request_cut_plain_trace_guards[local] at be2d136faa, requestCutSelectedReplayScript.sml:263 *)
val plain_guards_stored = ``  EVERY wf_function C.ctx_functions /\
  mem_inv (\ctx fn i s. request_cut k s /\ ~in_static_abort_prefix fn s ==>
                         lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn i s) C vs0 /\
  code_end_offset_ok (\ctx fn i s.
    raw_reachable vs0 ctx fn i s /\ request_cut k s /\ ~in_static_abort_prefix fn s) C /\
  joint_trace vs0 C q0 evs qs qlast /\ j <= LENGTH evs /\
  EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  request_cut k s /\ ~in_static_abort_prefix fn s ==>
  lowered_mem_ok eom (w2n s.vs_initial_fmp) C fn inst s /\
  code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s) C``;

(* 1. The new local bound, in the style of
   request_cut_trace_before_memory_failure[local]: the recorded request at the
   replay's stop (k < LENGTH s.vs_requests) in place of the memory failure
   there.  The use site needs the strict bound, so that the cut index is one
   of the replay row's indices (m < LENGTH evs9). *)
val cut_index_before_recorded_stop = ``
  EVERY wf_function C.ctx_functions /\
  joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\
  joint_trace vs0 C q1 evs' qs' q' /\
  k < LENGTH s.vs_requests /\
  j <= LENGTH evs' /\
  EL j (q1::qs') = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
  request_cut k s1 ==>
  j < LENGTH evs``;
val () =
  let val (oh, oc) = split_stmt before_failure_stored
      val (nh, nc) = split_stmt cut_index_before_recorded_stop
      val gone = minus oh nh and added = minus nh oh
  in if length gone = 2 andalso length added = 3 andalso
        List.exists (mentions "lowered_mem_ok") gone andalso
        not (List.exists (mentions "lowered_mem_ok") (nh @ nc))
     then (print "cut_index_before_recorded_stop: DIFFERS FROM request_cut_trace_before_memory_failure[local] (be2d136faa :239) BY EXACTLY THESE HYPOTHESES AND THE CONCLUSION; NO lowered_mem_ok IN IT\n";
           show "removed" gone; show "added" added;
           print ("  [conclusion] " ^ term_to_string (hd oc) ^ "  ->  " ^ term_to_string (hd nc) ^ "\n"))
     else raise Fail "cut_index_before_recorded_stop: not as built"
  end;
val () = print_text "cut_index_before_recorded_stop[local]" (close_tm cut_index_before_recorded_stop);

(* request_cut_plain_trace_guards[local] keeps only its code-end half: the
   memory half comes from the replay's rows. *)
val plain_guards_new =
  let val (oh, oc) = split_stmt plain_guards_stored
      val mem = one "plain guards mem_inv" (List.filter (mentions "mem_inv") oh)
      val lo = one "plain guards memory conclusion" (List.filter (mentions "lowered_mem_ok") oc)
  in mk_imp (list_mk_conj (minus oh [mem]), list_mk_conj (minus oc [lo])) end;
val () =
  let val (oh, oc) = split_stmt plain_guards_stored
      val (nh, nc) = split_stmt plain_guards_new
  in if length (minus oh nh) = 1 andalso null (minus nh oh) andalso
        length (minus oc nc) = 1 andalso null (minus nc oc) andalso
        not (mentions "lowered_mem_ok" plain_guards_new)
     then (print "request_cut_plain_trace_guards[local]: NEW = STORED (be2d136faa :263) WITHOUT ITS mem_inv HYPOTHESIS AND ITS lowered_mem_ok CONCLUSION; NOTHING ELSE\n";
           show "removed hypothesis" (minus oh nh); show "removed conclusion" (minus oc nc))
     else raise Fail "plain guards not as built"
  end;
val () = print_text "request_cut_plain_trace_guards[local], NEW" (close_tm plain_guards_new);

(* 2. request_cut_recording_through_o1 without its memory conjunct. *)
val through_stored = concl requestCutReplayJoinTheory.request_cut_recording_through_o1;
val through_new =
  let val (h, c) = dest_imp (body through_stored)
      val cs = strip_conj c
      val m = one "recording memory conjunct" (List.filter (mentions "lowered_mem_ok") cs)
  in mk_imp (h, list_mk_conj (minus cs [m])) end;
val () =
  let val (oh, oc) = split_stmt through_stored
      val (nh, nc) = split_stmt through_new
  in if null (minus oh nh) andalso null (minus nh oh) andalso
        length (minus oc nc) = 1 andalso null (minus nc oc) andalso
        not (mentions "lowered_mem_ok" (snd (dest_imp through_new)))
     then (print "request_cut_recording_through_o1: NEW = STORED (be2d136faa) WITHOUT ONE CONCLUSION CONJUNCT; HYPOTHESES aconv; NOTHING ELSE\n";
           show "removed" (minus oc nc))
     else raise Fail "through not as built"
  end;
val () = print_text "request_cut_recording_through_o1, NEW" (close_tm through_new);

(* 3. The memory conjunct of request_cut_covered_invariants and
   request_cut_dft_cfg_invariants for static runs only, in the conclusion:
   the non-static user (request_cut_recording_through_o1) still reads their
   code-end conjunct. *)
val static_vs0 = ``(vs0:venom_state).vs_call_ctx.cc_static``;
fun static_mem label th =
  let val stored = concl th
      val (h, c) = dest_imp (body stored)
      val cs = strip_conj c
      val m = one (label ^ " memory conjunct") (List.filter (mentions "mem_inv") cs)
      val new = mk_imp (h, list_mk_conj (List.map (fn x => if aconv x m then mk_imp (static_vs0, x) else x) cs))
      val (nh, nc) = split_stmt new
      val (oh, oc) = split_stmt stored
      val back = mk_imp (h, list_mk_conj (List.map (fn x =>
        if is_imp_only x andalso aconv (fst (dest_imp x)) static_vs0 then snd (dest_imp x) else x) nc))
  in if aconv back (body stored) andalso null (minus oh nh) andalso null (minus nh oh) andalso
        length (minus oc nc) = 1
     then (print (label ^ ": NEW = STORED (be2d136faa) WITH ITS mem_inv CONCLUSION UNDER vs0.vs_call_ctx.cc_static ==>; HYPOTHESES aconv; NOTHING ELSE\n");
           show "now static only" [m])
     else raise Fail (label ^ " not as built");
     print_text (label ^ ", NEW") (close_tm new);
     new
  end;
val covered_new = static_mem "request_cut_covered_invariants"
  requestCutCoveredInvariantsTheory.request_cut_covered_invariants;
val dft_cfg_new = static_mem "request_cut_dft_cfg_invariants"
  requestCutReplaySuffixTheory.request_cut_dft_cfg_invariants;

(* 5. The two-case DFT transport under the cut, for static runs:
   dft_static_lowered_mem_violation_source_write needs the fact at every
   source visit, and request_cut_dft_cfg_invariants holds it only inside the
   cut.  Its static branch is the whole proof. *)
val under_stored = concl dftWaveStaticMemoryInvTheory.dft_ev_lowered_inv_wave_static_abort_under_requests;
val static_s = ``(s:venom_state).vs_call_ctx.cc_static``;
val under_new =
  let val (h, c) = dest_imp (body under_stored)
      val hs = strip_conj h
      val layout = one "code_layout_valid s" (List.filter (mentions "code_layout_valid") hs)
      fun ins [] = []
        | ins (x :: xs) = if aconv x layout then x :: static_s :: xs else x :: ins xs
  in mk_imp (list_mk_conj (ins hs), c) end;
val () =
  let val (oh, oc) = split_stmt under_stored
      val (nh, _) = split_stmt under_new
  in if ListPair.allEq (fn (a, b) => aconv a b) (minus nh oh, [static_s]) andalso null (minus oh nh) andalso
        aconv (snd (dest_imp under_new)) (snd (dest_imp (body under_stored)))
     then print "dft_ev_lowered_inv_wave_static_abort_under_requests: NEW = STORED (be2d136faa) WITH THE ONE HYPOTHESIS s.vs_call_ctx.cc_static AFTER code_layout_valid s; CONCLUSION aconv; NOTHING ELSE\n"
     else raise Fail "under_requests not as built"
  end;
val () = print_text "dft_ev_lowered_inv_wave_static_abort_under_requests, NEW" (close_tm under_new);

(* 4. T6 is not restated: its stored memory conjunct, as the recording
   branch must give it. *)
val t6_stored = concl requestCutSelectedReplayTheory.focus_finalizer_selected_request_replay_own;
val texts = [cut_index_before_recorded_stop, plain_guards_new, through_new, covered_new, dft_cfg_new, under_new];
val () =
  if not (List.exists (fn t => can (find_term (aconv (body t6_stored))) t) texts) andalso
     List.all (fn t => not (aconv (body t) (body t6_stored))) texts
  then print "T6 (focus_finalizer_selected_request_replay_own): NOT RESTATED; NO TEXT HERE CONTAINS IT; ITS STORED STATEMENT AT be2d136faa STANDS\n"
  else raise Fail "T6 touched";
