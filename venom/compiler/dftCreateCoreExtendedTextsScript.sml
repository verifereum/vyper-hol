Theory dftCreateCoreExtendedTexts
Ancestors
  dftCreateHaltedPositions dftCreateWalkReference dftCreateHaltCore dftPacketReservedGas
  dftCreateRowsStageTexts createHaltRun createHaltDefs dftGasAheadDefs venomInst venomState list rich_list

(* The oracle's values at the GAS reads ahead in the block, up to the first
   INVOKE, past those that still have a reading. *)
Definition gas_pad_def:
  gas_pad orc p d bb t =
    MAP (\i. orc (p,d,i.inst_id))
      (DROP (LENGTH t.vs_gas_readings)
        (FILTER (\i. i.inst_opcode = GAS)
          (FST (SPLITP (\i. i.inst_opcode = INVOKE)
                  (DROP t.vs_inst_idx bb.bb_instructions)))))
End

fun var_named tm n = valOf (List.find (fn v => fst (dest_var v) = n) (free_vars tm));
fun print_text name tm =
  (print ("\n=== " ^ name ^ " ===\n"); print_term tm; print "\n");

(* create_halt_exempt_def's new text: the walk on the given state with its
   readings extended by some list. *)
val create_halt_exempt_new_text = ``
  !M fn s. create_halt_exempt M fn s <=>
    ~s.vs_call_ctx.cc_static /\
    ?pad bb j. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
               create_halt_run M fn bb j {}
                 (s with vs_gas_readings := s.vs_gas_readings ++ pad)``;

(* The core's new premise: reserved_gas_agree_budget's first conjunct at the
   core's state t and function fn'. *)
val budget_first =
  hd (strip_conj (snd (dest_imp (concl (SPEC_ALL reserved_gas_agree_budget)))));
fun new_premise tm =
  let
    val olds = map (var_named budget_first) ["orc", "p", "d", "s", "fn"]
    val news = map (var_named tm) ["orc", "p", "d", "t", "fn'"]
    val tys = List.foldl (fn ((a, b), acc) => match_type (type_of (inst acc a)) (type_of b) @ acc)
                [] (ListPair.zip (olds, news))
  in subst (ListPair.map (fn (a, b) => inst tys a |-> b) (olds, news)) (inst tys budget_first) end;

fun old_premise tm =
  let
    val orc = var_named tm "orc"
    val p = var_named tm "p"
    val d = var_named tm "d"
    val fnv = var_named tm "fn'"
    val t = var_named tm "t"
    val k = var_named tm "k"
  in ``gas_ahead_agree_upto ^orc ^p ^d ^fnv ^t (^k - LENGTH (^t).vs_requests)`` end;
fun clipped tm =
  let
    val t = var_named tm "t"
    val k = var_named tm "k"
  in ``^t with vs_outcomes := TAKE (^k - LENGTH (^t).vs_requests) (^t).vs_outcomes`` end;
fun padded tm bb =
  let
    val orc = var_named tm "orc"
    val p = var_named tm "p"
    val d = var_named tm "d"
    val t = var_named tm "t"
  in ``^t with vs_gas_readings := (^t).vs_gas_readings ++ gas_pad ^orc ^p ^d ^bb ^t`` end;
fun extended tm bb =
  let
    val orc = var_named tm "orc"
    val p = var_named tm "p"
    val d = var_named tm "d"
    val t = var_named tm "t"
    val k = var_named tm "k"
  in ``^t with <|vs_gas_readings := (^t).vs_gas_readings ++ gas_pad ^orc ^p ^d ^bb ^t;
                vs_outcomes := TAKE (^k - LENGTH (^t).vs_requests) (^t).vs_outcomes|>`` end;

fun occurrences small big = length (find_terms (aconv small) big);
fun expect_once what small big =
  if occurrences small big = 1 then () else raise Fail (what ^ ": not exactly one occurrence");

(* Premise swapped and the walk hypothesis moved to the extended state; the
   back-substitution check shows nothing else moved. *)
fun restate name th =
  let
    val c = concl (SPEC_ALL th)
    val (ante, concl') = dest_imp c
    val bb' = var_named c "bb'"
    val (og, ng, oc, nc) = (old_premise c, new_premise c, clipped c, extended c bb')
    val () = expect_once (name ^ " premise") og ante
    val () = expect_once (name ^ " clipped walk state") oc ante
    val restated = mk_imp (subst [og |-> ng, oc |-> nc] ante, concl')
    val back = subst [ng |-> og, nc |-> oc] restated
  in if aconv back c then restated else raise Fail (name ^ ": back-substitution differs") end;

(* The core: premise swapped; beside the exemption, the walk on the
   extended state. *)
val core_c = concl (SPEC_ALL dft_create_halt_core);
val core_bb = mk_var ("bb", optionSyntax.dest_option (snd (strip_fun (type_of ``lookup_block``))));
val dft_create_halt_core_text =
  let
    val (ante, concl') = dest_imp core_c
    val (og, ng) = (old_premise core_c, new_premise core_c)
    val () = expect_once "core premise" og ante
   
    val fn' = var_named core_c "fn'"
    val t = var_named core_c "t"
    val eom = var_named core_c "eom"
    val C' = var_named core_c "C'"
    val walk = ``?^core_bb j. lookup_block (^t).vs_current_bb (^fn').fn_blocks = SOME ^core_bb /\
                   create_halt_run (lowered_mem_fact ^eom ^C') ^fn' ^core_bb j {}
                     ^(extended core_c core_bb)``
  in mk_imp (subst [og |-> ng] ante, mk_conj (concl', walk)) end;

(* The one step each restated proof takes in place of its old premise. *)
val gas_pad_agree_text =
  let
   
    val orc = var_named core_c "orc"
    val p = var_named core_c "p"
    val d = var_named core_c "d"
    val fn' = var_named core_c "fn'"
    val t = var_named core_c "t"
  in ``^(new_premise core_c) /\
       lookup_block (^t).vs_current_bb (^fn').fn_blocks = SOME ^core_bb ==>
       gas_ahead_agree ^orc ^p ^d ^fn'
         (^t with <|vs_gas_readings := (^t).vs_gas_readings ++ gas_pad ^orc ^p ^d ^core_bb ^t;
                    vs_outcomes := os|>)`` end;

val walk_reference_create_prefix_text = restate "walk_reference_create_prefix" walk_reference_create_prefix;
val walk_reference_at_create_text = restate "walk_reference_at_create" walk_reference_at_create;
val walk_reference_stop_cause_text = restate "walk_reference_stop_cause" walk_reference_stop_cause;
val halted_positions_text = restate "halted_positions" halted_positions;
val halted_stop_tie_text = restate "halted_stop_tie" halted_stop_tie;
val halted_request_bound_text = restate "halted_request_bound" halted_request_bound;

(* halted_real_walk: also its concluded walk moves to the extended state. *)
val halted_real_walk_text =
  let
    val c = concl (SPEC_ALL halted_real_walk)
    val (ante, rq_walk) = dest_imp (restate "halted_real_walk" halted_real_walk)
    val (rq, walk) = dest_conj rq_walk
    val (f, args) = strip_comb walk
    val t = var_named c "t"
    val () = if aconv (last args) t then () else raise Fail "halted_real_walk: walk not on t"
  in mk_imp (ante, mk_conj (rq, list_mk_comb (f, butlast args @ [padded c (var_named c "bb'")]))) end;

(* lowered_inv_under_requests as at dftCreateRowsStageTextsScript.sml:7 on the
   rows head, then with only its gas line (:17) moved to the new premise under
   the same guard and the memory fact's failure at the row's own instance.
   Not among the plan session's six points. *)
val lowered_inv_under_requests_old = ``
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  (!p d fn inst u. ev_reachable orc s C p d fn inst u /\
    LENGTH u.vs_requests <= k ==>
    in_static_abort_prefix fn u \/ lowered_mem_fact eom C fn inst u) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  (~s.vs_call_ctx.cc_static ==> gas_ahead_agree_upto orc p d fn' t (k - LENGTH t.vs_requests)) /\
  LENGTH t.vs_requests <= k ==>
  in_static_abort_prefix fn' t \/ lowered_mem_fact eom C' fn' inst t \/
  create_halt_exempt (lowered_mem_fact eom C') fn'
    (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes)
``;
val lowered_inv_under_requests_text =
  let
    val c = lowered_inv_under_requests_old
    val fact = list_mk_comb (``lowered_mem_fact``,
                 map (var_named c) ["eom", "C'", "fn'", "inst", "t"])
    val () = expect_once "lowered_inv_under_requests memory fact" fact c
    val (og, ng) = (old_premise c, mk_imp (mk_neg fact, new_premise c))
    val () = expect_once "lowered_inv_under_requests premise" og c
    val restated = subst [og |-> ng] c
  in if aconv (subst [ng |-> og] restated) c then restated
     else raise Fail "lowered_inv_under_requests: back-substitution differs" end;

(* create_halt_exempt_exec_block_abort (createHaltRunScript.sml:562): the
   abort is of the block run from the state with the exemption's own pad. *)
val create_halt_exempt_exec_block_abort_old =
  concl (SPEC_ALL create_halt_exempt_exec_block_abort);
val create_halt_exempt_exec_block_abort_text = ``
  create_halt_exempt M fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  EVERY inst_wf bb.bb_instructions ==>
  ?pad a u. exec_block fuel ctx bb (s with vs_gas_readings := s.vs_gas_readings ++ pad) =
            Abort a u``;
val () =
  if aconv (fst (dest_imp create_halt_exempt_exec_block_abort_old))
           (fst (dest_imp create_halt_exempt_exec_block_abort_text)) then ()
  else raise Fail "create_halt_exempt_exec_block_abort: hypotheses differ";

val texts =
  [("create_halt_exempt_def (new equation)", create_halt_exempt_new_text),
   ("dft_create_halt_core", dft_create_halt_core_text),
   ("gas_pad_agree", gas_pad_agree_text),
   ("walk_reference_create_prefix", walk_reference_create_prefix_text),
   ("walk_reference_at_create", walk_reference_at_create_text),
   ("walk_reference_stop_cause", walk_reference_stop_cause_text),
   ("halted_positions", halted_positions_text),
   ("halted_stop_tie", halted_stop_tie_text),
   ("halted_request_bound", halted_request_bound_text),
   ("halted_real_walk", halted_real_walk_text),
   ("lowered_inv_under_requests (not among the six points)", lowered_inv_under_requests_text),
   ("create_halt_exempt_exec_block_abort", create_halt_exempt_exec_block_abort_text)];
val () = List.app (uncurry print_text) texts;
val () = List.app (fn (n, t) => if type_of t = bool andalso null (type_vars_in_term t) then ()
                                else raise Fail (n ^ ": not a closed-type boolean")) texts;
