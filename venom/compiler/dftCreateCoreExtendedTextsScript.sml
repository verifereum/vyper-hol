Theory dftCreateCoreExtendedTexts
Ancestors
  dftCreateHaltedPositions dftCreateWalkReference dftCreateHaltCore dftPacketReservedGas
  dftCreateRowsStageTexts createHaltDefs dftGasAheadDefs venomInst venomState list rich_list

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

(* The exemption with the pad named: the block gas_pad reads is bound outside.
   Its memory predicate lowered_mem_fact is blind to the reading list:
   lowered_mem_fact_gas_readings (dftContractGasScript.sml:232). *)
fun exempt_extended tm =
  let
    val fn' = var_named tm "fn'"
    val t = var_named tm "t"
    val eom = var_named tm "eom"
    val C' = var_named tm "C'"
    val bb = mk_var ("bb", optionSyntax.dest_option (snd (strip_fun (type_of ``lookup_block``))))
  in ``?^bb. lookup_block (^t).vs_current_bb (^fn').fn_blocks = SOME ^bb /\
             create_halt_exempt (lowered_mem_fact ^eom ^C') ^fn' ^(extended tm bb)`` end;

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

(* The core: premise swapped; the conclusion is the exemption on the
   extended clipped state, the pad named. *)
val core_c = concl (SPEC_ALL dft_create_halt_core);
val core_bb = mk_var ("bb", optionSyntax.dest_option (snd (strip_fun (type_of ``lookup_block``))));
val dft_create_halt_core_text =
  let
    val (ante, _) = dest_imp core_c
    val (og, ng) = (old_premise core_c, new_premise core_c)
    val () = expect_once "core premise" og ante
    val ante' = subst [og |-> ng] ante
  in if aconv (subst [ng |-> og] ante') ante then mk_imp (ante', exempt_extended core_c)
     else raise Fail "dft_create_halt_core: back-substitution differs" end;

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
    val () = if aconv (subst [ng |-> og] restated) c then ()
             else raise Fail "lowered_inv_under_requests: back-substitution differs"
    val (ante, disj) = dest_imp restated
    val (d1, rest) = dest_disj disj
    val (d2, d3) = dest_disj rest
    val () = if is_comb d3 andalso same_const (fst (strip_comb d3)) ``create_halt_exempt``
             then () else raise Fail "lowered_inv_under_requests: third disjunct"
  in mk_imp (ante, list_mk_disj [d1, d2, exempt_extended c]) end;

(* Under the full gas_ahead_agree the pad is zeros. *)
val gas_pad_zeros_text = ``
  gas_ahead_agree (orc : (num # num) list # num # num -> 256 word) p d fn t /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bb ==>
  gas_pad orc p d bb t = REPLICATE (LENGTH (gas_pad orc p d bb t)) 0w``;

(* Zero unpad: readings extended by zeros give the walk on the state, for a
   memory predicate that holds on the state when it holds with zeros added. *)
val create_halt_run_zero_unpad_text = ``
  (!f i u m. (M : ir_function -> instruction -> venom_state -> bool) f i (u with vs_gas_readings := u.vs_gas_readings ++ REPLICATE m 0w) ==>
             M f i u) /\
  create_halt_run M fn bb j tv (s with vs_gas_readings := s.vs_gas_readings ++ REPLICATE n 0w) ==>
  create_halt_run M fn bb j tv s``;

val texts =
  [("dft_create_halt_core", dft_create_halt_core_text),
   ("gas_pad_agree", gas_pad_agree_text),
   ("walk_reference_create_prefix", walk_reference_create_prefix_text),
   ("walk_reference_at_create", walk_reference_at_create_text),
   ("walk_reference_stop_cause", walk_reference_stop_cause_text),
   ("halted_positions", halted_positions_text),
   ("halted_stop_tie", halted_stop_tie_text),
   ("halted_request_bound", halted_request_bound_text),
   ("halted_real_walk", halted_real_walk_text),
   ("lowered_inv_under_requests (not among the six points)", lowered_inv_under_requests_text),
   ("gas_pad_zeros", gas_pad_zeros_text),
   ("create_halt_run_zero_unpad", create_halt_run_zero_unpad_text)];
val () = List.app (uncurry print_text) texts;
val () = List.app (fn (n, t) => if type_of t = bool andalso null (type_vars_in_term t) then ()
                                else raise Fail (n ^ ": not a closed-type boolean")) texts;
