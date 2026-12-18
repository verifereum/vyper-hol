Theory createHaltReadStepTexts
Ancestors
  regularReadEmitSim contextCodegenRel codegenRel venomState venomInst list

(* Draft statement text for the read step at an uncovered read of the
   create-halt window: read_arranged_emit_sim without its read-range
   conjunct, concluding the relation at the state whose output holds the
   assembly's word. Nothing here is a theorem: the text is checked to be a
   proposition and printed. *)

fun print_text label t =
  (if type_of t = bool then () else raise Fail ("not a proposition: " ^ label);
   print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n"));

fun is_read_ranges t =
  is_comb t andalso
  can (find_term (fn x => is_const x andalso
                          fst (dest_const x) = "source_memory_read_ranges")) t andalso
  same_const (fst (strip_comb t)) ``EVERY``;

val landed = concl read_arranged_emit_sim;
val (vs_, body) = strip_forall landed;
val (hyp, landed_concl) = dest_imp body;
val hyps = strip_conj hyp;
val range = case List.filter is_read_ranges hyps of
                [r] => r
              | rs => raise Fail ("read-range conjuncts: " ^ Int.toString (length rs));
val general_hyps = List.filter (not o is_read_ranges) hyps;

val (ab, rel_body) = dest_exists landed_concl;
val rel = List.last (strip_conj rel_body);
val vs' = rand (rator rel);
val out = mk_var ("out", ``:string``);
val w = mk_var ("w", ``:bytes32``);
val rel_w = mk_comb (mk_comb (rator (rator rel), ``update_var ^out ^w ^vs'``), rand rel);
val stack_top = ``^ab.as_stack <> [] /\ HD ^ab.as_stack = ^w``;
val other = butlast (strip_conj rel_body);

val read_step_text =
  list_mk_forall (vs_,
    mk_imp (list_mk_conj general_hyps,
      list_mk_exists ([ab, out, w], list_mk_conj (
        [``inst.inst_outputs = [^out]``] @ other @
        [stack_top, rel_w, ``^range ==> update_var ^out ^w ^vs' = ^vs'``]))));

val () = if List.exists (aconv range) (strip_conj (fst (dest_imp (snd (strip_forall read_step_text)))))
         then raise Fail "range conjunct still a hypothesis" else ();
val () = print_text "R29 general read emission step (MLOAD, ILOAD, SHA3 and the landed class)" read_step_text;
