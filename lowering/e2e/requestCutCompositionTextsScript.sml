Theory requestCutCompositionTexts
Ancestors
  e2eCorrectness frameOutcome

(* Draft statement text, the third hunk beside the call guard's two:
   call_at_horizon_static_abort_composition restated in place with its
   simulation hypothesis and its compiled-abort hypothesis replaced by the
   one frame fact.  Not a theorem: the text is derived from the present
   statement, checked, and printed beside it. *)

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");

val composition_old = concl call_at_horizon_static_abort_composition;
val (comp_hyps, comp_concl) = dest_imp composition_old;
val comp_hs = strip_conj comp_hyps;

fun named n =
  case List.find (fn v => fst (dest_var v) = n) (free_vars composition_old) of
      SOME v => v
    | NONE => raise Fail ("no variable " ^ n);

fun is_sim h = same_const ``ctx_sim`` (fst (strip_comb h));
fun is_abort_frame h =
  is_forall h andalso length (fst (strip_forall h)) = 3 andalso
  can (find_term (same_const ``frame_outcome``)) h;

val () = if length (filter is_sim comp_hs) = 1 andalso
            length (filter is_abort_frame comp_hs) = 1
         then () else raise Fail "the two hypotheses not as read";

val frame_fact =
  ``?exc out lgs. frame_outcome ^(named "es") ^(named "r") ^(named "es'") (SOME exc) out lgs``;

val composition_new = mk_imp (list_mk_conj (List.concat (map (fn h =>
  if is_sim h then [frame_fact] else if is_abort_frame h then [] else [h]) comp_hs)),
  comp_concl);

(* Exactly the two hypotheses changed: the rest kept in order. *)
val () =
  let val new_hs = strip_conj (fst (dest_imp composition_new))
      val kept = filter (fn h => not (is_sim h orelse is_abort_frame h)) comp_hs
  in if length new_hs = length comp_hs - 1 andalso
        ListPair.all (uncurry aconv) (kept, filter (not o aconv frame_fact) new_hs) andalso
        aconv (snd (dest_imp composition_new)) comp_concl
     then () else raise Fail "more than the two hypotheses changed"
  end;

val () = print_text "call_at_horizon_static_abort_composition, OLD"
  (list_mk_forall (free_vars composition_old, composition_old));
val () = print_text "call_at_horizon_static_abort_composition, NEW"
  (list_mk_forall (free_vars composition_new, composition_new));
