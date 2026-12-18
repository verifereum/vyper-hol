(* Scratch texts, no theorems: restated statements for the two admitted
   observation lemmas of the request cut, and for the native lift that uses
   one of them. Each text is the landed statement with named subterms
   replaced; everything else is verbatim by construction. *)
Theory requestCutObservationTexts
Ancestors
  requestCutObservationLift requestCutStaticObservation requestCutAbortObservation
  dftGasOracleInv venomEffects venomInst venomState list

fun var_named t n =
  case List.find (fn v => fst (dest_var v) = n) (free_vars t) of
      SOME v => v
    | NONE => raise Fail ("no free variable " ^ n);

fun subst_sub old new t =
  if aconv t old then new
  else if is_comb t then mk_comb (subst_sub old new (rator t), subst_sub old new (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, subst_sub old new b) end
  else t;

fun changed old new = if aconv old new then raise Fail "text unchanged" else new;

(* The source visit u and the scheduled visit t differ by the creates the
   read crossed, either way. *)
val extra = ``extra:call_request list``;
fun moves u t = ``
  (^u.vs_requests = ^t.vs_requests ++ ^extra /\
   ^u.vs_outcomes = DROP (LENGTH ^extra) ^t.vs_outcomes) \/
  (^t.vs_requests = ^u.vs_requests ++ ^extra /\
   ^t.vs_outcomes = DROP (LENGTH ^extra) ^u.vs_outcomes)``;

(* The input run halts at an earlier create of the read's block. *)
fun halted base t =
  let
    val (initial, fn8, inst, orc, C7, p, d) =
      (var_named base "initial", var_named base "fn8", var_named base "inst",
       var_named base "orc", var_named base "C7", var_named base "p", var_named base "d")
  in ``
    ~^initial.vs_call_ctx.cc_static /\
    ?fn7 bb create s n.
      ^fn8 = dft_fn fn7 /\ s.vs_current_bb = ^t.vs_current_bb /\
      lookup_block s.vs_current_bb fn7.fn_blocks = SOME bb /\
      get_instruction bb (SUC s.vs_inst_idx + n) = SOME ^inst /\
      ev_reachable ^orc ^initial ^C7 ^p ^d fn7 create s /\
      MEM create.inst_opcode [CREATE; CREATE2] /\
      ev_step ^orc ^p ^d 0 ^C7 create s =
        Abort ExHalt_abort (halt_state (set_returndata [] s))``
  end;

val observation_or_static_write_text =
  let
    val base = concl request_cut_observation_or_static_write
    val (hyps, c) = dest_imp base
    val (arm1, arm2) = dest_disj c
    val t = var_named base "t"
    val u = mk_var ("u", type_of t)
    val arm1' = subst_sub ``^u.vs_requests = ^t.vs_requests``
                  (mk_exists (extra, moves u t)) arm1
  in
    mk_imp (hyps, list_mk_disj [changed arm1 arm1', arm2, halted base t])
  end;

val native_observation_or_static_write_text =
  let
    val base = concl request_cut_native_observation_or_static_write
    val (hyps, c) = dest_imp base
  in
    mk_imp (hyps, mk_disj (c, halted base (var_named base "t")))
  end;

fun retained_text th =
  let
    val base = concl th
    val (u, t, inst) = (var_named base "u", var_named base "t", var_named base "inst")
    (* A memory writer crosses no create. *)
    val writer = ``Eff_MEMORY IN write_effects ^inst.inst_opcode ==> ^extra = []``
  in
    changed base (subst_sub ``^u.vs_requests = ^t.vs_requests``
                    (mk_exists (extra, mk_conj (writer, moves u t))) base)
  end;

val retained_observation_decode_text =
  retained_text request_cut_retained_observation_decode;
val retained_abort_observation_text =
  retained_text request_cut_retained_abort_observation;

val () = List.app (fn (name, t) =>
  if type_of t <> bool then raise Fail (name ^ ": not a proposition")
  else (print ("\n===== " ^ name ^ " =====\n"); print (term_to_string t); print "\n"))
  [("request_cut_observation_or_static_write", observation_or_static_write_text),
   ("request_cut_native_observation_or_static_write", native_observation_or_static_write_text),
   ("request_cut_retained_observation_decode", retained_observation_decode_text),
   ("request_cut_retained_abort_observation", retained_abort_observation_text)];
