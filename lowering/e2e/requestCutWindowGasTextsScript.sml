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
