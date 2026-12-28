(*
 * Scratch statements: suppliers of hypotheses of o2_walk_tied_readings_sim
 * (o2GasMaskLinkScratch), each line cut from that text so its wording is N's.
 *)
Theory o2WalkPreWalkSupplierScratch
Ancestors
  o2GasMaskLinkScratch[qualified,ignore_grammar]
  o2CodeRowsScratch[qualified,ignore_grammar]
  o2WalkSrcInv[qualified,ignore_grammar]
  o2ScheduleSupplyScratch o1PassContract venomInst list

(* The hypotheses of o2_walk_tied_readings_sim, one conjunct each. *)
val asked = o2GasMaskLinkScratchTheory.o2_walk_tied_readings_sim
  |> concl |> strip_forall |> snd |> dest_imp |> fst |> strip_conj;

fun names_const names = can (find_term (fn t =>
  is_const t andalso Lib.mem (fst (dest_const t)) names));

(* The walk's stages: what stage 0 and stage 60 are, the rows and the steps.
   They are the lines on stage before dead_wf D. *)
val stages =
  let
    val rows = List.take (asked, index (names_const ["dead_wf"]) asked)
      |> filter (free_in ``stage:num -> venom_context``)
    val _ = length rows = 3 orelse raise Fail "three stage lines expected"
  in list_mk_conj rows end;

(* The chain's six lines on the steps and forms that the stages do not give. *)
val step_lines =
  let
    val rows = filter (names_const ["ir_supply_inst_ok", "MEMTOP",
      "fms_publishes", "recordtype.ir_function.seldef.fn_fmp_signature",
      "icf_multi_defined_vars"]) asked
    val _ = length rows = 6 orelse raise Fail "six step lines expected"
  in list_mk_conj rows end;

(* The schedule's own steps, in its callee-first order, give those lines. *)
Theorem o2_walk_tied_readings_steps:
  ^(gen_all ``
  ^stages /\ observed_steps rpolicy o2_fn_passes names stage /\
  ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names (stage 0))) /\
  callee_first names (stage 0).ctx_functions /\ fmp_free_ctx (stage 0) ==>
  ^step_lines``)
Proof
  cheat
QED

(* The hypotheses from the first through dead_wf D: the compile run, the stages,
   the entry that is not static, and D. *)
val run_lines =
  list_mk_conj (List.take (asked, index (names_const ["dead_wf"]) asked + 1));

val source_start = ``vs0 with <|vs_gas_readings := rs; vs_fmp := fmp;
                                vs_initial_fmp := fmp|>``;

(* The unit's simulation by stage 0 at the source start, and its revert bytes. *)
val pre_walk_lines =
  let
    val rows = filter (names_const ["ctx_sim", "Revert_abort"]) asked
    val _ = length rows = 2 orelse raise Fail "two pre-walk lines expected"
  in list_mk_conj rows end;

(* What o2_walk_invoke_param_arity asks of stage 0. *)
val arity_line =
  let
    val rows = o2CodeRowsScratchTheory.o2_walk_invoke_param_arity
      |> concl |> strip_forall |> snd |> dest_imp |> fst |> strip_conj
      |> filter (can (match_term ``ctx_invoke_param_arity_ok C``))
    val _ = length rows = 1 orelse raise Fail "one arity line expected"
  in
    hd rows
    |> subst [``C:venom_context`` |-> ``(stage:num -> venom_context) 0``,
              ``form:num -> string -> ir_function`` |->
                ``\p g. THE (lookup_function g
                        ((stage:num -> venom_context) p).ctx_functions)``]
  end;

(* The sixth run fact, lowered_in_section as lower_vyper_unit_run_facts_mods
   concludes it (o2WalkSrcInv), at the source start. *)
val in_section_line =
  let
    val rows = o2WalkSrcInvTheory.lower_vyper_unit_run_facts_mods
      |> concl |> strip_forall |> snd |> dest_imp |> snd |> strip_conj
      |> filter (names_const ["inst_dload_in_section"])
    val _ = length rows = 1 orelse raise Fail "one in-section line expected"
  in subst [``vs:venom_state`` |-> source_start] (hd rows) end;

(* The pre-walk's side: from the lowered unit to stage 0, at the source start. *)
Theorem o2_walk_tied_readings_pre_walk:
  ^(gen_all ``
  ^run_lines /\
  raw_unit_memory_ok unit.cu_context (^source_start) /\
  ptr_discipline F 0 unit.cu_context (^source_start) /\
  taint_within F D unit.cu_context (^source_start) /\
  mem_inv dload_offset_ok unit.cu_context (^source_start) /\
  mem_inv dload_headroom_ok unit.cu_context (^source_start) /\
  ^in_section_line ==>
  ^pre_walk_lines /\ ^arity_line``)
Proof
  cheat
QED
