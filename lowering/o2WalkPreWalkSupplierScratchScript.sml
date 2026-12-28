(*
 * Scratch statements: suppliers of hypotheses of o2_walk_tied_readings_sim
 * (o2GasMaskLinkScratch), each line cut from that text so its wording is N's.
 *)
Theory o2WalkPreWalkSupplierScratch
Ancestors
  o2GasMaskLinkScratch[qualified,ignore_grammar]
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
