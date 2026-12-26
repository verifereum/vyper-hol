(*
 * Scratch statements: one O2 call that is not static, from the running code
 * back to the source, as far as one list of kept readings for every filling.
 * STATED, NOT PROVED.
 *
 * Position 58 is DFT's input, the last stage with the events' order the
 * walk's stages keep.  The first text is the code's side: the call fixes one
 * event list there and one slot for each event.  The second is one bound on
 * the source's events for every run.  The third cites both, the producer
 * (o2GasProducerScratch) and the list-level text (o2GasMaskProjectionScratch).
 *)
Theory o2GasMaskLinkScratch
Ancestors
  o2GasProducerScratch[qualified,ignore_grammar]
  o2GasMaskProjectionScratch[qualified,ignore_grammar]
  o2StoppedSelectionScratch[qualified,ignore_grammar]
  gasReadingsMaskScratch
  o2IdleFwdDriver o2IdleFwdTexts o2CompileEntry e2eModsDefs e2eDefs e2eEntry
  compileUnit vyperCompiler vyperTypeContract sourceUnitExecutionMods
  gasSummary gasEvents callTrace frameOutcome vfmExecution asmOptimizer
  functionInlinerContract contextRawReachable lowerDloadDefs unitMemInv
  unitTransformDefs unitShapeDefs o2UnitShapeDefs fcgDefs irSupply
  o1PassContract o1SafeUpto o2PassContract o2FnRowCheck o2PolicySpec
  codegenSymO2Rel stackPlanGen venomPassSchedule venomPipelineRunner
  venomPolicyTypes venomExecSemantics venomInst venomState list rich_list
  sorting

val _ = Parse.hide "tops";

(* The static link's premises with txp.is_static negated. *)
val premises =
  let
    val static = ``txp.is_static``
    val hyps = strip_conj (fst (dest_imp (snd (strip_forall
                 (concl o2_static_call_gas_link_idle_fwd)))))
    val _ = List.exists (aconv static) hyps orelse
      raise Fail "txp.is_static not found"
  in list_mk_conj (map (fn h => if aconv h static then mk_neg h else h) hyps) end;

(* The walk's stages, as o2_walk_stages_idle_fwd gives them. *)
val stages = ``
  (?pre supply.
     run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
       (init_ir_supply unit) = SOME (pre,supply) /\
     stage 0 = (prune_unit_fcg_unreachable pre
                  (fcg_analyze pre.cu_context)).cu_context) /\
  stage 60 = out.po_unit.cu_context /\
  (!k. k < 60 ==>
     ctx_pass_stage rpolicy (EL k o2_fn_passes)
       (walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy (SUC k)
          (DROP (SUC k) o2_fn_passes)) (stage k) (stage (SUC k)))``;

fun events fuel ctx func s l = ``
  gas_events_blocks ^fuel ^ctx ^func
    (^s with <|vs_prev_bb := NONE; vs_current_bb := ^l; vs_inst_idx := 0|>)``;

val target = ``vs0 with vs_gas_readings := raw ++ tail``;
val target_run = events ``fuel:num`` ``(stage:num -> venom_context) 58``
  ``fn:ir_function`` target ``lbl:string``;

val fits = ``LIST_REL (\slot v. slot = NONE \/ slot = SOME v)
               (slots : bytes32 option list) raw``;

val one_list = ``
  LENGTH slots = LENGTH (tev : (string # num) list) /\
  PERM (MAP THE (FILTER IS_SOME slots) ++ unused) (gas_readings es)``;

(* focus_walk_stopped_selection_own_at at O2 and at a call: n is 58 and the
   label map is lo_reloc. *)
val (selection_hyps, selection_concl) =
  o2StoppedSelectionScratchTheory.focus_walk_stopped_selection_own_at
  |> INST_TYPE [``:'g`` |-> ``:bytes32 list # bytes32 list``]
  |> Q.INST [`n` |-> `58`, `shape` |-> `ShapeO2`, `lo` |-> `lo_reloc prog prog'`,
             `cpl` |-> `cplan`, `es0` |-> `es`]
  |> PURE_REWRITE_RULE [DECIDE ``58 + 1 = 59n``, DECIDE ``58 + 2 = 60n``]
  |> concl |> dest_imp;

(* What it concludes of the two joint traces: their start, their one stop, and
   ~in_revert_forward before the stop. *)
val before_stop =
  let
    val (vars, body) = strip_exists selection_concl
    val traces = ["root_entry","root_sf","root_tf","lbl7","N","q80","q90","evs8",
                  "qs8","evs9","qs9","j","p","d","raw_slots","sites"]
    val states = List.concat (map (fn i => map (fn x => x ^ i)
                   ["stk","PG","G","tn","fn","inst","s","oms","om","hs","hist"]) ["8","9"])
    val given = ["vs0","stage","nm","prog","prog'","cplan"]
    val known = traces @ states @ given
    fun kept c = List.all (fn v => mem (fst (dest_var v)) known) (free_vars c)
    val conjs = filter kept (strip_conj body)
    fun trace name = valOf (List.find (fn v => fst (dest_var v) = name) vars)
    val revert = ``!k. k < LENGTH ^(trace "evs9") ==>
      case EL k (^(trace "q90") :: ^(trace "qs9")) of
        JointConfig stk PG G tn fn inst s oms om hs h => ~in_revert_forward fn s``
    val all = list_mk_conj (conjs @ [revert])
    val bound = filter (fn v => not (mem (fst (dest_var v))
                  ["vs0","stage","prog","prog'","cplan"])) (free_vars all)
    val names = map (fst o dest_var) bound
    val _ = length (mk_set names) = length names orelse
      raise Fail "one name at two types"
  in list_mk_exists (bound, all) end;

(* The code's side.  The run of the code is one, so tev and slots are chosen
   before the readings; a slot is NONE where the code no longer reads the gas.
   tail is what the run at 58 would read after tev's events, and j <= LENGTH
   tev is concluded, not asked.  The two facts at 58 are asked before the j-th
   reading only, as the producer concludes them; the second only for the
   optimized program.  ~in_revert_forward is asked once, on the final unit's
   joint trace at the indices before its stop, as
   focus_walk_stopped_selection_own_at concludes it.  O1's focus_walk_stopped_selection_own fixes the same two lists
   over its nine stages. *)
Theorem o2_code_events_one_list:
  ^(gen_all ``
  ^premises /\ ^stages /\ ^before_stop ==>
  ?slots tev unused.
    ^one_list /\
    !raw tail j fuel name fn lbl.
      ^fits /\ j <= LENGTH (raw ++ tail) /\
      (stage 58).ctx_entry = SOME name /\
      lookup_function name (stage 58).ctx_functions = SOME fn /\
      fn_entry_label fn = SOME lbl /\
      j <= LENGTH ^target_run /\
      mem_inv (\ctx fn inst s.
        gas_cut j (^target) s ==>
        lowered_mem_fact cplan.cp_max_static_eom ctx fn inst s) (stage 58) (^target) /\
      (fin = asm_opt_finalizer ==>
         code_end_offset_ok_at ShapeO2
           (\ctx fn inst s. raw_reachable (^target) ctx fn inst s /\
                            gas_cut j (^target) s) (stage 58)) ==>
      TAKE j ^target_run <<= tev``)
Proof
  cheat
QED

(* The route that text asks, as the producer has it.  An index is a source list
   gs with a tail.  es gs are the walk's first events at gs, fill keeps their
   readings but the deleted events', then the tail, and marks names the source
   events of the kept ones. *)
val (producer_route, producer_origin) =
  let
    val body = o2GasProducerScratchTheory.o2_producer_cut_lowered_memory
      |> concl |> dest_imp |> snd |> strip_exists |> snd
      |> subst [``cpl:context_plan`` |-> ``cplan:context_plan``]
    val route = last (strip_conj body)
    val origin = route |> dest_forall |> snd |> strip_exists |> snd |> strip_conj
      |> filter (fn c => can (find_term (aconv ``origin:string # num -> string # num``)) c)
  in (route, hd origin) end;

val producer_cut = producer_origin |> rhs |> rator |> rand;

Theorem o2_producer_route_at:
  ^(gen_all ``
  ^producer_route /\
  (stage 58).ctx_entry = SOME name /\
  lookup_function name (stage 58).ctx_functions = SOME stagefn /\
  fn_entry_label stagefn = SOME lbl58 ==>
  ?es.
    (!gs. LENGTH (es gs) = ^producer_cut /\
          MAP (project o origin) (es gs) = TAKE ^producer_cut (markf gs)) /\
    ^(let
        val del = ``\e:string # num. ?p. MEM p [28; 33; 36; 45; 50; 55; 57] /\
          ~?fn i. lookup_function (FST e) (stage p).ctx_functions = SOME fn /\
                  MEM i (fn_insts fn) /\ i.inst_id = SND e``
        val marks = ``\(gs:bytes32 list,tail:bytes32 list).
          MAP ((project : string # num -> 'm) o (origin : string # num -> string # num))
            (FILTER (\e. ~^del e) (es gs))``
        val fill = ``\(gs:bytes32 list,tail:bytes32 list).
          MAP SND (FILTER (\(e,w). ~^del e)
                     (ZIP (es gs, TAKE (LENGTH (es gs)) gs))) ++ tail``
      in
        last (strip_conj selection_hyps)
        |> subst [``marks : bytes32 list # bytes32 list -> 'm list`` |-> marks,
                  ``fill : bytes32 list # bytes32 list -> bytes32 list`` |-> fill,
                  ``project : string # num -> 'm`` |->
                    ``(project : string # num -> 'm) o
                      (origin : string # num -> string # num)``,
                  ``lbl:string`` |-> ``lbl58:string``]
      end)``)
Proof
  cheat
QED

(* What that text asks of the start state at an O2 call, over the premises with
   no condition on a static entry. *)
val call_premises =
  strip_conj premises |> filter (not o aconv ``~txp.is_static``) |> list_mk_conj;

Theorem o2_call_start_state:
  ^(gen_all ``
  ^call_premises ==>
  unit_data_layout out.po_unit vs0 /\
  LENGTH (assemble prog') < 65536 /\
  code_layout_valid vs0 /\
  vs0.vs_code = assemble prog' ++ vs0.vs_data_section /\
  asm_frame_rel_tail [] prog' vs0.vs_data_section es (entry_asm_state vs0 es) es /\
  LENGTH vs0.vs_data_section < dimword (:256) DIV 2``)
Proof
  cheat
QED

val deleted = ``\e:string # num. ?p. MEM p [28; 33; 36; 45; 50; 55; 57] /\
  ~?fn i. lookup_function (FST e) (stage p).ctx_functions = SOME fn /\
          MEM i (fn_insts fn) /\ i.inst_id = SND e``;

val source_run = events ``fuel:num`` ``unit.cu_context`` ``entryfn:ir_function``
  ``vs:venom_state`` ``lbl:string``;

(* One bound on the source's events for every filling of one start state and
   every fuel: the premise of gas_mask_projection_prefix that asks one length
   for all fillings.  No termination is asked: two of the three arms of
   source_unit_execution_correct_with_mods give no result of the run.
   Runtime units only. *)
Theorem lower_vyper_runtime_unit_gas_events_bounded_mods:
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit /\
  unit.cu_context.ctx_entry = SOME name /\
  lookup_function name unit.cu_context.ctx_functions = SOME entryfn /\
  fn_entry_label entryfn = SOME lbl ==>
  ?n. !rs fuel.
    LENGTH (gas_events_blocks fuel unit.cu_context entryfn
      (vs0 with <|vs_gas_readings := rs; vs_prev_bb := NONE;
                  vs_current_bb := lbl; vs_inst_idx := 0|>)) <= n
Proof
  cheat
QED

(* The premises with the reserved end in the budget row, as the producer asks
   it.  Giver: o2_start_state_fmp (o2SeedRowsScratch), with the reserved end
   itself and vs.vs_alloca_next <= reserved. *)
val budget_row = ``
  !pre supply.
    run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,supply) /\
    ctx_has_dalloca pre.cu_context ==>
    unit_alloca_budget (reachable_ctx pre.cu_context) +
      32 * ctx_dload_count pre.cu_context <= w2n (fmp:bytes32)``;
val reserved_row = ``
  !pre supply reserved.
    run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,supply) /\
    global_reserved_end pre.cu_context.ctx_global_reserved 0 = SOME reserved /\
    ctx_has_dalloca pre.cu_context ==>
    reserved + unit_alloca_budget (reachable_ctx pre.cu_context) +
      32 * ctx_dload_count pre.cu_context <= w2n (fmp:bytes32)``;
val reserved_premises =
  let
    val hyps = strip_conj premises
    val _ = List.exists (aconv budget_row) hyps orelse
      raise Fail "the budget row was not found"
  in list_mk_conj
       (map (fn h => if aconv h budget_row then reserved_row else h) hyps) end;

(* gas_mask_projection_prefix at Step 2.  Its source is the walk, not the
   lowered unit: tev and deleted name events by the walk's ids, and one event
   of the unit can have several in the walk.
     C         stage 0, the walk's context
     fn, lbl   walkfn and walklbl, its entry function and that one's label
     vs        vs0 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>
     markf rs  the marks of source_unit_execution_correct_with_mods at vs with
               the readings rs, for the one shadow_ctx the premises give
     explicit  \e. origin e IN gas_explicit_sites unit.cu_context shadow_ctx
     del       deleted
     n         lower_vyper_runtime_unit_gas_events_bounded_mods' bound
   readings is gas_readings es; slots, tev and unused are the one list's, and
   Step 2's srcs are the walk's first LENGTH (markf rs) events. *)
val at_walk =
  subst [``C:venom_context`` |-> ``(stage:num -> venom_context) 0``,
         ``fn:ir_function`` |-> ``walkfn:ir_function``,
         ``lbl:string`` |-> ``walklbl:string``,
         ``vs:venom_state`` |->
           ``vs0 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>``,
         ``del:string # num -> bool`` |-> deleted];

(* The premise of gas_mask_projection_prefix on tev, word for word. *)
val kept_prefix =
  o2GasMaskProjectionScratchTheory.gas_mask_projection_prefix
  |> SPEC_ALL |> concl |> dest_imp |> fst |> strip_conj |> el 3 |> at_walk;

(* OWED, under the gas row: that premise at the walk.  The two nearest texts:
   o2_code_events_one_list, whose last clause has TAKE j of the run at 58 as a
   prefix of tev, and o2_producer_cut_lowered_memory, whose last conjunct has
   the walk's first events without the deleted ones begin the run at 58.  The
   route premise is that text's, for the stages at hand; like
   this one it speaks of the first MIN (LENGTH (markf gs)) (LENGTH gs) events. *)
Theorem o2_walk_kept_events_prefix:
  ^(gen_all ``
  ^reserved_premises /\ ^stages /\ ^before_stop /\
  ^(producer_route |> inst [``:'m`` |-> bool]
     |> subst [``walk:venom_context`` |-> ``(stage:num -> venom_context) 0``]) /\
  (stage 0).ctx_entry = SOME name /\
  lookup_function name (stage 0).ctx_functions = SOME walkfn /\
  fn_entry_label walkfn = SOME walklbl ==>
  ?slots tev unused.
    ^one_list /\
    ^kept_prefix``)
Proof
  cheat
QED

(* Step 2: the call's readings, as one kept list for every filling, are the
   source's msg.gas readings.  srcs are the walk's first events, one for each
   mark, and origin names each one's source event; those that no RemoveUnused
   deletes are tev's first, and their readings are raw's first. *)
Theorem o2_call_gas_mask_source:
  ^(gen_all ``
  ^reserved_premises ==>
  ?stage origin slots tev unused.
    ^stages /\ ^one_list /\
    gas_readings_mask_rel (gas_readings es)
      (\gs. ?vs marks tail raw srcs fuel name entryfn lbl.
         gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
         raw_variant fmp vs vs0 /\
         (?shadow_ctx. source_unit_execution_correct_with_mods shadow_ctx
            marks mods exps ret am txp unit vs) /\
         LENGTH marks <= LENGTH vs.vs_gas_readings /\
         unit.cu_context.ctx_entry = SOME name /\
         lookup_function name unit.cu_context.ctx_functions = SOME entryfn /\
         fn_entry_label entryfn = SOME lbl /\
         LENGTH srcs = LENGTH marks /\
         MAP origin srcs = TAKE (LENGTH marks) ^source_run /\
         FILTER (\e. ~(^deleted) e) srcs <<= tev /\
         ^fits /\
         MAP SND (FILTER (\(e,w). ~(^deleted) e)
                    (ZIP (srcs, TAKE (LENGTH srcs) vs.vs_gas_readings))) <<= raw)``)
Proof
  cheat
QED
