(*
 * Scratch statements: one O2 call that is not static, from the running code
 * back to the source, as far as one list of kept readings for every filling.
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
  gasFocusWalkInventoryReplay[qualified,ignore_grammar]
  createExcuseOutcome[qualified,ignore_grammar]
  o2SourceCutClausesScratch[qualified,ignore_grammar]
  gasReadingsMaskScratch
  o2IdleFwdDriver o2IdleFwdTexts o2CompileEntry e2eModsDefs e2eDefs e2eEntry
  compileUnit vyperCompiler vyperTypeContract sourceUnitExecutionMods
  gasSummary gasEvents callTrace frameOutcome vfmExecution asmOptimizer
  functionInlinerContract contextRawReachable lowerDloadDefs unitMemInv
  unitTransformDefs unitShapeDefs o2UnitShapeDefs fcgDefs irSupply
  o1PassContract o1SafeUpto o2PassContract o2FnRowCheck o2PolicySpec
  codegenSymO2Rel stackPlanGen venomPassSchedule venomPipelineRunner
  venomPolicyTypes venomExecSemantics venomInst venomState list rich_list
  sorting linkedRawUnitShape ctorDeployShape staticLayoutDefs
  o2CutFilterScratch[qualified,ignore_grammar]
  o2LoweredRowScratch[qualified,ignore_grammar]
  dftContractGas[qualified,ignore_grammar] gasOracleReplay[qualified]
  o2GasCutRowsScratch[qualified,ignore_grammar] midRu45Padding[qualified]
  removeUnusedGasProofs[qualified] o2GasEventsCausal[qualified] gasEventsFuel[qualified]
  o2GasTopLinkScratch[qualified,ignore_grammar] gasEventsBoundScratch o2ExitMarksBoundScratch
  o2GasChain[qualified,ignore_grammar]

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

(* The rows of the producer's stages, word for word. *)
val stage_rows =
  let
    val rows = o2GasProducerScratchTheory.o2_producer_cut_lowered_memory
      |> concl |> dest_imp |> snd |> strip_exists |> snd |> strip_conj
      |> filter is_exists
    val _ = length rows = 1 orelse raise Fail "one row clause expected"
  in hd rows end;

(* The walk's stages with their steps and rows: the one family every text here
   speaks of, as o2_producer_cut_lowered_memory concludes it. *)
val stages = ``
  (?pre supply.
     run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
       (init_ir_supply unit) = SOME (pre,supply) /\
     stage 0 = (prune_unit_fcg_unreachable pre
                  (fcg_analyze pre.cu_context)).cu_context /\
     ^stage_rows) /\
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

(* That text's inventory, and for a raw that fits its slots the two clauses it
   concludes: raw fits raw_slots, and the oracle agrees at the stop. *)
val (inventory, raw_fits, raw_ahead) =
  let
    val (inventory, rest) = dest_conj (snd (strip_exists selection_concl))
    val (raw_fits, raw_ahead) = last (strip_conj rest)
      |> dest_forall |> snd |> dest_imp |> snd |> dest_conj
  in (inventory, raw_fits, raw_ahead) end;

(* O1's code-end fact and O2's, both at venom_context. *)
val code_end_shape =
  let val at_ctx = inst [alpha |-> ``:venom_context``]
  in at_ctx ``code_end_offset_ok`` |-> at_ctx ``code_end_offset_ok_at ShapeO2``
  end;

(* What O1's focus_stopped_filling_replay_for concludes, at the O2 walk: DFT's
   input is 58.  replay_filled has an oracle for the runs at 58 and 59 and the
   lowered fact at 60, without O1's two clauses on visited states.
   replay_trace is the joint trace of the run that is not static. *)
val (replay_filled, replay_trace) =
  let
    val (filled, stopped) =
      case gasFocusWalkInventoryReplayTheory.focus_stopped_filling_replay_for
           |> concl |> dest_imp |> snd |> strip_disj of
        [filled, _, stopped] => (filled, stopped)
      | _ => raise Fail "three arms expected"
    val (orc, clauses) = dest_exists filled
    val kept = case strip_conj clauses of
        [at_dft, at_cfg, _, _, lowered] => list_mk_conj [at_dft, at_cfg, lowered]
      | _ => raise Fail "five clauses expected"
    val trace = case strip_conj stopped of
        [_, trace, _] => trace
      | _ => raise Fail "three clauses expected"
    val walk = [``7n`` |-> ``58n``, ``8n`` |-> ``59n``, ``9n`` |-> ``60n``]
    val shape = [
      ``o1_pipeline_spec`` |-> ``o2_pipeline_spec``,
      ``o1_fn_passes`` |-> ``o2_fn_passes``,
      ``o1_walk_view rpolicy`` |->
        ``\k. walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy (SUC k)
                (DROP (SUC k) o2_fn_passes)``,
      ``o1_ctx_shape`` |-> ``o1_ctx_shape_at ShapeO2``,
      ``o1_fn_row`` |-> ``o2_fn_row_djmp_inv``,
      code_end_shape]
    val _ = List.all (fn {redex,...} => can (find_term (aconv redex)) trace) shape
      orelse raise Fail "an O1 constant was not found"
  in
    (mk_exists (orc, subst walk kept),
     trace |> subst (walk @ shape) |> QCONV (DEPTH_CONV BETA_CONV) |> concl |> rhs)
  end;

val replay_start = ``vs0 with vs_gas_readings := raw ++ [0w]``;

(* The replay of one filling raw ++ [0w] at a call that is not static, from the
   selection's inventory.  The walk's stages are asked because replay_trace
   speaks of the unit's walk. *)
Theorem gas_stopped_replay_own_at:
  ^(gen_all ``
  ^stages /\ ^selection_hyps /\ ~vs0.vs_call_ctx.cc_static /\
  ^inventory /\ ^raw_fits /\ ^raw_ahead /\ fill g = raw ++ [0w] /\
  (?fr. terminates (run_context fr (stage 58) (^replay_start))) ==>
  ^replay_filled \/
  (^replay_trace /\
   !fuel. terminates (run_context fuel (stage 58) (^replay_start)) ==>
          ?u. run_context fuel (stage 58) (^replay_start) = Abort ExHalt_abort u)``)
Proof
  cheat
QED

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
      TAKE j ^target_run <<= tev /\
      (~vs0.vs_call_ctx.cc_static /\ tail = [0w] /\
       (?fr. terminates (run_context fr (stage 58) (^target))) ==>
       ^(gas_stopped_replay_own_at
         |> concl |> strip_forall |> snd |> dest_imp |> snd))``)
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

(* The producer's budget row includes the reserved end.  The lowered runtime
   unit and its pre-walk stages have an empty global reserved map. *)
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

Triviality reserved_row_budget:
  ^(gen_all ``
    lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit /\
    ^reserved_row ==> ^budget_row``)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule lower_vyper_runtime_unit_global_reserved_mods >> strip_tac >>
  drule run_pipeline_stages_global_reserved >> strip_tac >>
  first_x_assum drule >> simp[global_reserved_end_def]
QED

(* The converse, for o2_call_gas_link_idle_fwd (o2CallSimLinkScratch), whose
   premises have the plain row.  The unit's global reserved map is empty
   (lower_vyper_runtime_unit_global_reserved_mods) and the stages before the
   walk keep it (run_pipeline_stages_global_reserved), so the reserved end
   is 0. *)
Theorem budget_row_reserved:
  ^(gen_all ``
    lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit /\
    ^budget_row ==> ^reserved_row``)
Proof
  cheat
QED

Triviality kept_cut_replay:
  n <= LENGTH rs /\ gas_prefix n rs = gas_prefix n v.vs_gas_readings /\
  raw_reachable (v with vs_gas_readings := rs) C fn inst s /\
  gas_cut n (v with vs_gas_readings := rs) s ==>
  ?rest. raw_reachable v C fn inst (s with vs_gas_readings := rest) /\
         gas_cut n v (s with vs_gas_readings := rest)
Proof
  strip_tac >>
  drule o2CutFilterScratchTheory.raw_reachable_gas_replay >> simp[] >>
  strip_tac >> rename1 `s.vs_gas_readings = DROP m rs` >>
  mp_tac (Q.INST [`vs` |-> `v`] o2CutFilterScratchTheory.cut_gas_replay_index) >>
  simp[] >> strip_tac >>
  qexists_tac `DROP m v.vs_gas_readings` >> simp[] >>
  first_x_assum (qspec_then `v.vs_gas_readings` mp_tac) >>
  simp[venom_state_component_equality]
QED

Triviality kept_readings_at_cut:
  n <= m /\ n <= LENGTH rs /\ gas_prefix n rs = gas_prefix n v.vs_gas_readings /\
  mem_inv (\C fn i s. gas_cut m v s ==> lowered_mem_fact lim C fn i s) C v /\
  (optimized ==> code_end_offset_ok_at ShapeO2
    (\C fn i s. raw_reachable v C fn i s /\ gas_cut m v s) C) ==>
  mem_inv (\C fn i s. gas_cut n (v with vs_gas_readings := rs) s ==>
    lowered_mem_fact lim C fn i s) C (v with vs_gas_readings := rs) /\
  (optimized ==> code_end_offset_ok_at ShapeO2
    (\C fn i s. raw_reachable (v with vs_gas_readings := rs) C fn i s /\
                 gas_cut n (v with vs_gas_readings := rs) s) C)
Proof
  simp[mem_inv_raw_reachable, code_end_offset_ok_at_def] >> strip_tac >>
  `!s. gas_cut n v s ==> gas_cut m v s` by metis_tac[gas_cut_mono] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      rename1 `raw_reachable (v with vs_gas_readings := rs) C at_fn i s` >>
      drule_all kept_cut_replay >> strip_tac >>
      qpat_x_assum `!fn i s. _ ==> gas_cut m v s ==> lowered_mem_fact _ _ _ _ _`
        (qspecl_then [`at_fn`, `i`, `s with vs_gas_readings := rest`] mp_tac) >>
      simp[dftContractGasTheory.lowered_mem_fact_gas_readings]) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `raw_reachable (v with vs_gas_readings := rs) C at_fn i s` >>
  rename1 `FLOOKUP s.vs_labels l = SOME loc` >>
  drule_all kept_cut_replay >> strip_tac >>
  qpat_x_assum `optimized ==> !fn i u dst x sz w base l z. _` mp_tac >>
  simp[] >>
  disch_then (qspecl_then [`at_fn`, `i`, `s with vs_gas_readings := rest`,
    `dst`, `x`, `sz`, `w`, `loc`, `l`, `z`] mp_tac) >>
  simp[gasOracleReplayTheory.gas_eval_operand]
QED

Triviality kept_pad_prefix_agrees:
  short <<= full /\ LENGTH full <= LENGTH rs /\ gas_event_pad del short rs tgt /\
  fill = MAP SND (FILTER (\(e,w). ~del e) (ZIP (full, TAKE (LENGTH full) rs))) ==>
  gas_prefix (LENGTH (FILTER (\e. ~del e) short)) tgt =
  gas_prefix (LENGTH (FILTER (\e. ~del e) short)) fill
Proof
  strip_tac >>
  `gas_event_pad del full rs fill` by
    (mp_tac (Q.SPECL [`del`, `full`, `rs`, `[]`]
      o2GasCutRowsScratchTheory.gas_event_pad_of_source) >> simp[]) >>
  `gas_event_pad del short rs fill` by metis_tac[midRu45PaddingTheory.gas_event_pad_prefix] >>
  metis_tac[o2LoweredRowScratchTheory.ru_pad_prefix_unique]
QED

Triviality kept_prefix_zero_suffix:
  gas_prefix n (rs ++ REPLICATE n 0w) = gas_prefix n rs
Proof
  simp[removeUnusedGasProofsTheory.remove_unused_gas_prefix_eq, EL_APPEND_EQN] >>
  rpt strip_tac >> Cases_on `i < LENGTH rs` >> simp[EL_REPLICATE]
QED

Triviality kept_events_common_take:
  k <= LENGTH (gas_events_blocks f C fn s) /\
  k <= LENGTH (gas_events_blocks g C fn s) ==>
  TAKE k (gas_events_blocks f C fn s) = TAKE k (gas_events_blocks g C fn s)
Proof
  strip_tac >>
  `!fuel. fuel <= MAX f g /\ k <= LENGTH (gas_events_blocks fuel C fn s) ==>
      TAKE k (gas_events_blocks (MAX f g) C fn s) =
      TAKE k (gas_events_blocks fuel C fn s)`
    suffices_by
      (disch_then (fn th => mp_tac (Q.SPEC `f` th) >> mp_tac (Q.SPEC `g` th)) >>
       simp[]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`fuel`, `C`, `fn`, `s`, `MAX f g`]
    (cj 3 gasEventsFuelTheory.gas_events_fuel_extension)) >>
  simp[] >> strip_tac >> simp[TAKE_APPEND1]
QED

Triviality kept_filter_prefix:
  xs <<= ys ==> FILTER p xs <<= FILTER p ys
Proof
  simp[rich_listTheory.IS_PREFIX_APPEND, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `ys = xs ++ rest` >>
  qexists_tac `FILTER p rest` >> simp[FILTER_APPEND_DISTRIB]
QED

Triviality kept_events_readings_take:
  gas_prefix k rs = gas_prefix k v.vs_gas_readings ==>
  TAKE k (gas_events_blocks fuel C fn (v with vs_gas_readings := rs)) =
  TAKE k (gas_events_blocks fuel C fn v)
Proof
  strip_tac >> drule (cj 3 o2GasEventsCausalTheory.gas_events_prefix_causal) >>
  disch_then (qspecl_then [`fuel`, `C`, `fn`]
    (mp_tac o AP_TERM ``TAKE k : (string # num) list -> (string # num) list``)) >>
  simp[rich_listTheory.TAKE_TAKE_T]
QED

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
     n         o2_call_walk_events_bounded's bound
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

(* The premise at the walk follows from two statements:
   o2_code_events_one_list, whose prefix conjunct gives TAKE j of the run at 58
   as a prefix of tev, and o2_producer_cut_lowered_memory, whose last conjunct has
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
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `^budget_row` by (mp_tac (SPEC_ALL reserved_row_budget) >> asm_rewrite_tac[]) >>
  mp_tac (SPEC_ALL o2_code_events_one_list) >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  qpat_x_assum `^before_stop` (K ALL_TAC) >>
  qexistsl_tac [`slots`, `tev`, `unused`] >>
  conj_tac >- asm_rewrite_tac[] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!gs. ?f extra es wf wfn wlbl. _`
    (qspec_then `rs` strip_assume_tac) >>
  rename1 `walk_events = TAKE _ (gas_events_blocks walkfuel (stage 0) _ _)` >>
  `walkfn' = walkfn` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >>
  `walklbl' = walklbl` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >>
  qmatch_asmsub_abbrev_tac
    `walk_events = TAKE (MIN (LENGTH (markf rs)) (LENGTH rs))
      (gas_events_blocks walkfuel (stage 0) walkfn v_walk)` >>
  `v_walk = vs0 with <|vs_gas_readings := rs; vs_prev_bb := NONE;
        vs_current_bb := walklbl; vs_inst_idx := 0; vs_fmp := fmp;
        vs_initial_fmp := fmp|>` by simp[Abbr `v_walk`, venom_state_fupdcanon] >>
  pop_assum (SUBST_ALL_TAC o SYM) >>
  qabbrev_tac `short = TAKE k (gas_events_blocks fuel (stage 0) walkfn v_walk)` >>
  `k <= MIN (LENGTH (markf rs)) (LENGTH rs)` by simp[] >>
  `k <= LENGTH (gas_events_blocks walkfuel (stage 0) walkfn v_walk)` by decide_tac >>
  `short = TAKE k walk_events` by
    (mp_tac (Q.INST [`f` |-> `fuel`, `g` |-> `walkfuel`,
       `C` |-> `stage 0`, `fn` |-> `walkfn`, `s` |-> `v_walk`]
       kept_events_common_take) >>
     qpat_assum `walk_events = TAKE _ _` SUBST1_TAC >>
     simp[Abbr `short`, rich_listTheory.TAKE_TAKE_T] >>
     asm_rewrite_tac[]) >>
  `short <<= walk_events /\ LENGTH walk_events <= LENGTH rs` by
    (rpt conj_tac
     >- (simp[rich_listTheory.IS_PREFIX_EQ_TAKE'] >> qexists_tac `k` >>
         asm_rewrite_tac[]) >>
     qpat_assum `walk_events = TAKE _ _` SUBST1_TAC >>
     simp[LENGTH_TAKE] >> decide_tac) >>
  qabbrev_tac `kept = FILTER (\e. ~^deleted e) short` >>
  qabbrev_tac `all_kept = FILTER (\e. ~^deleted e) walk_events` >>
  `kept <<= all_kept` by
    (simp_tac bool_ss [Abbr `kept`, Abbr `all_kept`] >>
     irule kept_filter_prefix >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `kc = LENGTH kept` >>
  `kc <= LENGTH all_kept /\ kept = TAKE kc all_kept` by
    (qpat_assum `kept <<= all_kept` mp_tac >>
     simp[Abbr `kc`] >>
     metis_tac[rich_listTheory.IS_PREFIX_LENGTH, rich_listTheory.IS_PREFIX_IMP_TAKE]) >>
  qpat_x_assum `!tail. mem_inv _ _ _ /\ _`
    (qspec_then `[] : bytes32 list` mp_tac) >>
  simp_tac bool_ss [APPEND_NIL] >>
  disch_then strip_assume_tac >>
  rename1 `fn_entry_label targetfn = SOME targetlbl` >>
  rename1 `gas_events_blocks targetfuel (stage 58) targetfn _ = all_kept ++ rest` >>
  qabbrev_tac `fill = MAP SND (FILTER (\(e,w). ~^deleted e)
    (ZIP (walk_events, TAKE (LENGTH walk_events) rs)))` >>
  (* The code premise needs a tape long enough for kc, with raw still tied to slots. *)
  qabbrev_tac `pad_tail = tail ++ REPLICATE kc 0w` >>
  `kc <= LENGTH (raw ++ pad_tail)` by simp[Abbr `pad_tail`] >>
  `gas_prefix kc (raw ++ pad_tail) = gas_prefix kc fill` by
    (`gas_prefix kc (raw ++ tail) = gas_prefix kc fill` by
       (mp_tac (Q.INST [`short` |-> `short`, `full` |-> `walk_events`,
          `rs` |-> `rs`, `del` |-> `^deleted`, `tgt` |-> `raw ++ tail`,
          `fill` |-> `fill`]
          (INST_TYPE [``:'a`` |-> ``:string # num``] kept_pad_prefix_agrees)) >>
        impl_tac >-
          (simp_tac bool_ss [Abbr `fill`] >>
           rpt conj_tac
           >- first_assum ACCEPT_TAC
           >- first_assum ACCEPT_TAC
           >> qpat_assum `gas_event_pad _ short rs _` (ACCEPT_TAC o SIMP_RULE bool_ss [])) >>
        simp_tac bool_ss [Abbr `kc`, Abbr `kept`]) >>
     qpat_assum `gas_prefix kc (raw ++ tail) = _` (fn th =>
       simp_tac bool_ss [Abbr `pad_tail`, APPEND_ASSOC, kept_prefix_zero_suffix, th])) >>
  qpat_assum `Abbrev (fill = _)` (fn th =>
    let val fold_fill = SYM (SIMP_RULE bool_ss [markerTheory.Abbrev_def] th)
        val fold = assume_tac o REWRITE_RULE [fold_fill]
    in
      qpat_x_assum `mem_inv _ _ _` fold >>
      qpat_x_assum `code_end_offset_ok_at ShapeO2 _ _` fold >>
      qpat_x_assum `gas_events_blocks targetfuel _ _ _ = _` fold
    end) >>
  qabbrev_tac `v = vs0 with vs_gas_readings := fill` >>
  `mem_inv (\C fn i s. gas_cut kc (vs0 with vs_gas_readings := raw ++ pad_tail) s ==>
                        lowered_mem_fact cplan.cp_max_static_eom C fn i s)
      (stage 58) (vs0 with vs_gas_readings := raw ++ pad_tail) /\
    (fin = asm_opt_finalizer ==> code_end_offset_ok_at ShapeO2
      (\C fn i s. raw_reachable (vs0 with vs_gas_readings := raw ++ pad_tail) C fn i s /\
                 gas_cut kc (vs0 with vs_gas_readings := raw ++ pad_tail) s) (stage 58))` by
    (mp_tac (Q.INST [`n` |-> `kc`, `m` |-> `LENGTH (all_kept : (string # num) list)`, `v` |-> `v`,
      `lim` |-> `cplan.cp_max_static_eom`, `optimized` |-> `fin = asm_opt_finalizer`,
      `rs` |-> `raw ++ pad_tail`, `C` |-> `stage 58`] kept_readings_at_cut) >>
     impl_tac >-
       (rpt conj_tac
        >- first_assum ACCEPT_TAC
        >- first_assum ACCEPT_TAC
        >- (simp[Abbr `v`] >> first_assum ACCEPT_TAC)
        >- first_assum ACCEPT_TAC
        >> strip_tac >> first_assum ACCEPT_TAC) >>
     simp_tac (srw_ss()) [Abbr `v`, venom_state_fupdcanon]) >>
  qabbrev_tac `target_start = v with <|vs_prev_bb := NONE; vs_current_bb := targetlbl;
                                        vs_inst_idx := 0|>` >>
  qabbrev_tac `rerun = gas_events_blocks targetfuel (stage 58) targetfn
    (target_start with vs_gas_readings := raw ++ pad_tail)` >>
  `TAKE kc rerun = kept` by
    (mp_tac (Q.INST [`k` |-> `kc`, `rs` |-> `raw ++ pad_tail`,
       `v` |-> `target_start`, `fuel` |-> `targetfuel`, `C` |-> `stage 58`,
       `fn` |-> `targetfn`] kept_events_readings_take) >>
     qpat_assum `Abbrev (rerun = _)`
       (fn th => simp_tac bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     simp[Abbr `target_start`, Abbr `v`, venom_state_accfupds, venom_state_fupdcanon] >>
     simp[TAKE_APPEND1]) >>
  `kc <= LENGTH rerun` by
    (pop_assum (mp_tac o AP_TERM ``LENGTH : (string # num) list -> num``) >>
     simp[LENGTH_TAKE_EQ, Abbr `kc`] >> decide_tac) >>
  `rerun = ^(events ``targetfuel:num`` ``(stage:num -> venom_context) 58``
     ``targetfn:ir_function`` ``vs0 with vs_gas_readings := raw ++ pad_tail``
     ``targetlbl:string``)` by
    simp[Abbr `rerun`, Abbr `target_start`, Abbr `v`, venom_state_fupdcanon] >>
  qpat_x_assum `!raw tail j fuel name fn lbl. _ ==> TAKE j _ <<= tev /\ _`
    (qspecl_then [`raw`, `pad_tail`, `kc`, `targetfuel`, `name`,
                  `targetfn`, `targetlbl`] (fn th =>
      mp_tac (DISCH (fst (dest_imp (concl th))) (CONJUNCT1 (UNDISCH th))))) >>
  qpat_assum `rerun = _` (fn th => simp_tac bool_ss [GSYM th]) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `TAKE kc rerun = kept` (fn take_eq =>
    qpat_assum `Abbrev (kept = _)` (fn kept_eq =>
      simp_tac bool_ss [take_eq, GSYM (SIMP_RULE bool_ss [markerTheory.Abbrev_def] kept_eq)]))
QED

(* reserved_premises with the callee's starting taint at T in the certificate:
   lowered_inliner_ptr_state_upto_F and lowered_inliner_access_upto
   (o2SourceCutClausesScratch) ask it there, for the marks at hand.  The
   certificate at F, which every other reader here takes, follows by
   source_unit_execution_correct_retaint_T_F.  Giver at the call:
   linked_runtime_certificate_at_T, whose dispatch premise is the case of
   calldata_result_rel_mods_o2_untied that the call is in. *)
val retaint_premises =
  let
    val old = ``source_unit_execution_correct_with_mods``
    val new = ``o2SourceCutClausesScratch$source_unit_execution_correct_retaint T``
    val hyps = strip_conj reserved_premises
    val _ = length (filter (free_in old) hyps) = 1 orelse
      raise Fail "one certificate expected"
  in list_mk_conj (map (Term.subst [old |-> new]) hyps) end;

(* gas_mask_projection_prefix's one length for all fillings at the walk, word
   for word, over Step 2's own premises: at a filling whose first k events fit
   the call's slots, k within the marks and the readings has one bound.  The
   storage fact leaves every filling the certificate's exit arm
   (o2_call_certificate_exits), whose marks have one bound; the last hypothesis
   says that markf gives them. *)
val one_bound = ``?n:num. ^(
  o2GasMaskProjectionScratchTheory.gas_mask_projection_prefix
  |> SPEC_ALL |> concl |> dest_imp |> fst |> strip_conj |> el 5 |> at_walk)``;

Theorem o2_call_walk_events_bounded:
  ^(gen_all ``
  ^retaint_premises /\
  (!gobs. call_storage_ok am txp (MAP SND (call_trace es)) gobs) /\
  (!gs. source_unit_execution_correct_with_mods shadow_ctx (markf gs)
     mods exps ret am txp unit
     (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
  ^one_bound``)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL reserved_row_budget) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  rename1 `!state. raw_variant fmp state vs0 ==> ?marks.
    o2SourceCutClausesScratch$source_unit_execution_correct_retaint T premise_shadow marks
      mods exps ret am txp unit state` >>
  mp_tac (SPEC_ALL o2GasTopLinkScratchTheory.o2_call_certificate_exits) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qexists_tac `premise_shadow` >> first_assum ACCEPT_TAC) >> strip_tac >>
  `!rs. ?entryfn result.
     lookup_function "__entry" unit.cu_context.ctx_functions = SOME entryfn /\
     exit_result result /\ unit.cu_context.ctx_entry = SOME "__entry" /\
     fn_entry_label entryfn = SOME "__entry" /\
     gas_origin_path T (gas_explicit_sites unit.cu_context shadow_ctx)
       unit.cu_context entryfn
       (vs0 with <|vs_gas_readings := rs; vs_fmp := fmp; vs_initial_fmp := fmp;
                   vs_prev_bb := NONE; vs_current_bb := "__entry"; vs_inst_idx := 0|>)
       (markf rs) result` by
    (gen_tac >>
     qabbrev_tac `start = vs0 with <|vs_gas_readings := rs; vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
     qpat_assum `!sh marks state. raw_variant fmp state vs0 /\
         source_unit_execution_correct_with_mods sh marks mods exps ret am txp unit state ==> _`
       (qspecl_then [`shadow_ctx`,`markf rs`,`start`] mp_tac) >>
     impl_tac >- (conj_tac
       >- simp[Abbr `start`, raw_variant_def, gas_variant_def, venom_state_component_equality] >>
       qpat_assum `!gs. source_unit_execution_correct_with_mods _ _ _ _ _ _ _ _ _`
         (qspec_then `rs` mp_tac) >> simp_tac (srw_ss()) [Abbr `start`]) >>
     strip_tac >> rename1 `exit_result result` >> qexistsl [`func`,`result`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qpat_assum `gas_origin_path T _ _ _ _ _ result` mp_tac >>
     simp_tac (srw_ss()) [Abbr `start`, venom_state_fupdcanon]) >>
  qpat_assum `!rs:bytes32 list. ?entryfn result. _ /\ exit_result result /\ _`
    (qspec_then `[]` (qx_choose_then `root_fn` (qx_choose_then `initial_result` strip_assume_tac))) >>
  qpat_assum `lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit`
    (qx_choose_then `bound_fuel` assume_tac o
     MATCH_MP lower_vyper_runtime_unit_exit_marks_bounded_mods) >>
  qspecl_then [`bound_fuel`,`unit.cu_context`,`root_fn`]
    (qx_choose_then `bound` assume_tac) gas_events_blocks_bounded >>
  qexists_tac `bound` >> rpt gen_tac >> strip_tac >>
  rename1 `k <= LENGTH (markf rs)` >>
  qpat_assum `!reads:bytes32 list. ?entryfn result. _ /\ exit_result result /\ _`
    (qspec_then `rs` (qx_choose_then `list_fn` (qx_choose_then `list_result` strip_assume_tac))) >>
  `list_fn = root_fn` by
    (qpat_assum `lookup_function "__entry" _ = SOME list_fn` (fn th =>
      qpat_assum `lookup_function "__entry" _ = SOME root_fn`
        (ACCEPT_TAC o REWRITE_RULE [th, optionTheory.SOME_11]))) >>
  qabbrev_tac `start = vs0 with <|vs_gas_readings := rs; vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  `LENGTH (markf rs) <= LENGTH (gas_events_blocks bound_fuel unit.cu_context root_fn
      (start with <|vs_prev_bb := NONE; vs_current_bb := "__entry"; vs_inst_idx := 0|>))` by
    (qpat_assum `!sh entryfn state marks result. _ /\ _ /\ _ /\ exit_result result /\
         gas_origin_path T (gas_explicit_sites unit.cu_context sh) _ _ _ marks result ==>
         LENGTH marks <= LENGTH (gas_events_blocks bound_fuel unit.cu_context entryfn
           (state with <|vs_prev_bb := NONE; vs_current_bb := "__entry"; vs_inst_idx := 0|>))`
       (qspecl_then [`shadow_ctx`,`root_fn`,`start`,`markf rs`,`list_result`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
       qpat_assum `list_fn = root_fn` (fn th =>
         qpat_assum `gas_origin_path T _ _ list_fn _ (markf rs) list_result`
           (mp_tac o REWRITE_RULE [th])) >>
       simp_tac (srw_ss()) [Abbr `start`, venom_state_fupdcanon]) >> disch_then ACCEPT_TAC) >>
  irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `LENGTH (markf rs)` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule arithmeticTheory.LESS_EQ_TRANS >>
  qexists_tac `LENGTH (gas_events_blocks bound_fuel unit.cu_context root_fn
    (start with <|vs_prev_bb := NONE; vs_current_bb := "__entry"; vs_inst_idx := 0|>))` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `!s. LENGTH (gas_events_blocks bound_fuel _ root_fn s) <= bound`
    (irule o SPEC_ALL)
QED

(* Step 2: the call's readings, as one kept list for every filling, are the
   source's msg.gas readings.  srcs are the walk's first events, one for each
   mark, and origin names each one's source event; those that no RemoveUnused
   deletes are tev's first, and their readings are raw's first. *)
Theorem o2_call_gas_mask_source:
  ^(gen_all ``
  ^retaint_premises /\
  (!gobs. call_storage_ok am txp (MAP SND (call_trace es)) gobs) ==>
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
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `?ctx. !vs. raw_variant fmp vs vs0 ==> _`
    (qx_choose_then `shadow_ctx` assume_tac) >>
  qabbrev_tac `src = \gs. vs0 with <|vs_gas_readings := gs;
                                    vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  `!gs. raw_variant fmp (src gs) vs0` by
    simp[Abbr `src`, raw_variant_def, gas_variant_def, venom_state_component_equality] >>
  `?markf. !gs.
     o2SourceCutClausesScratch$source_unit_execution_correct_retaint T shadow_ctx
       (markf gs) mods exps ret am txp unit (src gs)` by
    (simp[GSYM SKOLEM_THM] >> gen_tac >>
     qpat_assum `!vs. raw_variant fmp vs vs0 ==> _`
       (qspec_then `src gs` mp_tac) >> asm_rewrite_tac[]) >>
  `!gs. source_unit_execution_correct_with_mods shadow_ctx (markf gs)
       mods exps ret am txp unit (src gs)` by
    (gen_tac >> irule o2SourceCutClausesScratchTheory.source_unit_execution_correct_retaint_T_F >>
     simp[]) >>
  qpat_assum `!gs. source_unit_execution_correct_with_mods _ _ _ _ _ _ _ _ _`
    (qspec_then `[]` (mp_tac o REWRITE_RULE [source_unit_execution_correct_with_mods_def])) >>
  disch_then (qx_choosel_then [`entryfn`,`shadow_fn`]
     (map_every assume_tac o List.take o (fn ths => (ths,3)) o CONJUNCTS)) >>
  SUBGOAL_THEN ``?shadow_ctx. !vs. raw_variant fmp vs vs0 ==>
       ?marks. source_unit_execution_correct_with_mods shadow_ctx
         marks mods exps ret am txp unit vs`` assume_tac
  >- (qexists_tac `shadow_ctx` >> rpt strip_tac >>
     qpat_assum `!vs. raw_variant fmp vs vs0 ==> _`
       (qspec_then `vs` mp_tac) >> asm_rewrite_tac[] >>
     metis_tac[o2SourceCutClausesScratchTheory.source_unit_execution_correct_retaint_T_F]) >>
  SUBGOAL_THEN reserved_premises assume_tac >- asm_rewrite_tac[] >>
  `^budget_row` by (mp_tac (SPEC_ALL reserved_row_budget) >> asm_rewrite_tac[]) >>
  qpat_assum `call_state_rel_mods _ _ _ _ _ _`
    (qx_choosel_then [`ctxt`,`rb`,`rest`] (map_every assume_tac o CONJUNCTS) o
     REWRITE_RULE [call_state_rel_mods_def]) >>
  `vs0.vs_code = tx.code` by
    fs[entry_venom_state_frame_fields, frame_tx_rel_def] >>
  SUBGOAL_THEN ``txp = (tx:call_txn)`` assume_tac
  >- (qpat_assum `txp = tx with code := _` SUBST1_TAC >>
      qpat_assum `vs0.vs_code = tx.code` SUBST1_TAC >>
      simp_tac (srw_ss()) [vyperContextTheory.call_txn_component_equality]) >>
  mp_tac (SPEC_ALL o2_call_start_state) >> impl_tac >-
    (asm_rewrite_tac[] >> simp[vyperContextTheory.call_txn_component_equality]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  SUBGOAL_THEN ``vs0 = opt_entry_state_own prog prog' cplan es`` assume_tac
  >- asm_rewrite_tac[opt_entry_state_own_def] >>
  `assemble prog' <> []` by metis_tac[e2eCorrectnessTheory.finalized_assembly_nonempty] >>
  qspecl_then [`mods`,`exps`,`prog`,`prog'`,`am`,`tx`,`es`,`cplan`]
    mp_tac linkedCallEntryTheory.opt_entry_asm_rels_own_mods >>
  impl_tac >- asm_rewrite_tac[] >>
  qpat_assum `vs0 = opt_entry_state_own _ _ _ _` (fn th =>
    disch_then (map_every assume_tac o CONJUNCTS o REWRITE_RULE [GSYM th])) >>
  `initial_venom_state_rel_mods mods am tx vs0` by
    (qspecl_then [`mods`,`exps`,`prog`,`prog'`,`am`,`tx`,`es`,`cplan`]
       mp_tac linkedCallEntryTheory.opt_entry_initial_venom_state_rel_mods >> simp[]) >>
  `~vs0.vs_call_ctx.cc_static` by
    fs[opt_entry_state_own_def, entry_venom_state_def, frame_tx_rel_def] >>
  `o1_run_state_ok vs0 /\ vs0.vs_alloca_next = 0` by
    simp[o1_run_state_ok_def, opt_entry_state_own_def, entry_venom_state_def,
         init_venom_state_def, o1_initial_state_ok_def] >>
  `vs0.vs_outcomes = MAP SND (call_trace es)` by
    simp[opt_entry_state_own_def, entry_venom_state_frame_fields] >>
  `LENGTH vs0.vs_call_ctx.cc_calldata < 2 ** 64` by
    (mp_tac (Q.INST [`bc` |-> `assemble prog'`, `fmp` |-> `vs0.vs_initial_fmp`,
       `vs` |-> `vs0`, `L` |-> `n2w o_f lo_reloc prog prog'`]
       o2DriverOwedRowsTheory.raw_variant_call_entry_calldata_bound_mods) >>
     qpat_assum `vs0 = _ with vs_labels := _` (fn eq =>
       simp_tac bool_ss [GSYM eq]) >>
     simp[raw_variant_def, gas_variant_def, venom_state_component_equality,
          opt_entry_state_own_def, entry_venom_state_def]) >>
  `exprSimHypsDefs$outcomes_accounts_typed (SOME vs0.vs_outcomes)` by
    (`wf_state es /\ balance_bounded (2 ** 256 - 1) es /\ returndata_bounded es` by
       fs[evm_state_ok_def] >>
     drule_all e2eDefsTheory.call_trace_outcomes_bounded >>
     simp[exprSimHypsDefsTheory.outcomes_accounts_typed_def, EVERY_MEM]) >>
  qpat_assum `source_typing_ok_mods _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [source_typing_ok_mods_def]) >>
  `loweringBudgetAccountCodes$account_code_lengths_ok vs0.vs_accounts` by
    (qpat_assum `initial_venom_state_rel_mods _ _ _ vs0`
       (strip_assume_tac o REWRITE_RULE [initial_venom_state_rel_mods_def]) >>
     simp[loweringBudgetAccountCodesTheory.initial_account_codes_after_transfer]) >>
  drule_then strip_assume_tac o2EntryProjectionTheory.o2_unit_pipeline_success >>
  rename1 `run_pipeline_stages _ _ unit _ = SOME (pre,supply)` >>
  `unit_wf unit /\ reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context)` by
    (qpat_assum `run_venom_pipeline _ _ _ _ _ _ = SOME out` mp_tac >>
     qpat_assum `run_pipeline_stages _ _ unit _ = SOME (pre,supply)` (fn th =>
       simp_tac bool_ss [venomPipelineDriverTheory.run_venom_pipeline_def, th]) >>
     simp[o2_pipeline_spec_def, AllCaseEqs(), LET_THM]) >>
  drule_all_then strip_assume_tac runtimeUnitShapeModsTheory.lower_vyper_runtime_unit_source_unit_ok_mods >>
  drule_then strip_assume_tac lower_vyper_runtime_unit_raw_shape_mods >>
  `global_reserved_end pre.cu_context.ctx_global_reserved 0 = SOME 0` by
    metis_tac[lower_vyper_runtime_unit_global_reserved_mods,
              run_pipeline_stages_global_reserved, global_reserved_end_def] >>
  qabbrev_tac `walk = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` >>
  `!gs. initial_venom_state_rel_mods mods am txp (src gs) /\ code_layout_valid (src gs)` by
    (gen_tac >> conj_tac
     >- (qpat_assum `initial_venom_state_rel_mods mods am tx vs0` mp_tac >>
         qpat_assum `txp = (tx:call_txn)` (fn eq =>
           simp_tac (srw_ss()) [eq, Abbr `src`, initial_venom_state_rel_mods_def,
             vyperLoweringCorrectTheory.venom_env_rel_def])) >>
     qpat_assum `code_layout_valid vs0` mp_tac >>
     simp_tac (srw_ss()) [Abbr `src`, lowerDloadDefsTheory.code_layout_valid_def]) >>
  mp_tac (let
    fun specialize (name, value) th =
      let
        val variable = valOf (List.find (fn v => fst (dest_var v) = name)
          (free_vars (concl th)))
      in INST_TY_TERM (match_term variable value) th end
    val producer = o2GasProducerScratchTheory.o2_producer_cut_lowered_memory
      |> specialize ("project", ``\e. e IN gasExplicitSites$gas_explicit_sites unit.cu_context shadow_ctx``)
      |> specialize ("layouts", ``(am:abstract_machine).layouts``)
  in
    Q.INST [`deploy` |-> `F`, `rp` |-> `rpolicy`, `cpl` |-> `cplan`,
      `es0` |-> `es`, `reserved` |-> `0`, `lo` |-> `0`, `name` |-> `"__entry"`,
      `lbl` |-> `"__entry"`, `addr` |-> `txp.target`] producer
  end) >>
  impl_tac
  >- (simp[] >> conj_tac >- fs[] >> qx_gen_tac `gs` >>
      qpat_assum `!gs. initial_venom_state_rel_mods _ _ _ (src gs) /\ _`
        (qspec_then `gs` strip_assume_tac) >>
      qpat_assum `!gs. source_unit_execution_correct_with_mods _ _ _ _ _ _ _ _ _`
        (qspec_then `gs` assume_tac) >>
      qpat_assum `!gs. o2SourceCutClausesScratch$source_unit_execution_correct_retaint T _ _ _ _ _ _ _ _ _`
        (qspec_then `gs` assume_tac) >>
      `ctx_has_dalloca unit.cu_context ==>
        unit_alloca_budget unit.cu_context + 32 * ctx_dload_count unit.cu_context <=
        w2n (src gs).vs_initial_fmp` by simp[Abbr `src`] >>
      drule_all_then (qx_choosel_then [`D`,`fuel`,`extra`] strip_assume_tac)
        linkedRuntimeCertificateFocusTheory.linked_runtime_certificate_raw_entry_boundary >>
      (let
         fun take_cut th =
           qspecl_then [`ret`,`markf gs`,`shadow_ctx`,`txp`,`am`,`src gs`,
                        `unit`,`rpolicy`,`exps`,`mods`] mp_tac th >>
           impl_tac >- asm_rewrite_tac[] >> disch_then assume_tac
       in take_cut o2SourceCutClausesScratchTheory.lowered_inliner_ptr_state_upto_F >>
          take_cut o2SourceCutClausesScratchTheory.lowered_inliner_access_upto
       end) >>
      qexistsl_tac [`D`,`fuel`,`extra`] >>
      qpat_assum `vs0 = _ with vs_labels := _` SUBST_ALL_TAC >>
      fs[Abbr `src`, venom_state_fupdcanon] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then strip_assume_tac >>
  SUBGOAL_THEN stages assume_tac
  >- (conj_tac
      >- (qexistsl_tac [`pre`,`supply`] >> conj_tac >- first_assum ACCEPT_TAC >>
          conj_tac >- simp[Abbr `walk`] >> qexists_tac `relss` >> first_assum ACCEPT_TAC) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `!gs. ?f more evs wf wfn wlbl. _` (qspec_then `[] : bytes32 list` mp_tac) >>
  disch_then (qx_choosel_then [`sourcefuel`,`rest_marks`,`walk_events`,
    `walkfuel`,`walkfn`,`walklbl`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!tail. mem_inv _ _ _ /\ _`
    (qspec_then `[]` (qx_choosel_then [`tf`,`stagefn`,`lbl58`,`rest_events`]
       (map_every assume_tac o CONJUNCTS) o last o CONJUNCTS)) >>
  `(stage 0).ctx_entry = SOME "__entry" /\
    lookup_function "__entry" (stage 0).ctx_functions = SOME walkfn /\
    fn_entry_label walkfn = SOME walklbl` by
    (qpat_assum `stage 0 = walk` (fn th => simp_tac bool_ss [th]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `LENGTH o2_fn_passes = 60` by EVAL_TAC >>
  `!k. 58 <= k /\ k <= 60 ==> o1_ctx_shape_at ShapeO2 (stage k)` by
    (rpt strip_tac >> qpat_assum `!k. k <= LENGTH o2_fn_passes ==> _`
       (qspec_then `k` mp_tac) >> simp[]) >>
  qpat_assum `!k. k <= LENGTH o2_fn_passes ==> _`
    (fn th => map_every (mp_tac o C Q.SPEC th) [`58`,`59`,`60`]) >>
  simp_tac bool_ss [DECIDE ``58n <= 60 /\ 59n <= 60 /\ 60n <= 60``,
    ASSUME ``LENGTH o2_fn_passes = 60``] >>
  rpt (disch_then (map_every assume_tac o CONJUNCTS)) >>
  `EVERY (\fn. wf_ssa fn /\ fn_pseudos_prefix fn /\
          EVERY (\i. i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DJMP) (fn_insts fn))
       (stage 58).ctx_functions /\ EVERY wf_ssa (stage 59).ctx_functions` by
    (qpat_assum `EVERY (o2_fn_row_no_djmp 58) _` mp_tac >>
     qpat_assum `EVERY (o2_fn_row_no_djmp 59) _` mp_tac >>
     simp_tac (srw_ss()) [EVERY_MEM, o2_fn_row_no_djmp_def, o2_fn_row_def] >>
     rpt strip_tac >> res_tac >> fs[]) >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_DFT) any_view (stage 58) (stage 59) /\
    ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) any_view (stage 59) (stage 60)` by
    (qpat_assum `!k. k < 60 ==> ctx_pass_stage _ _ _ _ _`
       (fn th => mp_tac (Q.SPEC `58` th) >> mp_tac (Q.SPEC `59` th)) >>
     simp_tac (srw_ss()) [o2_fn_passes_def, EL_CONS] >>
     simp_tac (srw_ss()) [ctx_pass_stage_def, any_view_def, LIST_REL_EL_EQN] >> metis_tac[]) >>
  `unit.cu_data_segment = []` by
    drule_then ACCEPT_TAC linkedOutputLayoutTheory.lower_vyper_runtime_unit_data_empty_mods >>
  `pre.cu_data_segment = [] /\ out.po_unit.cu_data_segment = []` by
    (conj_tac
     >- (qspecl_then [`o2_pipeline_spec.ps_pre_walk_stages`,`unit`,
             `init_ir_supply unit`,`pre`,`supply`]
           mp_tac o1SymStaticDataTheory.run_pipeline_stages_bytes_only >> simp[]) >>
     qspecl_then [`K T`,`K T`,`K T`,`rpolicy`,`o2_pipeline_spec`,`unit`,`out`]
       mp_tac o1SymStaticDataTheory.run_venom_pipeline_bytes_only >> simp[]) >>
  qabbrev_tac `pruned = prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)` >>
  `!rl. (apply_unit_data_relabels rl pruned).cu_data_segment = []` by
    (gen_tac >> mp_tac (Q.INST [`unit` |-> `pruned`,`rels` |-> `rl`]
       o2DataLabelRefsTheory.apply_unit_data_relabels_headers) >>
     simp[Abbr `pruned`, fcgPruningTheory.prune_unit_fcg_unreachable_fields]) >>
  `ctx_labels_bound (stage 58) vs0.vs_labels` by
    (W (fn (_,g) => mp_tac (Q.INST [
       `u` |-> `pruned`,
       `rl` |-> `FLAT (GENLIST (FLAT o relss) 58)`]
       (PART_MATCH (snd o dest_imp) o2StretchStageProducersTheory.o2_stage_labels_bound g))) >>
     impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> conj_tac
       >- (qpat_assum `code_layout_valid vs0`
             (mp_tac o cj 2 o REWRITE_RULE [lowerDloadDefsTheory.code_layout_valid_def]) >>
           simp_tac std_ss [finite_mapTheory.flookup_thm]) >>
       simp[Abbr `pruned`, fcgPruningTheory.prune_unit_fcg_unreachable_fields]) >>
     disch_then ACCEPT_TAC) >>
  `unit_data_refs_ok out.po_unit` by
    (qpat_assum `unit_data_refs_ok (_ with <|cu_context := stage 60; cu_data_segment := _|>)` mp_tac >>
     simp_tac (srw_ss()) [o2DataLabelRefsTheory.unit_data_refs_ok_def,
       venomCompilerWfTheory.unit_label_namespace_def, venomCompilerWfTheory.unit_data_label_refs_def,
       ASSUME ``stage 60 = out.po_unit.cu_context``, ASSUME ``out.po_unit.cu_data_segment = []``,
       ASSUME ``!rl. (apply_unit_data_relabels rl pruned).cu_data_segment = []``] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `unit_shape_ok_at ShapeO2 out.po_unit /\
   label_flow_own_ok_at ShapeO2 out.po_unit.cu_context /\
   sym_unit_static_ok_at ShapeO2 out.po_unit` by
    (let
       fun at_output th =
         let
           val th = SPEC_ALL th
           val layouts = valOf (List.find (fn v => fst (dest_var v) = "layouts")
             (free_vars (concl th)))
         in mp_tac (REWRITE_RULE [boolTheory.COND_CLAUSES]
              (Q.INST [`deploy` |-> `F`, `rp` |-> `rpolicy`, `addr` |-> `txp.target`]
               (INST_TY_TERM (match_term layouts ``(am:abstract_machine).layouts``) th))) end
       fun use th = at_output th >> impl_tac >-
         (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
         disch_then assume_tac
     in use o2OutputUnitScratchTheory.o2_output_unit_shape_idle_fwd >>
        use o2OutputUnitScratchTheory.o2_output_label_flow_idle_fwd >>
        SUBGOAL_THEN ``(?fn i. MEM fn unit.cu_context.ctx_functions /\
          MEM i (fn_insts fn) /\ MEM (Label "runtime_begin") i.inst_operands) ==>
          EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment`` assume_tac
        >- (strip_tac >>
            drule_all (Q.INST [`source_checks` |-> `({"runtime_begin"},F)`]
              linkedRuntimeLabelReadinessTheory.lower_vyper_runtime_unit_label_checks_mods) >>
            disch_then (qspec_then `Label "runtime_begin"` mp_tac o cj 1 o
              REWRITE_RULE [runtimeLabelInvariantTheory.source_inst_ok_def, EVERY_MEM]) >>
            simp[runtimeLabelInvariantTheory.rb_operand_ok_for_def]) >>
        use o2OutputUnitScratchTheory.o2_output_sym_static_idle_fwd >> simp[]
     end) >>
  `codegen_ready out.po_unit.cu_context` by
    drule_then (ACCEPT_TAC o last o CONJUNCTS)
      venomPipelineDriverPropsTheory.run_venom_pipeline_success_boundary >>
  `code_jump_map_ok prog (lo_reloc prog prog') (build_offset_to_pc prog)` by
    metis_tac[fnPlanPlaceDfsBlockTheory.codegen_assembly_symbols_ok,
      fnPlanPlaceRevertPostambleTheory.code_labels_agree_jump_map_ok,
      fnPlanPlaceRevertPostambleTheory.lo_reloc_code_labels_agree] >>
  `asmSymTable$asm_static_wf_tbl prog` by
    drule_all_then ACCEPT_TAC codegenAsmStaticWfTheory.codegen_asm_static_wf_tbl >>
  `sym_unit_static_ok out.po_unit` by
    fs[codegenSymRelTheory.sym_unit_static_ok_def,
       codegenSymStaticAtTheory.sym_unit_static_ok_at_def] >>
  `!l. ~MEM (asmIR$AsmDataLabel l) prog` by
    drule_all_then ACCEPT_TAC codegenAsmStaticWfTheory.codegen_assembly_no_data_label >>
  `asm_static_wf prog` by simp[codegenSymStaticAtTheory.asm_static_wf_iff_tbl] >>
  `fin = asm_opt_finalizer ==>
    asm_data_env_lo_ok (lo_reloc prog prog') prog
      (asm_data_env prog' vs0.vs_code) vs0.vs_code /\
    sym_table_lo_ok (lo_reloc prog prog') prog (asm_data_env prog' vs0.vs_code)` by
    (strip_tac >>
     `asm_refines_own prog prog'` by
       (irule asmOptFinalizerOwnTheory.asm_opt_finalizer_refines_own >>
        qexists_tac `rpolicy` >> fs[]) >>
     conj_tac
     >- (fs[asmSymOwnCodeTheory.asm_refines_own_def] >>
         irule (cj 2 asmRelocDataEnvTheory.lo_reloc_data_env) >> simp[]) >>
     simp[codegenSymRelTheory.sym_table_lo_ok_def, MEM_FILTER] >>
     metis_tac[asmTableDestTheory.data_label_slots_mem_label, MEM_FILTER]) >>
  `fin = K SOME ==> lo_reloc prog prog' = SND (compute_label_offsets prog)` by
    (strip_tac >> fs[fnPlanPlaceRevertPostambleTheory.lo_reloc_refl]) >>
  `stackPlanTypes$context_plan_layout_wf cplan` by
    drule_then ACCEPT_TAC contextPlanLayoutPropsTheory.generate_context_plan_layout_wf >>
  qpat_assum `o1_run_state_ok vs0` (map_every assume_tac o CONJUNCTS o
     REWRITE_RULE [o1_run_state_ok_def]) >>
  mp_tac (Q.INST [`shape` |-> `ShapeO2`, `lo` |-> `lo_reloc prog prog'`,
    `es0` |-> `es`, `result` |-> `r`, `final` |-> `es'`]
      o2StoppedSelectionScratchTheory.focus_own_prefix_budget_at) >>
  impl_tac >- simp[symFnSimSpecTheory.focus_s7_symbolic_context_own_at_def] >>
  disch_then assume_tac >>
  mp_tac (Q.INST [`name` |-> `"__entry"`, `lbl` |-> `"__entry"`,
    `project` |-> `\e. e IN gasExplicitSites$gas_explicit_sites unit.cu_context shadow_ctx`]
      (INST_TYPE [``:'m`` |-> ``:bool``] (SPEC_ALL o2_producer_route_at))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `walk_prefix` (map_every assume_tac o CONJUNCTS)) >>
  SUBGOAL_THEN before_stop assume_tac
  >- (let
        val selection = Q.INST [`n` |-> `58`, `shape` |-> `ShapeO2`,
          `lo` |-> `lo_reloc prog prog'`, `cpl` |-> `cplan`, `es0` |-> `es`,
          `nm` |-> `"__entry"`, `lbl` |-> `lbl58`, `o2pc` |-> `build_offset_to_pc prog`,
          `result` |-> `r`, `final` |-> `es'`]
          (INST_TYPE [``:'g`` |-> ``:bytes32 list # bytes32 list``, ``:'m`` |-> ``:bool``]
            o2StoppedSelectionScratchTheory.focus_walk_stopped_selection_own_at)
          |> PURE_REWRITE_RULE [DECIDE ``58 + 1 = 59n``, DECIDE ``58 + 2 = 60n``]
        val vars = fst (strip_exists selection_concl)
        fun picked v = "sel_" ^ fst (dest_var v)
        fun witness v =
          if fst (dest_var v) = "nm" then QUOTE "\"__entry\"" else QUOTE (picked v)
      in
        qpat_assum `!g. ?f:num. _ /\ _ /\ mem_inv _ _ _ /\ _` (fn route =>
          mp_tac (PART_MATCH (last o strip_conj o fst o dest_imp) selection (concl route))) >>
        impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
        disch_then (qx_choosel_then (map (fn v => [QUOTE (picked v)]) vars)
          (map_every assume_tac o CONJUNCTS)) >>
        qexistsl_tac (map (fn v => [witness v]) (fst (strip_exists before_stop)))
      end >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      rpt strip_tac >>
      qpat_assum `?align cursors old_asm old_sym costs. LENGTH costs = LENGTH _ /\ _`
        (qx_choosel_then [`align`,`cursors`,`saved_asm`,`saved_sym`,`costs`]
           (mp_tac o last o CONJUNCTS)) >>
      disch_then (qspec_then `k` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      Cases_on `EL (align k) (sel_q80::sel_qs8)` >>
      Cases_on `EL k (sel_q90::sel_qs9)` >> simp[]) >>
  mp_tac (Q.INST [`name` |-> `"__entry"`, `lbl` |-> `"__entry"`,
    `project` |-> `\e. e IN gasExplicitSites$gas_explicit_sites unit.cu_context shadow_ctx`]
    (SPEC_ALL o2_walk_kept_events_prefix)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `stage 0 = walk` (fn th => PURE_REWRITE_TAC [th]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`slots`,`tev`,`unused`]
    (map_every assume_tac o CONJUNCTS)) >>
  mp_tac (SPEC_ALL o2_call_walk_events_bounded) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qpat_assum `!gs. source_unit_execution_correct_with_mods shadow_ctx (markf gs)
        mods exps ret am txp unit (src gs)` mp_tac >>
    simp_tac bool_ss [Abbr `src`]) >>
  disch_then (qx_choose_then `bound` assume_tac) >>
  qexistsl_tac [`stage`,`origin`,`slots`,`tev`,`unused`] >>
  conj_tac >- (qpat_assum `^stages`
    (ACCEPT_TAC o REWRITE_RULE [ASSUME ``LENGTH o2_fn_passes = 60``])) >>
  conj_tac >- asm_rewrite_tac[] >>
  W (fn (_,g) => let
    val th = PART_MATCH (snd o dest_imp) o2GasMaskProjectionScratchTheory.gas_mask_projection_prefix g
    val walk_subst = map (fn v => v |-> at_walk v) (free_vars (concl th))
  in mp_tac (Q.INST [`n` |-> `bound`,
      `explicit` |-> `\e. origin e IN gasExplicitSites$gas_explicit_sites unit.cu_context shadow_ctx`]
      (INST walk_subst th)) end) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `stage 0 = walk` (fn th => PURE_REWRITE_TAC [th]) >>
      REWRITE_TAC [venom_state_fupdcanon] >>
      conj_tac
      >- (qx_gen_tac `rs` >>
          qpat_assum `!gs. ?f more evs wf wfn wlbl. _` (qspec_then `rs` mp_tac) >>
          disch_then (qx_choosel_then [`sf`,`extra`,`evs`,`fillfuel`,`wfn`,`wlbl`]
            (map_every assume_tac o CONJUNCTS)) >>
          `wfn = walkfn` by
            (qpat_assum `lookup_function "__entry" walk.ctx_functions = SOME wfn` mp_tac >>
             simp_tac bool_ss [ASSUME ``lookup_function "__entry" walk.ctx_functions = SOME walkfn``,
                               optionTheory.SOME_11]) >>
          pop_assum SUBST_ALL_TAC >>
          `wlbl = walklbl` by
            (qpat_assum `fn_entry_label walkfn = SOME wlbl` mp_tac >>
             simp_tac bool_ss [ASSUME ``fn_entry_label walkfn = SOME walklbl``, optionTheory.SOME_11]) >>
          pop_assum SUBST_ALL_TAC >>
          qexists_tac `fillfuel` >>
          qpat_assum `MAP origin evs = TAKE _ _`
            (mp_tac o AP_TERM ``MAP (\e. e IN gasExplicitSites$gas_explicit_sites unit.cu_context shadow_ctx)``) >>
          simp[MAP_MAP_o, MAP_TAKE, combinTheory.o_DEF, TAKE_APPEND1, arithmeticTheory.MIN_LE]) >>
      conj_tac
      >- (qpat_assum `^(let val (n, property) = dest_exists one_bound
                         in subst [n |-> ``bound:num``] property end)` (fn th =>
            qpat_assum `stage 0 = walk` (fn hw =>
              ACCEPT_TAC (REWRITE_RULE [hw,venom_state_fupdcanon] th)))) >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> qx_gen_tac `suffix` >>
      `MIN (LENGTH (markf rs)) (LENGTH rs) = LENGTH (markf rs)` by
        simp[arithmeticTheory.MIN_EQ_LE] >>
      qpat_assum `!gs. ?f more evs wf wfn wlbl. _` (qspec_then `rs` mp_tac) >>
      qpat_assum `MIN (LENGTH (markf rs)) (LENGTH rs) = _` (fn th => PURE_REWRITE_TAC [th]) >>
      disch_then (qx_choosel_then [`sf`,`extra`,`evs`,`fillfuel`,`wfn`,`wlbl`]
        (map_every assume_tac o CONJUNCTS)) >>
      `wfn = walkfn` by
        (qpat_assum `lookup_function "__entry" walk.ctx_functions = SOME wfn` mp_tac >>
         simp_tac bool_ss [ASSUME ``lookup_function "__entry" walk.ctx_functions = SOME walkfn``,
                           optionTheory.SOME_11]) >>
      pop_assum SUBST_ALL_TAC >>
      `wlbl = walklbl` by
        (qpat_assum `fn_entry_label walkfn = SOME wlbl` mp_tac >>
         simp_tac bool_ss [ASSUME ``fn_entry_label walkfn = SOME walklbl``, optionTheory.SOME_11]) >>
      pop_assum SUBST_ALL_TAC >>
      `LENGTH evs = LENGTH (markf rs)` by
        (qpat_assum `evs = TAKE (LENGTH (markf rs)) _` SUBST1_TAC >>
         asm_simp_tac bool_ss [LENGTH_TAKE_EQ]) >>
      `evs = TAKE (LENGTH (markf rs)) (gas_events_blocks fuel walk walkfn
        (vs0 with <|vs_prev_bb := NONE; vs_current_bb := walklbl; vs_inst_idx := 0;
                    vs_gas_readings := rs; vs_fmp := fmp; vs_initial_fmp := fmp|>))` by
        (qpat_assum `evs = TAKE (LENGTH (markf rs)) _` SUBST1_TAC >>
         irule kept_events_common_take >> asm_rewrite_tac[]) >>
      qpat_x_assum `gas_event_pad _ (TAKE _ (gas_events_blocks fuel _ _ _)) rs raw` mp_tac >>
      pop_assum (fn eq => PURE_REWRITE_TAC [GSYM eq] >> assume_tac eq) >>
      disch_then assume_tac >>
      `FILTER (\e. ~^deleted e) evs <<= tev` by
        (qpat_assum `^kept_prefix`
           (qspecl_then [`rs`,`raw`,`[]`,`LENGTH (markf rs)`,`fuel`] mp_tac) >>
         qpat_assum `stage 0 = walk` (fn th => simp_tac bool_ss [th, venom_state_fupdcanon, APPEND_NIL]) >>
         qpat_assum `evs = TAKE _ (gas_events_blocks fuel _ _ _)` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
         impl_tac >- (rpt conj_tac >>
           (first_assum ACCEPT_TAC ORELSE
            (simp_tac bool_ss [arithmeticTheory.LESS_EQ_REFL] >>
             first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [])))) >>
         simp_tac bool_ss []) >>
      qabbrev_tac `kept = FILTER (\e. ~^deleted e) evs` >>
      qabbrev_tac `filled = MAP SND (FILTER (\(e,w). ~^deleted e)
        (ZIP (evs, TAKE (LENGTH evs) rs)))` >>
      `LENGTH filled = LENGTH kept` by
        (simp[Abbr `filled`, Abbr `kept`] >>
         `MAP FST (ZIP (evs, TAKE (LENGTH evs) rs)) = evs` by simp[MAP_ZIP, LENGTH_TAKE_EQ] >>
         pop_assum (mp_tac o AP_TERM ``FILTER (\e:string # num. ~^deleted e)``) >>
         simp[rich_listTheory.FILTER_MAP, combinTheory.o_DEF, pairTheory.LAMBDA_PROD] >> strip_tac >>
         pop_assum (mp_tac o AP_TERM ``LENGTH : (string # num) list -> num``) >> simp[]) >>
      `LENGTH kept <= LENGTH raw` by
        (drule rich_listTheory.IS_PREFIX_LENGTH >> simp[] >> strip_tac >>
         qpat_assum `LIST_REL _ slots raw` (mp_tac o MATCH_MP LIST_REL_LENGTH) >> simp[]) >>
      `filled <<= raw` by
        (mp_tac (Q.INST [`short` |-> `evs`, `full` |-> `evs`, `rs` |-> `rs`,
            `del` |-> `^deleted`, `tgt` |-> `raw`, `fill` |-> `filled`]
          (INST_TYPE [``:'a`` |-> ``:string # num``] kept_pad_prefix_agrees)) >>
         impl_tac >- simp[Abbr `filled`] >>
         qpat_assum `Abbrev (kept = _)` (fn th =>
           simp_tac bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
         simp[gasOracleReplayTheory.gas_prefix_def, TAKE_APPEND1] >> strip_tac >>
         simp[rich_listTheory.IS_PREFIX_EQ_TAKE] >> qexists_tac `LENGTH kept` >> simp[]) >>
      CONV_TAC BETA_CONV >>
      qexistsl_tac [`src rs`,`markf rs`,`suffix`,`raw`,`evs`,`sf`,`"__entry"`,`entryfn`,`"__entry"`] >>
      `(src rs).vs_gas_readings = rs` by simp[Abbr `src`] >>
      SUBGOAL_THEN ``?ctx. source_unit_execution_correct_with_mods ctx (markf (rs:bytes32 list))
        mods exps ret am txp unit (src rs)`` assume_tac
      >- (qexists_tac `shadow_ctx` >>
          qpat_assum `!gs. source_unit_execution_correct_with_mods _ _ _ _ _ _ _ _ _`
            (qspec_then `rs` ACCEPT_TAC)) >>
      `MAP origin evs = TAKE (LENGTH (markf rs)) ^(events ``sf:num`` ``unit.cu_context``
        ``entryfn:ir_function`` ``(src:bytes32 list -> venom_state) rs`` ``"__entry"``)` by
        (qpat_assum `MAP origin evs = TAKE _ _` mp_tac >>
         simp_tac (srw_ss()) [Abbr `src`, venom_state_fupdcanon]) >>
      qpat_assum `(src rs).vs_gas_readings = rs` (fn th => PURE_REWRITE_TAC [th]) >>
      qpat_assum `filled <<= raw` mp_tac >> qpat_assum `kept <<= tev` mp_tac >>
      simp_tac bool_ss [Abbr `filled`, Abbr `kept`] >>
      rpt strip_tac >> (first_assum ACCEPT_TAC ORELSE asm_rewrite_tac[])) >>
  disch_then ACCEPT_TAC
QED

(* What gas_stopped_replay_own_at concludes, for a list rds of readings at 58. *)
val replay_result = gas_stopped_replay_own_at
  |> concl |> strip_forall |> snd |> dest_imp |> snd
  |> subst [``raw ++ [0w:bytes32]`` |-> ``rds:bytes32 list``];

val source_start = ``vs0 with <|vs_gas_readings := rs; vs_fmp := fmp;
                                vs_initial_fmp := fmp|>``;

(* The frame of a call whose run at 60 first breaks the lowered memory fact at a
   create's halt window ends exceptionally: O1's text at the O2 pipeline. *)
val outcome_text =
  let
    val landed = concl createExcuseOutcomeTheory.call_create_window_frame_outcome
    val to_o2 = [
      ``o1PipelineCorrect$o1_pipeline`` |-> ``o2_unit_pipeline``,
      code_end_shape]
    val _ = List.all (fn {redex,...} => can (find_term (aconv redex)) landed) to_o2
      orelse raise Fail "an O1 constant was not found"
  in subst to_o2 landed end;

Theorem o2_call_create_window_frame_outcome:
  ^outcome_text
Proof
  cheat
QED

(* deleted at a sublist of its positions, and the two runs the split relates. *)
fun deleted_at positions =
  let
    val all = ``[28; 33; 36; 45; 50; 55; 57] : num list``
    val _ = can (find_term (aconv all)) deleted orelse
      raise Fail "the deleting positions were not found"
  in subst [all |-> positions] deleted end;
val deleted_to_55 = deleted_at ``[28; 33; 36; 45; 50; 55] : num list``;
val deleted_57 = deleted_at ``[57] : num list``;
val run_0 = events ``fuel:num`` ``(stage:num -> venom_context) 0``
  ``fn:ir_function`` source_start ``lbl:string``;
fun run_56 fuel = events fuel ``(stage:num -> venom_context) 56``
  ``fn':ir_function`` ``vs0 with vs_gas_readings := ms`` ``lbl':string``;

(* The pad of the seven deleting positions splits at 56, with one middle list
   for every fuel.  The last antecedent is the last conjunct of
   o2_gas_chain_all_readings, at every ms its pad antecedent allows.
   Expected route: gas_event_pad_factor, gas_event_pad_append (midRu45Padding)
   and keep_padding_tail (o2RunRemoveUnusedKeepGas).  STATED, NOT PROVED. *)
Theorem o2_pad_split_at_56:
  ^(gen_all ``
  ^stages /\
  (stage 0).ctx_entry = SOME name /\
  lookup_function name (stage 0).ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  (stage 56).ctx_entry = SOME name /\
  lookup_function name (stage 56).ctx_functions = SOME fn' /\
  fn_entry_label fn' = SOME lbl' /\
  (!fuel. gas_event_pad ^deleted ^run_0 rs rds) /\
  (!ms. (!fuel. gas_event_pad ^deleted_to_55 ^run_0 rs ms) ==>
        !fuel. ?fuel' extra.
          ^(run_56 ``fuel':num``) =
          FILTER (\e. ~(^deleted_to_55) e) ^run_0 ++ extra) ==>
  ?ms. (!fuel. gas_event_pad ^deleted_to_55 ^run_0 rs ms) /\
       (!fuel. gas_event_pad ^deleted_57 ^(run_56 ``fuel:num``) ms rds)``)
Proof
  cheat
QED

(* The chain's hypotheses that the stages do not give, at C = stage 0, the
   stage's own functions and the source start, from its hypothesis term. *)
val chain_rows =
  let
    val asked = ["ctx_invoke_param_arity_ok", "ir_supply_inst_ok",
      "m2v_promotable_wf", "m2v_return_size_bounded", "MEMTOP",
      "recordtype.ir_function.seldef.fn_fmp_signature", "icf_multi_defined_vars",
      "src_inv_of", "le_sites_ok", "o2_stale_run_ok"]
    val asks = can (find_term (fn t =>
      is_const t andalso Lib.mem (fst (dest_const t)) asked))
    val split = dest_imp o snd o strip_forall
    val (walk, at_w) = split (concl o2GasChainTheory.o2_gas_chain_all_readings)
    val (run, _) = split (snd (split (snd (split at_w))))
    val rows = filter asks (strip_conj walk @ strip_conj run)
    val _ = length rows = 12 orelse raise Fail "chain hypotheses changed"
  in
    list_mk_conj rows
    |> subst [``C:venom_context`` |-> ``(stage:num -> venom_context) 0``,
              ``form:num -> string -> ir_function`` |->
                ``\p g. THE (lookup_function g
                        ((stage:num -> venom_context) p).ctx_functions)``,
              ``vs:venom_state`` |-> source_start]
    |> QCONV (DEPTH_CONV BETA_CONV) |> concl |> rhs
  end;

(* Common inputs for the stage-56 chain and the pad split. *)
val tied_chain_hyps = ``
  ^premises /\ ^stages /\ ~vs0.vs_call_ctx.cc_static /\ dead_wf D /\
  ^chain_rows``;

val tied_entry_pair = ``
  (stage 0).ctx_entry = SOME name /\
  lookup_function name (stage 0).ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  (stage 56).ctx_entry = SOME name /\
  lookup_function name (stage 56).ctx_functions = SOME fn' /\
  fn_entry_label fn' = SOME lbl'``;

val tied_mid_pad = ``!fuel. gas_event_pad ^deleted_to_55 ^run_0 rs ms``;

val tied_chain_sim = ``
  ctx_sim_fuel I D (stage 0) (stage 56) (^source_start)
    (vs0 with vs_gas_readings := ms)``;

val tied_chain_revert = ``
  !fuel u. run_context fuel (stage 0) (^source_start) = Abort Revert_abort u ==>
    ?u'. run_context fuel (stage 56) (vs0 with vs_gas_readings := ms) =
             Abort Revert_abort u' /\ u'.vs_returndata = u.vs_returndata``;

val tied_chain_events = ``
  !fuel. ?fuel' extra. ^(run_56 ``fuel':num``) =
    FILTER (\e. ~(^deleted_to_55) e) ^run_0 ++ extra``;

Triviality tied_readings_stage56_chain:
  ^(gen_all ``^tied_chain_hyps ==>
    ?name fn lbl fn' lbl'. ^tied_entry_pair /\
    !ms. ^tied_mid_pad ==> ^tied_chain_sim /\ ^tied_chain_revert /\ ^tied_chain_events``)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?pre supply. _` (qx_choose_then `pre` (qx_choose_then `supply` strip_assume_tac)) >>
  `LENGTH o2_fn_passes = 60` by simp[o2_fn_passes_def] >>
  `!p. p <= 60 ==>
       o1_ctx_shape_at ShapeO2 (stage p) /\
       EVERY (o2_fn_row_no_djmp p) (stage p).ctx_functions /\
       (stage p).ctx_entry = (stage 0).ctx_entry /\
       (stage p).ctx_global_reserved = (stage 0).ctx_global_reserved /\
       ctx_fn_names (stage p) = ctx_fn_names (stage 0)` by
    (gen_tac >> disch_tac >> qpat_assum `!k. k <= LENGTH o2_fn_passes ==> _`
       (fn th => mp_tac (Q.SPEC `p` th) >> mp_tac (Q.SPEC `0` th)) >>
     simp_tac (srw_ss()) [] >> metis_tac[]) >>
  qabbrev_tac `form = \p g. THE (lookup_function g (stage p).ctx_functions)` >>
  `!p. p <= 60 ==> ALL_DISTINCT (ctx_fn_names (stage p))` by
    (gen_tac >> disch_tac >> qpat_assum `!p. p <= 60 ==> o1_ctx_shape_at _ _ /\ _`
       (fn th => mp_tac (cj 1 (MATCH_MP th (ASSUME ``p <= 60n``)))) >>
     simp_tac bool_ss [o1_ctx_shape_at_def, venomWfTheory.ctx_wf_def,
                       venomWfTheory.ctx_distinct_fn_names_def] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `!p g. p <= 60 /\ MEM g (ctx_fn_names (stage 0)) ==>
       lookup_function g (stage p).ctx_functions = SOME (form p g) /\
       (form p g).fn_name = g` by
    (rpt gen_tac >> strip_tac >> `MEM g (ctx_fn_names (stage p))` by metis_tac[] >>
     Cases_on `lookup_function g (stage p).ctx_functions` >>
     gvs[Abbr `form`, ctx_fn_names_def] >>
     metis_tac[lookup_function_not_mem, ctxLookupAgreeHelpersTheory.lookup_function_selected_name]) >>
  `!p. p <= 60 ==> MAP (form p) (ctx_fn_names (stage 0)) = (stage p).ctx_functions` by
    (rpt strip_tac >> `ctx_fn_names (stage 0) = ctx_fn_names (stage p)` by metis_tac[] >>
     pop_assum SUBST1_TAC >>
     simp_tac (srw_ss()) [ctx_fn_names_def, LIST_EQ_REWRITE, EL_MAP, Abbr `form`] >>
     rpt strip_tac >>
     `ALL_DISTINCT (MAP (\f. f.fn_name) (stage p).ctx_functions)` by
       metis_tac[ctx_fn_names_def] >>
     rename1 `j < LENGTH (stage p).ctx_functions` >>
     `lookup_function (EL j (stage p).ctx_functions).fn_name (stage p).ctx_functions =
        SOME (EL j (stage p).ctx_functions)` by
       (drule o1ScheduleDecompHelpersTheory.lookup_function_member_iff >> simp[EL_MEM]) >>
     simp[]) >>
  `!p. p <= 60 ==> o2MiddleStretchDefs$all_at (stage 0) form p = stage p` by
    (rpt strip_tac >>
     qpat_assum `!p. p <= 60 ==> MAP _ _ = _`
       (fn th => assume_tac (MATCH_MP th (ASSUME ``p <= 60n``))) >>
     qpat_assum `!p. p <= 60 ==> o1_ctx_shape_at _ _ /\ _`
       (fn th => map_every assume_tac (CONJUNCTS (MATCH_MP th (ASSUME ``p <= 60n``)))) >>
     asm_simp_tac (srw_ss()) [o2MiddleStretchDefsTheory.all_at_def,
       venom_context_component_equality, GSYM (SIMP_CONV (srw_ss())
         [ctx_fn_names_def, MAP_MAP_o, combinTheory.o_DEF]
         ``MAP (form p) (ctx_fn_names (stage 0))``)]) >>
  `!k. k = 0 \/ k = 6 \/ k = 12 ==>
       !fn bb. MEM fn (all_at (stage 0) form k).ctx_functions /\ MEM bb fn.fn_blocks /\
               bb.bb_instructions <> [] ==> (LAST bb.bb_instructions).inst_opcode <> DJMP` by
    (rpt strip_tac >> `k <= 60` by decide_tac >>
     `MEM fn (stage k).ctx_functions` by
       (qpat_assum `!p. p <= 60 ==> all_at (stage 0) form p = stage p`
          (fn th => REWRITE_TAC [GSYM (MATCH_MP th (ASSUME ``k <= 60n``))]) >>
        first_assum ACCEPT_TAC) >>
     `MEM (LAST bb.bb_instructions) (fn_insts fn)` by
       (irule venomFnInstsProofsTheory.MEM_fn_insts >> qexists_tac `bb` >> simp[LAST_MEM]) >>
     qpat_assum `!p. p <= 60 ==> o1_ctx_shape_at _ _ /\ _`
       (assume_tac o cj 2 o C MATCH_MP (ASSUME ``k <= 60n``)) >>
     map_every mp_tac [ASSUME ``EVERY (o2_fn_row_no_djmp k) (stage k).ctx_functions``,
       ASSUME ``MEM fn (stage (k:num)).ctx_functions``,
       ASSUME ``MEM (LAST bb.bb_instructions) (fn_insts fn)``,
       ASSUME ``(LAST bb.bb_instructions).inst_opcode = DJMP``] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     REWRITE_TAC [EVERY_MEM, o2_fn_row_no_djmp_def] >> metis_tac[]) >>
  `!p. p <= 60 ==> ctx_wf (stage p) /\ wf_invoke_targets (stage p) /\
                   EVERY wf_function (stage p).ctx_functions` by
    (gen_tac >> disch_tac >> qpat_assum `!p. p <= 60 ==> o1_ctx_shape_at _ _ /\ _`
       (mp_tac o cj 1 o C MATCH_MP (ASSUME ``p <= 60n``)) >>
     simp_tac (srw_ss()) [o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM,
                         venomWfTheory.wf_invoke_targets_def, fn_invoke_ok_def] >>
     metis_tac[]) >>
  `!p. p <= 60 ==> EVERY (o2_fn_row_djmp_inv p) (stage p).ctx_functions` by
    (gen_tac >> disch_tac >> qpat_assum `!p. p <= 60 ==> o1_ctx_shape_at _ _ /\ _`
       (mp_tac o cj 2 o C MATCH_MP (ASSUME ``p <= 60n``)) >>
     simp_tac (srw_ss()) [EVERY_MEM, o2_fn_row_no_djmp_def, o2_fn_row_djmp_inv_def] >>
     disch_then (fn th => gen_tac >> disch_then (strip_assume_tac o MATCH_MP th)) >>
     asm_rewrite_tac[] >> disch_tac >>
     irule o2ScfgDjumpAbsenceTheory.scfg_djmp_inv_of_no_djmp >> rpt strip_tac >>
     metis_tac[venomFnInstsProofsTheory.MEM_fn_insts, LAST_MEM]) >>
  `?name. pre.cu_context.ctx_entry = SOME name /\
          reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context)` by
    (drule o2EntryProjectionTheory.o2_unit_pipeline_success >>
     disch_then (strip_assume_tac o MATCH_MP o2PipelineStatementsTheory.o2_driver_runs o cj 1) >>
     metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
  qabbrev_tac `graph = fcg_analyze pre.cu_context` >>
  `fcg_analyze (stage 0) = graph /\ (stage 0).ctx_entry = SOME name` by
    (conj_tac >- (mp_tac (Q.INST [`unit` |-> `pre`, `fcg` |-> `fcg_analyze pre.cu_context`]
        fcgPruningTheory.fcg_analyze_prune_reachable_wf) >>
        qpat_assum `stage 0 = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
        simp_tac bool_ss [Abbr `graph`] >> metis_tac[venomWfTheory.ctx_wf_def, DECIDE ``0n <= 60``]) >>
     simp[fcgPruningTheory.prune_unit_fcg_unreachable_fields]) >>
  qabbrev_tac `names = fcg_postorder graph name` >>
  `ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names (stage 0))) /\
   callee_first names (stage 0).ctx_functions` by
    (`ctx_wf (stage 0) /\ wf_invoke_targets (stage 0)` by simp[] >>
     `!n. MEM n (ctx_fn_names (stage 0)) <=> fcg_is_reachable graph n` by
       (gen_tac >> eq_tac >- simp[Abbr `graph`, ctx_fn_names_def,
           fcgPruningTheory.prune_fcg_unreachable_names, MEM_FILTER] >>
        disch_tac >> irule fcgCorrectnessProofTheory.fcg_analyze_reachable_in_context_proof >>
        asm_rewrite_tac[]) >>
     conj_tac >- simp[Abbr `names`, fcgPostorderTheory.fcg_postorder_all_distinct] >>
     conj_tac >-
       (drule_all fcgPostorderTheory.fcg_postorder_reachable_set >>
        simp_tac (srw_ss()) [pred_setTheory.EXTENSION, GSYM fcg_is_reachable_def] >>
        metis_tac[]) >>
     simp_tac bool_ss [callee_first_def, Abbr `names`] >> rpt strip_tac >>
     `MEM g.fn_name (ctx_fn_names (stage 0))` by
       (simp_tac (srw_ss()) [ctx_fn_names_def, MEM_MAP] >> qexists_tac `g` >> simp[]) >>
     `fcg_is_reachable (fcg_analyze (stage 0)) g.fn_name` by metis_tac[] >>
     drule_all_then assume_tac o1ComposeSupportTheory.member_invoke_direct_call >>
     drule_all_then assume_tac fcgCorrectnessProofTheory.fcg_analyze_callees_complete_proof >>
     qpat_assum `reachable_fcg_acyclic _ _` (mp_tac o SIMP_RULE (srw_ss())
       [reachable_fcg_acyclic_def, LET_THM, EVERY_MEM, GSYM fcg_is_reachable_def,
        ASSUME ``pre.cu_context.ctx_entry = SOME name``]) >>
     disch_then (qspec_then `g.fn_name` mp_tac) >> metis_tac[]) >>
  `!p. p <= 60 ==> callee_first names (stage p).ctx_functions` by
    (mp_tac (Q.INST [`names` |-> `names`, `stage` |-> `stage`, `passes` |-> `o2_fn_passes`,
       `rpolicy` |-> `rpolicy`, `n` |-> `60`] o2StretchStageProducersTheory.callee_first_stages) >>
     impl_tac >- (asm_rewrite_tac[] >> rpt strip_tac >>
       qpat_assum `!k. k < 60 ==> ctx_pass_stage _ _ _ _ _` drule >> metis_tac[]) >>
     disch_then ACCEPT_TAC) >>
  `!p nm. p <= 60 /\ (stage p).ctx_entry = SOME nm ==>
     lookup_function nm (stage p).ctx_functions = SOME (form p nm) /\
     ?lbl. fn_entry_label (form p nm) = SOME lbl` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!p. p <= 60 ==> ctx_wf _ /\ _` (strip_assume_tac o SIMP_RULE bool_ss
       [venomWfTheory.ctx_wf_def, venomWfTheory.ctx_has_entry_compute] o C MATCH_MP (ASSUME ``p <= 60n``)) >>
     `lookup_function nm (stage p).ctx_functions = SOME (form p nm)` by
       (qpat_assum `!p g. _ ==> lookup_function _ _ = _ /\ _` (qspecl_then [`p`,`nm`] mp_tac) >>
        impl_tac >- (qpat_x_assum `(case (stage p).ctx_entry of NONE => F | SOME _ => _)` mp_tac >> simp[]) >>
        strip_tac >> first_assum ACCEPT_TAC) >>
     `wf_function (form p nm)` by metis_tac[EVERY_MEM, lookup_function_MEM] >>
     fs[venomWfTheory.wf_function_def, venomWfTheory.fn_has_entry_def,
        fn_entry_label_def, entry_block_def, NULL_EQ, optionTheory.OPTION_MAP_DEF]) >>
  `code_layout_valid vs0` by
    (qpat_assum `vs0 = _ with vs_labels := _` SUBST1_TAC >>
     irule o2DriverOwedRowsTheory.o2_call_entry_code_layout_valid_mods >>
     metis_tac[o2DriverOwedRowsTheory.lo_reloc_code_end]) >>
  `o1_run_state_ok vs0 /\ "code_end" IN FDOM vs0.vs_labels` by
    (conj_tac >- simp[o1_run_state_ok_def, entry_venom_state_def,
                       init_venom_state_def, o1_initial_state_ok_def] >>
     qpat_assum `code_layout_valid vs0`
       (mp_tac o cj 2 o REWRITE_RULE [lowerDloadDefsTheory.code_layout_valid_def]) >>
     simp_tac std_ss [finite_mapTheory.flookup_thm]) >>
  `LENGTH vs0.vs_call_ctx.cc_calldata < dimword (:256)` by
    (mp_tac (Q.INST [`bc` |-> `assemble prog'`, `fmp` |-> `vs0.vs_initial_fmp`,
       `vs` |-> `vs0`, `L` |-> `n2w o_f lo_reloc prog prog'`]
       o2DriverOwedRowsTheory.raw_variant_call_entry_calldata_bound_mods) >>
     simp[raw_variant_def, gas_variant_def, entry_venom_state_def,
          venom_state_component_equality, wordsTheory.dimword_def,
          fcpLib.INDEX_CONV ``dimindex(:256)``]) >>
  `pre.cu_data_segment = []` by
    (`unit.cu_data_segment = []` by
       drule_then ACCEPT_TAC linkedOutputLayoutTheory.lower_vyper_runtime_unit_data_empty_mods >>
     qspecl_then [`o2_pipeline_spec.ps_pre_walk_stages`,`unit`,
        `init_ir_supply unit`,`pre`,`supply`] mp_tac o1SymStaticDataTheory.run_pipeline_stages_bytes_only >> simp[]) >>
  `!p. p <= 60 ==> !L:string |-> bytes32. "code_end" IN FDOM L ==> ctx_labels_bound (stage p) L` by
    (rpt strip_tac >> W (fn (_,g) => mp_tac (Q.INST [
       `u` |-> `prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)`,
       `rl` |-> `FLAT (GENLIST (FLAT o relss) p)`]
       (PART_MATCH (snd o dest_imp) o2StretchStageProducersTheory.o2_stage_labels_bound g))) >>
     impl_tac >-
       (`p <= LENGTH o2_fn_passes` by simp[] >>
        qpat_assum `!k. k <= LENGTH o2_fn_passes ==> _` (strip_assume_tac o C MATCH_MP (ASSUME ``p <= LENGTH o2_fn_passes``)) >>
        simp[fcgPruningTheory.prune_unit_fcg_unreachable_fields, Abbr `graph`]) >>
     disch_then ACCEPT_TAC) >>
  qpat_assum `!k. k < 60 ==> ctx_pass_stage _ _ _ _ _`
    (fn th => map_every (assume_tac o SIMP_RULE (srw_ss()) [o2_fn_passes_def] o C Q.SPEC th)
       [`56`,`57`,`58`,`59`]) >>
  `max_live_eom (stage 56) = max_live_eom (stage 60)` by
    (map_every (fn k => qpat_assum `ctx_pass_stage _ _ _ (stage ^k) _`
       (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
          o1ComposeSupportTheory.ctx_pass_stage_max_live_eom))) [``56``,``57``,``58``,``59``] >>
     simp_tac (srw_ss()) [venomPassDispatcherTheory.fn_pass_static_layout_effect_def,
                         fn_pass_tag_def] >> metis_tac[]) >>
  `!gs. fmp_variant_room (SOME fmp) (stage 56) (vs0 with vs_gas_readings := gs) /\
        o1_run_state_ok (vs0 with vs_gas_readings := gs)` by
    (gen_tac >> conj_tac >-
       (qpat_assum `fmp_variant_room (SOME _) out.po_unit.cu_context vs0` mp_tac >>
        simp_tac (srw_ss()) [GSYM (ASSUME ``stage 60 = out.po_unit.cu_context``),
          ASSUME ``max_live_eom (stage 56) = max_live_eom (stage 60)``, fmp_variant_room_def]) >>
     irule gas_variant_run_state_ok >> qexists_tac `vs0` >>
     simp[gas_variant_def, venom_state_component_equality]) >>
  `!fn i l. MEM fn (stage 28).ctx_functions /\ MEM i (fn_insts fn) /\
       MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP vs0.vs_labels l)` by
    (rpt gen_tac >> strip_tac >>
     `!rl. (apply_unit_data_relabels rl (prune_unit_fcg_unreachable pre graph)).cu_data_segment = []` by
       (gen_tac >> mp_tac (Q.INST [`unit` |-> `prune_unit_fcg_unreachable pre graph`, `rels` |-> `rl`]
          o2DataLabelRefsTheory.apply_unit_data_relabels_headers) >>
        simp[fcgPruningTheory.prune_unit_fcg_unreachable_fields, MAP_EQ_NIL]) >>
     qpat_assum `!k. k <= LENGTH o2_fn_passes ==> _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [ASSUME ``LENGTH o2_fn_passes = 60n``] o Q.SPEC `28`) >>
     qpat_assum `unit_data_refs_ok _` (mp_tac o Q.SPECL [`fn`,`i`,`l`] o List.last o CONJUNCTS o
       REWRITE_RULE [o2DataLabelRefsTheory.unit_data_refs_ok_def]) >>
     simp[] >> strip_tac >>
     qpat_x_assum `"code_end" IN FDOM vs0.vs_labels` mp_tac >>
     asm_simp_tac (srw_ss()) [optionTheory.IS_SOME_EQ_NOT_NONE, finite_mapTheory.flookup_thm]) >>
  `!k. k < 37 ==> all_at (stage 0) form k = stage k /\
                    all_at (stage 0) form (SUC k) = stage (SUC k)` by
    (rpt strip_tac >> irule (ASSUME ``!p. p <= 60 ==> all_at (stage 0) form p = stage p``) >> decide_tac) >>
  `!p. p <= 60 ==> (stage p).ctx_entry = SOME name` by metis_tac[] >>
  qpat_assum `!p. p <= 60 ==> (stage p).ctx_entry = SOME name`
    (fn th => map_every (assume_tac o MATCH_MP th o DECIDE) [``0n <= 60``,``56n <= 60``]) >>
  qpat_assum `!p nm. p <= 60 /\ _ ==> _`
    (fn th => map_every (fn (p, bd, ent) =>
      strip_assume_tac (MP (Q.SPECL [p,`name`] th) (CONJ (DECIDE bd) (ASSUME ent))))
      [(`0`,``0n <= 60``,``(stage 0).ctx_entry = SOME name``),
       (`56`,``56n <= 60``,``(stage 56).ctx_entry = SOME name``)]) >>
  qabbrev_tac `fn = form 0 name` >> qabbrev_tac `fn' = form 56 name` >>
  mp_tac (Q.INST [`C` |-> `stage 0`, `form` |-> `form`, `names` |-> `names`,
      `sections` |-> `[<|ds_label := "code_end"; ds_items := []|>]`]
    o2GasChainTheory.o2_gas_chain_all_readings) >>
  impl_tac >-
    (simp_tac (srw_ss()) [] >> rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC) >>
     TRY (simp_tac (srw_ss()) [Abbr `form`] >>
          first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [Abbr `form`])) >>
     rpt gen_tac >> strip_tac >>
     TRY (`k <= 60n` by decide_tac) >> TRY (`p <= 60n` by decide_tac) >>
     TRY (`j <= 60n` by decide_tac) >>
     TRY (`k < 60n` by decide_tac) >>
     asm_simp_tac (srw_ss()) []
     >- (qexists_tac `walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy (SUC k) (DROP (SUC k) o2_fn_passes)` >> simp[])
     >- (qexists_tac `names` >> simp[])
     >- (qexists_tac `names` >> simp[])
     >- (qpat_assum `stage 0 = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
         irule o2StretchContextFitScratchTheory.ctx_labels_bound_stretch_ctx >>
         asm_simp_tac (srw_ss()) [] >>
         map_every mp_tac [ASSUME ``!p. p <= 60 ==> !L:string |-> bytes32.
              "code_end" IN FDOM L ==> ctx_labels_bound (stage p) L``,
            ASSUME ``p <= 60n``, ASSUME ``"code_end" IN FDOM (L:string |-> bytes32)``] >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[DECIDE ``56n <= 60``])
     >- (`name' = name` by
           (map_every mp_tac [ASSUME ``(stage 0).ctx_entry = SOME name``,
                              ASSUME ``(stage 0).ctx_entry = SOME name'``] >> simp[]) >>
         qexists_tac `lbl'` >> simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
           (ASSUME ``Abbrev (fn' = form 56 name)``))])) >>
  disch_tac >>
  qabbrev_tac `ss = ^source_start` >> qabbrev_tac `del = \e:string # num. ?p. MEM p [28; 33; 36; 45; 50; 55] /\
                  ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e` >>
  qabbrev_tac `ev0 = \fuel. ^(subst [source_start |-> ``ss:venom_state``] run_0)` >>
  `!fuel e. MEM e (ev0 fuel) ==> MEM (FST e) (ctx_fn_names (stage 0))` by
    (simp_tac (srw_ss()) [Abbr `ev0`] >> rpt gen_tac >> disch_tac >>
     mp_tac (cj 3 o2PrefixStageFoldTheory.o2_prefix_gas_event_origin) >>
     disch_then (qspecl_then [`fuel`,`stage 0`,`fn`,
       `ss with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`] mp_tac) >>
     impl_tac >-
       (qpat_assum `lookup_function name (stage 0).ctx_functions = SOME fn`
          (fn th => REWRITE_TAC [MATCH_MP ctxLookupAgreeHelpersTheory.lookup_function_selected_name th, th])) >>
     simp_tac (srw_ss()) [EVERY_MEM] >>
     disch_then (drule_then strip_assume_tac) >>
     simp_tac (srw_ss()) [ctx_fn_names_def, MEM_MAP] >>
     qexists_tac `g` >>
     qpat_assum `lookup_function (FST e) _ = SOME g` (fn th =>
       REWRITE_TAC [MATCH_MP ctxLookupAgreeHelpersTheory.lookup_function_selected_name th,
                    MATCH_MP lookup_function_MEM th])) >>
  `!fuel e. MEM e (ev0 fuel) ==> ((^deleted_to_55) e <=> del e)` by
    (rpt gen_tac >> disch_tac >>
     drule_then assume_tac (ASSUME ``!fuel:num. !e:string # num. MEM e (ev0 fuel) ==> MEM (FST e) (ctx_fn_names (stage 0))``) >>
     qpat_assum `!p g. p <= 60 /\ _ ==> lookup_function _ _ = _ /\ _`
       (fn th => map_every (assume_tac o cj 1 o SIMP_RULE (srw_ss())
         [ASSUME ``MEM (FST (e:string # num)) (ctx_fn_names (stage 0))``] o
         C Q.SPECL th o (fn k => [k,`FST (e:string # num)`])) [`28`,`33`,`36`,`45`,`50`,`55`]) >>
     simp[Abbr `del`, RIGHT_AND_OVER_OR, EXISTS_OR_THM]) >>
  `!ms. (!fuel. gas_event_pad ^deleted_to_55 (ev0 fuel) rs ms) ==>
    ctx_sim_fuel I D (stage 0) (stage 56) ss (vs0 with vs_gas_readings := ms) /\
    (!fuel u. run_context fuel (stage 0) ss = Abort Revert_abort u ==>
      ?u'. run_context fuel (stage 56) (vs0 with vs_gas_readings := ms) = Abort Revert_abort u' /\
           u'.vs_returndata = u.vs_returndata) /\
    (!fuel. ?fuel' extra. ^(run_56 ``fuel':num``) =
       FILTER (\e. ~(^deleted_to_55) e) (ev0 fuel) ++ extra)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!w. o1_run_state_ok w /\ _ ==> _` (qspec_then `vs0 with vs_gas_readings := ms` mp_tac) >>
     impl_tac >-
       (simp_tac (srw_ss()) [] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
        TRY (simp[] >> NO_TAC)
        >- (gen_tac >> disch_tac >> `k <= 60n` by decide_tac >>
            qpat_assum `!p. p <= 60 ==> all_at _ _ p = stage p` drule >>
            disch_then SUBST1_TAC >>
            qpat_assum `!p. p <= 60 ==> !L. _ ==> ctx_labels_bound _ _` (fn th =>
              ACCEPT_TAC (MP (SPEC ``vs0.vs_labels`` (MATCH_MP th (ASSUME ``k <= 60n``)))
                             (ASSUME ``"code_end" IN FDOM vs0.vs_labels``))))
        >- (qpat_assum `!p. p <= 60 ==> all_at _ _ p = stage p`
              (SUBST1_TAC o C MATCH_MP (DECIDE ``28n <= 60``)) >>
            first_assum ACCEPT_TAC)) >>
     disch_then (qspec_then `ss` mp_tac) >>
     impl_tac >-
       (simp_tac (srw_ss()) [MATCH_MP (ASSUME ``!p. p <= 60 ==> all_at (stage 0) form p = stage p``)
          (DECIDE ``0n <= 60``)] >>
        conj_tac >- simp[Abbr `ss`, fmp_variant_def, raw_variant_def, gas_variant_def,
                         venom_state_component_equality] >>
        rpt gen_tac >> strip_tac >> gvs[] >>
        qpat_assum `Abbrev (ev0 = _)` (fn th => PURE_REWRITE_TAC
          [GSYM (BETA_RULE (AP_THM (REWRITE_RULE [markerTheory.Abbrev_def] th) ``fuel:num``))]) >>
        `ss.vs_gas_readings = rs` by simp[Abbr `ss`] >> pop_assum SUBST1_TAC >>
        qpat_assum `!fuel. gas_event_pad _ (ev0 fuel) rs ms` (qspec_then `fuel:num` mp_tac) >>
        mp_tac (Q.INST [`d1` |-> `^deleted_to_55`,`d2` |-> `del`]
          (Q.SPECL [`ev0 (fuel:num)`,`rs`,`ms`] (INST_TYPE [``:'a`` |-> ``:string # num``]
              o2PrefixStageFoldTheory.gas_event_pad_cong))) >>
        qpat_assum `!fuel e. MEM e (ev0 fuel) ==> _` (qspec_then `fuel:num` assume_tac) >>
        asm_simp_tac (srw_ss()) [Abbr `del`] >> rpt strip_tac >> gvs[]) >>
     disch_then (qspec_then `D` mp_tac) >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
       qpat_assum `!p. p <= 60 ==> all_at _ _ p = stage p` (SUBST1_TAC o C MATCH_MP (DECIDE ``56n <= 60``)) >>
       first_assum (ACCEPT_TAC o cj 1 o SPEC ``ms:bytes32 list``)) >>
     qpat_assum `!p. p <= 60 ==> all_at _ _ p = stage p` (fn th =>
       disch_then (strip_assume_tac o REWRITE_RULE
         (map (MATCH_MP th o DECIDE) [``0n <= 60``,``56n <= 60``]))) >>
     asm_rewrite_tac[] >> gen_tac >>
     qpat_assum `!name fn fn' lbl lbl' fuel. _ ==> ?f ex. _` (qspecl_then [`name`,`fn`,`fn'`,`lbl`,`lbl'`,`fuel:num`] mp_tac) >>
     impl_tac >- simp[] >>
     `FILTER (\e. ~del e) (ev0 fuel) = FILTER (\e. ~(^deleted_to_55) e) (ev0 fuel)` by
       (simp_tac (srw_ss()) [FILTER_EQ] >>
        qpat_assum `!fuel e. MEM e (ev0 fuel) ==> (_ <=> del e)`
          (mp_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC `fuel:num`) >> POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
     Q.UNABBREV_TAC `ev0` >> Q.UNABBREV_TAC `del` >> BETA_TAC >>
     qpat_assum `FILTER _ _ = FILTER _ _` (fn th => PURE_REWRITE_TAC [BETA_RULE th]) >> qpat_assum `vs0 = _` (fn th => simp_tac (srw_ss()) [th])) >>
  qexistsl [`name`,`fn`,`lbl`,`fn'`,`lbl'`] >>
  simp_tac bool_ss (map ASSUME (strip_conj ``^tied_entry_pair``)) >>
  Q.UNABBREV_TAC `ev0` >> Q.UNABBREV_TAC `ss` >>
  qpat_assum `!ms. _ ==> ctx_sim_fuel _ _ _ _ _ _ /\ _` (mp_tac o BETA_RULE) >>
  simp_tac (srw_ss()) [AC CONJ_ASSOC CONJ_COMM]
QED

Triviality tied_readings_stage56_sim:
  ^(gen_all ``^tied_chain_hyps /\ ^tied_entry_pair /\ ^tied_mid_pad ==>
    ^tied_chain_sim``)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (PART_MATCH (fst o dest_imp) tied_readings_stage56_chain tied_chain_hyps) >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  qpat_assum `!ms. _ ==> ctx_sim_fuel _ _ _ _ _ _ /\ _` (qspec_then `ms` mp_tac) >>
  gvs[]
QED

Triviality tied_readings_stage56_revert:
  ^(gen_all ``^tied_chain_hyps /\ ^tied_entry_pair /\ ^tied_mid_pad ==>
    ^tied_chain_revert``)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (PART_MATCH (fst o dest_imp) tied_readings_stage56_chain tied_chain_hyps) >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  qpat_assum `!ms. _ ==> ctx_sim_fuel _ _ _ _ _ _ /\ _` (qspec_then `ms` mp_tac) >>
  gvs[]
QED

Triviality tied_readings_stage56_event_prefix:
  ^(gen_all ``^tied_chain_hyps /\ ^tied_entry_pair ==>
    !ms. ^tied_mid_pad ==> ^tied_chain_events``)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (PART_MATCH (fst o dest_imp) tied_readings_stage56_chain tied_chain_hyps) >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >> gen_tac >> disch_tac >>
  qpat_assum `!ms. _ ==> ctx_sim_fuel _ _ _ _ _ _ /\ _` (qspec_then `ms` mp_tac) >>
  gvs[]
QED

val tied_all_pad = ``
  !fuel name fn lbl.
    (stage 0).ctx_entry = SOME name /\
    lookup_function name (stage 0).ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl ==>
    gas_event_pad ^deleted ^run_0 rs rds``;

val tied_replay_start = ``vs0 with vs_gas_readings := rds``;

Triviality tied_readings_late_rows:
  ^(gen_all ``^stages ==> !p. p <= 60 ==>
    o1_ctx_shape_at ShapeO2 (stage p) /\
    EVERY (o2_fn_row_no_djmp p) (stage p).ctx_functions``)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?pre supply. _` (qx_choose_then `pre` (qx_choose_then `supply` strip_assume_tac)) >>
  rpt strip_tac >> qpat_assum `!k. k <= LENGTH o2_fn_passes ==> _`
    (mp_tac o Q.SPEC `p:num`) >>
  simp[o2_fn_passes_def]
QED

Triviality tied_readings_entry_ready:
  ^(gen_all ``^premises /\ ~vs0.vs_call_ctx.cc_static ==> o1_run_state_ok vs0``)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `code_layout_valid vs0` by
    (qpat_assum `vs0 = _ with vs_labels := _` SUBST1_TAC >>
     irule o2DriverOwedRowsTheory.o2_call_entry_code_layout_valid_mods >>
     metis_tac[o2DriverOwedRowsTheory.lo_reloc_code_end]) >>
  simp[o1_run_state_ok_def, entry_venom_state_def, init_venom_state_def,
       o1_initial_state_ok_def]
QED

Triviality tied_readings_to_stage58:
  ^(gen_all ``^tied_chain_hyps /\ ^tied_all_pad ==>
  ctx_sim_fuel I D (stage 0) (stage 58) (^source_start) (^tied_replay_start) /\
  !fuel u. run_context fuel (stage 0) (^source_start) = Abort Revert_abort u ==>
    ?u'. run_context fuel (stage 58) (^tied_replay_start) = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata``)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (PART_MATCH (fst o dest_imp) tied_readings_stage56_chain tied_chain_hyps) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `name` (qx_choose_then `fn` (qx_choose_then `lbl`
    (qx_choose_then `fn'` (qx_choose_then `lbl'` strip_assume_tac))))) >>
  mp_tac (PART_MATCH (fst o dest_imp) tied_readings_stage56_event_prefix
    ``^tied_chain_hyps /\ ^tied_entry_pair``) >>
  impl_tac >- asm_rewrite_tac[] >> disch_tac >>
  `!fuel. gas_event_pad ^deleted ^run_0 rs rds` by
    (gen_tac >> qpat_assum `!fuel name fn lbl. _ ==> gas_event_pad _ _ rs rds`
       (qspecl_then [`fuel`,`name`,`fn`,`lbl`] irule) >> simp[]) >>
  mp_tac (SPEC_ALL o2_pad_split_at_56) >>
  impl_tac >- (pure_asm_rewrite_tac[] >> simp_tac bool_ss []) >>
  disch_then (qx_choose_then `ms` strip_assume_tac) >>
  mp_tac (PART_MATCH (fst o dest_imp) tied_readings_stage56_sim
    ``^tied_chain_hyps /\ ^tied_entry_pair /\ ^tied_mid_pad``) >>
  mp_tac (PART_MATCH (fst o dest_imp) tied_readings_stage56_revert
    ``^tied_chain_hyps /\ ^tied_entry_pair /\ ^tied_mid_pad``) >>
  asm_rewrite_tac[] >> ntac 2 disch_tac >>
  mp_tac (PART_MATCH (fst o dest_imp) tied_readings_late_rows stages) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (fn th => map_every (strip_assume_tac o SIMP_RULE (srw_ss()) [] o C Q.SPEC th)
    [`56`,`57`]) >>
  qpat_assum `!k. k < 60 ==> ctx_pass_stage _ _ _ _ _`
    (fn th => map_every (assume_tac o SIMP_RULE (srw_ss()) [o2_fn_passes_def] o C Q.SPEC th)
       [`56`,`57`]) >>
  mp_tac (PART_MATCH (fst o dest_imp) tied_readings_entry_ready
    ``^premises /\ ~vs0.vs_call_ctx.cc_static``) >>
  impl_tac >- asm_rewrite_tac[] >> disch_tac >>
  qabbrev_tac `w = vs0 with vs_gas_readings := ms` >>
  qabbrev_tac `v = ^tied_replay_start` >>
  `gas_variant w vs0 /\ gas_variant v vs0 /\ gas_variant w v` by
    simp[gas_variant_def, venom_state_component_equality, Abbr `w`, Abbr `v`] >>
  `o1_run_state_ok w /\ o1_run_state_ok v` by
    metis_tac[gas_variant_run_state_ok] >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) (stage 57).ctx_functions)` by
    fs[o1_ctx_shape_at_def, venomWfTheory.ctx_wf_def, venomWfTheory.ctx_distinct_fn_names_def,
       ctx_fn_names_def] >>
  qpat_assum `ctx_pass_stage _ (CFP_Simple VP_RemoveUnusedVariables) _ _ _`
    (fn th => mp_tac (MATCH_MP (ONCE_REWRITE_RULE [GSYM AND_IMP_INTRO]
      (Q.INST [`vs` |-> `w`, `w` |-> `v`, `D` |-> `D`] o2TailStagesScratchTheory.ru_tail_stage)) th)) >>
  impl_tac >-
    (asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
     gvs[Abbr `w`, Abbr `v`] >>
     qpat_assum `!fuel. gas_event_pad _ _ ms rds` (qspec_then `fuel` mp_tac) >>
     simp_tac pure_ss [MATCH_MP o1ScheduleDecompHelpersTheory.lookup_function_member_iff
       (ASSUME ``ALL_DISTINCT (MAP (\f. f.fn_name) (stage 57).ctx_functions)``),
       IMP_DISJ_THM, DE_MORGAN_THM, AC DISJ_ASSOC DISJ_COMM] >> simp_tac bool_ss []) >>
  strip_tac >>
  qpat_assum `ctx_pass_stage _ (CFP_Simple VP_SingleUseExpansion) _ _ _`
    (fn th => mp_tac (MATCH_MP (ONCE_REWRITE_RULE [GSYM AND_IMP_INTRO]
      (Q.INST [`vs` |-> `v`, `D` |-> `D`] o2TailStagesScratchTheory.sue_tail_stage)) th)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  conj_tac
  >- (`ctx_sim_fuel I D (stage 0) (stage 57) (^source_start) v` by
        (`ctx_sim_fuel (I o I) D (stage 0) (stage 57) (^source_start) v`
         suffices_by simp[combinTheory.I_o_ID] >>
         irule ctx_sim_fuel_trans >> simp_tac bool_ss [ASSUME ``dead_wf D``] >> qexistsl [`stage 56`,`w`] >> simp[Abbr `w`]) >>
      `ctx_sim_fuel (I o I) D (stage 0) (stage 58) (^source_start) v`
      suffices_by simp[combinTheory.I_o_ID, Abbr `v`] >>
      irule ctx_sim_fuel_trans >> simp_tac bool_ss [ASSUME ``dead_wf D``] >> qexistsl [`stage 57`,`v`] >> asm_rewrite_tac[]) >>
  rpt strip_tac >> qpat_assum `vs0 = _` SUBST_ALL_TAC >> fs[Abbr `w`, Abbr `v`] >>
  map_every (fn k => qpat_assum `!fuel u. run_context fuel (stage ^k) _ = Abort Revert_abort u ==> _`
    (drule_then strip_assume_tac)) [``0n``,``56n``,``57n``] >>
  simp[]
QED

val tied_replay_filled = fst (dest_disj replay_result);

Triviality tied_readings_filled_exit:
  ^(gen_all ``^stages /\ ^tied_replay_filled /\ dead_wf D /\ o1_run_state_ok vs0 /\
    (ctx_labels_bound (stage 58) vs0.vs_labels) ==>
    ctx_sim_fuel (cfg_norm_fuel (stage 60)) D (stage 58) (stage 60)
      (^tied_replay_start) vs0 /\
    !fuel u. run_context fuel (stage 58) (^tied_replay_start) = Abort Revert_abort u ==>
      ?f t. run_context f (stage 60) vs0 = Abort Revert_abort t /\
            t.vs_returndata = u.vs_returndata``)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (PART_MATCH (fst o dest_imp) tied_readings_late_rows stages) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (fn th => map_every (strip_assume_tac o SIMP_RULE (srw_ss()) [] o C Q.SPEC th)
    [`58`,`59`]) >>
  qpat_assum `!k. k < 60 ==> ctx_pass_stage _ _ _ _ _`
    (fn th => map_every (assume_tac o SIMP_RULE (srw_ss()) [o2_fn_passes_def] o C Q.SPEC th)
       [`58`,`59`]) >>
  qpat_x_assum `?orc. _` (qx_choose_then `orc` strip_assume_tac) >>
  drule dftContractGasTheory.ctx_pass_stage_dft >> strip_tac >>
  `LIST_REL dft_fallible_order_kept (stage 58).ctx_functions (stage 59).ctx_functions` by
    (fs[LIST_REL_EL_EQN, o1_ctx_shape_at_def, EVERY_EL, o1_fn_shape_at_def,
        o2_fn_row_no_djmp_def, o2_fn_row_def] >>
     rpt strip_tac >> gvs[] >> irule dftAbortOrderTheory.dft_fn_fallible_order_kept >> metis_tac[]) >>
  `LIST_REL dft_fn_rel (stage 58).ctx_functions (stage 59).ctx_functions` by
    (irule (Q.INST [`shape` |-> `ShapeO2`] dftContractGasTheory.dft_fn_rel_stage) >>
     fs[EVERY_MEM, o2_fn_row_no_djmp_def, o2_fn_row_def] >> metis_tac[]) >>
  fs[o1_run_state_ok_def] >>
  mp_tac (Q.INST [`C` |-> `stage 58`, `C'` |-> `stage 59`, `vs'` |-> `vs0`,
    `orc` |-> `orc`, `rds` |-> `rds`, `D` |-> `D`, `shape` |-> `ShapeO2`]
    dftWaveStaticGasContractTheory.dft_replay_gas_wave_effects_at) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `EVERY wf_ssa (stage 59).ctx_functions /\
    EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn)) (stage 59).ctx_functions` by
    (fs[o2_fn_row_no_djmp_def, o2_fn_row_def, EVERY_MEM] >> metis_tac[]) >>
  fs[o1_initial_state_ok_def] >>
  conj_tac
  >- (`ctx_sim_fuel (cfg_norm_fuel (stage 60)) D (stage 59) (stage 60) vs0 vs0` by
        (simp_tac bool_ss [ctx_sim_fuel_def] >> rpt strip_tac >>
         irule (Q.INST [`shape` |-> `ShapeO2`] o1ContractCfgNormTheory.cfg_norm_stage_run_fuel_at) >>
         simp[] >> qpat_assum `ctx_pass_stage _ (CFP_Simple VP_CFGNormalization) _ _ _` mp_tac >>
         qpat_assum `stage 60 = _` (fn th => PURE_REWRITE_TAC [th]) >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
      `ctx_sim_fuel (cfg_norm_fuel (stage 60) o I) D (stage 58) (stage 60) (^tied_replay_start) vs0`
        suffices_by simp[combinTheory.I_o_ID] >>
      irule ctx_sim_fuel_trans >> simp_tac bool_ss [ASSUME ``dead_wf D``] >>
      qexistsl [`stage 59`,`vs0`] >> asm_rewrite_tac[]) >>
  rpt strip_tac >>
  `dead_result_rel D (Abort Revert_abort u) (run_context fuel (stage 59) vs0)` by
    (qpat_assum `ctx_sim_fuel I D (stage 58) _ _ _`
       (mp_tac o Q.SPEC `fuel` o REWRITE_RULE [ctx_sim_fuel_def]) >>
     simp[passSimulationDefsTheory.terminates_def]) >>
  Cases_on `run_context fuel (stage 59) vs0` >> fs[ptrDisciplineTheory.dead_result_rel_def] >>
  qpat_x_assum `_ = Revert_abort` SUBST_ALL_TAC >>
  rename1 `run_context fuel (stage 59) vs0 = Abort Revert_abort mid` >>
  qpat_assum `!fuel fuel' post tpost. _ ==> _`
    (qspecl_then [`fuel`,`fuel`,`u`,`mid`] (mp_tac o BETA_RULE)) >>
  impl_tac >- asm_rewrite_tac[] >> disch_tac >>
  qpat_assum `ctx_pass_stage _ (CFP_Simple VP_CFGNormalization) _ _ _`
    (fn th => mp_tac (MATCH_MP (ONCE_REWRITE_RULE [GSYM AND_IMP_INTRO]
      (Q.INST [`vs` |-> `vs0`, `fuel` |-> `fuel`, `s` |-> `mid`, `shape` |-> `ShapeO2`]
        o1ContractCfgNormTheory.cfg_norm_stage_revert_payload_at)) th)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qexistsl [`cfg_norm_fuel (stage 60) fuel`,`t`] >> gvs[]
QED

(* The walk at a call that is not static, with the source's readings rs tied to
   the readings rds at 58: rds is rs without the deleted events' readings.  The
   replay is asked only where the run at 58 ends.  Either the unit is simulated
   with its revert bytes, or replay_trace holds and every run of the source that
   ends is an exceptional halt. *)
Theorem o2_walk_tied_readings_sim:
  ^(gen_all ``
  ^premises /\ ^stages /\ ~vs0.vs_call_ctx.cc_static /\ dead_wf D /\
  ^chain_rows /\
  ctx_sim D unit.cu_context (stage 0) (^source_start) (^source_start) /\
  (!fuel post.
     run_context fuel unit.cu_context (^source_start) =
       Abort Revert_abort post ==>
     ?fuel' tpost.
       run_context fuel' (stage 0) (^source_start) =
         Abort Revert_abort tpost /\
       tpost.vs_returndata = post.vs_returndata) /\
  (!fuel name fn lbl.
     (stage 0).ctx_entry = SOME name /\
     lookup_function name (stage 0).ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl ==>
     gas_event_pad ^deleted
       ^(events ``fuel:num`` ``(stage:num -> venom_context) 0`` ``fn:ir_function``
           source_start ``lbl:string``) rs rds) /\
  ((?fr. terminates (run_context fr (stage 58) (vs0 with vs_gas_readings := rds))) ==>
   ^replay_result) ==>
  (ctx_sim D unit.cu_context out.po_unit.cu_context (^source_start) vs0 /\
   !fuel fuel' post tpost.
     run_context fuel unit.cu_context (^source_start) = Abort Revert_abort post /\
     run_context fuel' out.po_unit.cu_context vs0 = Abort Revert_abort tpost ==>
     tpost.vs_returndata = post.vs_returndata) \/
  (^replay_trace /\
   !n. terminates (run_context n unit.cu_context (^source_start)) ==>
       ?u. run_context n unit.cu_context (^source_start) = Abort ExHalt_abort u)``)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (PART_MATCH (fst o dest_imp) tied_readings_to_stage58
    ``^tied_chain_hyps /\ ^tied_all_pad``) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `ss = ^source_start` >>
  qabbrev_tac `v = ^tied_replay_start` >>
  `ctx_sim D unit.cu_context (stage 58) ss v` by
    (irule o1PipelineComposeTheory.ctx_sim_trans >>
     simp_tac bool_ss [ASSUME ``dead_wf D``] >> qexistsl [`stage 0`,`ss`] >>
     asm_rewrite_tac[] >> irule ctx_sim_fuel_imp_ctx_sim >> qexists_tac `I` >>
     first_assum ACCEPT_TAC) >>
  Cases_on `?fr. terminates (run_context fr (stage 58) v)`
  >- (qpat_x_assum `_ ==> (_ \/ _)`
        (drule_then (DISJ_CASES_THEN2 assume_tac (map_every assume_tac o CONJUNCTS)))
      >- (disj1_tac >>
          qpat_assum `stage 60 = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
          mp_tac (PART_MATCH (fst o dest_imp) tied_readings_entry_ready
            ``^premises /\ ~vs0.vs_call_ctx.cc_static``) >>
          impl_tac >- asm_rewrite_tac[] >> disch_tac >>
          `ctx_labels_bound (stage 58) vs0.vs_labels` by
            (qpat_assum `?pre supply. _` (qx_choose_then `pre` (qx_choose_then `sp` strip_assume_tac)) >>
             qpat_assum `!p. p <= LENGTH o2_fn_passes ==> _`
               (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_passes_def] o Q.SPEC `58`) >>
             `pre.cu_data_segment = []` by
               (`unit.cu_data_segment = []` by
                  drule_then ACCEPT_TAC linkedOutputLayoutTheory.lower_vyper_runtime_unit_data_empty_mods >>
                qspecl_then [`o2_pipeline_spec.ps_pre_walk_stages`,`unit`,`init_ir_supply unit`,
                  `pre`,`sp`] mp_tac o1SymStaticDataTheory.run_pipeline_stages_bytes_only >> simp[]) >>
             W (fn (_,g) => mp_tac (Q.INST [
               `u` |-> `prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)`,
               `rl` |-> `FLAT (GENLIST (FLAT o relss) 58)`]
               (PART_MATCH (snd o dest_imp) o2StretchStageProducersTheory.o2_stage_labels_bound g))) >>
             qpat_assum `o1_run_state_ok vs0` (mp_tac o REWRITE_RULE [o1_run_state_ok_def]) >>
             simp[lowerDloadDefsTheory.code_layout_valid_def, finite_mapTheory.flookup_thm,
                  fcgPruningTheory.prune_unit_fcg_unreachable_fields]) >>
          mp_tac (PART_MATCH (fst o dest_imp) tied_readings_filled_exit
            ``^stages /\ ^tied_replay_filled /\ dead_wf D /\ o1_run_state_ok vs0 /\
               ctx_labels_bound (stage 58) vs0.vs_labels``) >>
          impl_tac >- (asm_rewrite_tac[] >>
            qpat_assum `?orc. (!fuel. gas_res_rel _ (ev_context orc fuel (stage 58) _)) /\ _` mp_tac >>
            simp_tac bool_ss [Abbr `v`, ASSUME ``stage 60 = out.po_unit.cu_context``,
              ASSUME ``vs0 = entry_venom_state prog' cplan es with vs_labels := n2w o_f lo_reloc prog prog'``, venom_state_fupdcanon]) >>
          simp_tac bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (v = ^tied_replay_start)``))] >>
          strip_tac >> conj_tac
          >- (irule o1PipelineComposeTheory.ctx_sim_trans >>
              simp_tac bool_ss [ASSUME ``dead_wf D``] >> qexistsl [`stage 58`,`v`] >>
              conj_tac >- first_assum ACCEPT_TAC >> irule ctx_sim_fuel_imp_ctx_sim >>
              qexists_tac `cfg_norm_fuel (stage 60)` >> first_assum ACCEPT_TAC) >>
          rpt strip_tac >>
          qpat_assum `!fuel post. run_context fuel unit.cu_context ss = Abort Revert_abort post ==> _`
            (drule_then strip_assume_tac) >>
          map_every (fn k => qpat_assum `!fuel u. run_context fuel (stage ^k) _ = Abort Revert_abort u ==> _`
            (drule_then strip_assume_tac)) [``0n``,``58n``] >>
          metis_tac[o1PassLiftTheory.run_context_revert_unique])
      >> disj2_tac >> conj_tac >- first_assum ACCEPT_TAC >> gen_tac >> disch_tac >>
      qpat_assum `ctx_sim D unit.cu_context (stage 58) ss v`
        (drule_then strip_assume_tac o REWRITE_RULE [ctx_sim_def]) >>
      drule_then strip_assume_tac dead_result_rel_terminates >>
      qpat_assum `!fuel. terminates (run_context fuel (stage 58) v) ==> _`
        (drule_then strip_assume_tac) >>
      Cases_on `run_context n unit.cu_context ss` >> gvs[ptrDisciplineTheory.dead_result_rel_def] >>
      rename1 `a <> Revert_abort` >> Cases_on `a` >> gvs[]) >>
  `!fuel. ~terminates (run_context fuel unit.cu_context ss)` by
    (qpat_assum `ctx_sim D unit.cu_context (stage 58) ss v`
       (mp_tac o REWRITE_RULE [ctx_sim_def]) >>
     metis_tac[dead_result_rel_terminates]) >>
  disj1_tac >> simp[ctx_sim_def] >> rpt strip_tac >>
  qpat_x_assum `!fuel. ~terminates (run_context fuel unit.cu_context ss)` (qspec_then `fuel` mp_tac) >>
  simp[passSimulationDefsTheory.terminates_def]
QED
