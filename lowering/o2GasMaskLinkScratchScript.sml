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

(* The premise at the walk follows from two statements:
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
  qpat_x_assum `!raw tail j fuel name fn lbl. _ ==> TAKE j _ <<= tev`
    (qspecl_then [`raw`, `pad_tail`, `kc`, `targetfuel`, `name`,
                  `targetfn`, `targetlbl`] mp_tac) >>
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

(* Step 2: the call's readings, as one kept list for every filling, are the
   source's msg.gas readings.  srcs are the walk's first events, one for each
   mark, and origin names each one's source event; those that no RemoveUnused
   deletes are tev's first, and their readings are raw's first. *)
Theorem o2_call_gas_mask_source:
  ^(gen_all ``
  ^retaint_premises ==>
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
