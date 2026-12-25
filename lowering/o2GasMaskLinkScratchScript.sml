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

(* The final unit's joint trace up to its stop, for every length asked, as
   o2_joint_trace_before_revert_forward concludes it, without the reading
   count. *)
val before_stop =
  let
    val (vars, body) = strip_exists (snd (dest_imp (snd (strip_forall
      (concl o2GasProducerScratchTheory.o2_joint_trace_before_revert_forward)))))
    val conjs = strip_conj body
  in ``!m. ^(list_mk_exists (vars, list_mk_conj (List.take (conjs, length conjs - 1))))`` end;

(* The code's side.  The run of the code is one, so tev and slots are chosen
   before the readings; a slot is NONE where the code no longer reads the gas.
   tail is what the run at 58 would read after tev's events, and j <= LENGTH
   tev is concluded, not asked.  The two facts at 58 are asked before the j-th
   reading only, as the producer concludes them; the second only for the
   optimized program.  ~in_revert_forward is asked once, on the final unit's
   joint trace at the indices before its stop, as
   normal_frame_symbolic_trace_prefix_own_bounded_at (fnFrameSymbolicPrefix)
   asks it.  O1's focus_walk_stopped_selection_own fixes the same two lists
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
