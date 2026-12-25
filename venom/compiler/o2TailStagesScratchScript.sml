(*
 * Scratch, statements only: the run stages outside the walk's fold.  The
 * first SimplifyCFG and the prune before position 1, and positions 57 and 58
 * after FmpPrune.  Positions 59 and 60 are one text, o2_dft_cfg_norm_exit
 * (o2CodeEndTransport).  o2_tail_fold joins the four passes 56 to 59.
 * Every Theorem is a statement (`cheat`), not a result.
 *
 * The output row of 57 and 58 is o1_lowered_inv, which the O2 driver
 * statement concludes at the final context.  Each stage carries it from its
 * own input; o2_lowered_inv_56 (o2LoweredRowScratch) states it at form 56,
 * under the spill-gap condition.
 *)
Theory o2TailStagesScratch
Ancestors
  o2FnRowCheck o2MiddleStretchDefs o2PassContract o1PassContract o2DataLayout o2DataLabelRefs
  functionInlinerContract unitTransformDefs unitShapeDefs ptrDiscipline
  fcgDefs cfgNormDefs gasEventPadding gasEvents venomPassSchedule
  venomPipelineRunner venomExecSemantics compileUnit irSupply o1ContractCfgNorm
  venomWf venomInst venomState stackPlanGen list
  o2CodeEndTransport o2PrefixStageFold unitMemInv staticAbortDefs dftRunRel contextRawReachable
  requestCutTraceRoute[qualified,ignore_grammar]

fun entry vs lbl =
  ``^vs with <|vs_prev_bb := NONE; vs_current_bb := ^lbl; vs_inst_idx := 0|>``;

(* A revert of C from vs is a revert of C' from w at fuel f, with the same
   payload. *)
fun revert_in f C C' w = ``
  !fuel u. run_context fuel ^C vs = Abort Revert_abort u ==>
    ?u'. run_context (^f fuel) ^C' ^w = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata``;

(* For every fuel, the entry events of C' from w extend those of C from vs
   with the deleted ones taken out. *)
fun prefix_in del C C' w = ``
  !name fn fn' lbl lbl' fuel.
    ^C.ctx_entry = SOME name /\
    lookup_function name ^C.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\
    lookup_function name ^C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl' ==>
    ?fuel' extra.
      gas_events_blocks fuel' ^C' fn' ^(entry w ``lbl':string``) =
      FILTER (\e. ~^del e)
        (gas_events_blocks fuel ^C fn ^(entry ``vs:venom_state`` ``lbl:string``)) ++
      extra``;

(* ===== Before the walk ===== *)

(* The first SimplifyCFG, on the lowered unit.  Its input is O1-shaped, not
   assumed O2-shaped: o1_source_unit_ok (the lowering's landed shape facts)
   gives o1_ctx_shape.  No PHI and definite assignment: o2_lowered_src_code.
   Reads simplify_cfg_stage_sim_fuel, simplify_cfg_stage_revert_payload,
   simplify_cfg_stage_gas_prefix and simplify_cfg_stage_pre_walk, all landed. *)
Theorem pre_walk_scfg_stage:
  run_pipeline_stage rpolicy (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit s = SOME (unit', s') /\
  unit.cu_context = C /\ unit'.cu_context = C' /\
  o1_ctx_shape C /\ ALL_DISTINCT (unit_label_namespace unit) /\
  ir_supply_inst_ok s /\
  EVERY (\fn. fn_defs_reach_uses fn /\
              EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs ==>
  ctx_sim_fuel I D C C' vs vs /\
  ^(revert_in ``I:num -> num`` ``C:venom_context`` ``C':venom_context`` ``vs:venom_state``) /\
  ^(prefix_in ``(\e:string # num. F)`` ``C:venom_context`` ``C':venom_context`` ``vs:venom_state``) /\
  (o1_src_inv D C vs ==> o1_walk_src_inv D C' vs)
Proof
  cheat
QED

(* The prune, on the inliner's output.  The two well-formedness facts are
   asked of the reachable part only: a function left dead by the inliner can
   call a removed one.  Supplier: o2_inliner_output_reachable_wf.  The source
   invariant's carry is o1_src_inv_prune_wf. *)
Theorem pre_walk_prune_stage:
  C' = (prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context)).cu_context /\
  unit.cu_context = C /\
  ctx_wf (reachable_ctx C) /\ wf_invoke_targets (reachable_ctx C) ==>
  (!fuel vs. run_context fuel C' vs = run_context fuel C vs) /\
  !name fn lbl fuel vs.
    C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl ==>
    C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME fn /\
    gas_events_blocks fuel C' fn ^(entry ``vs:venom_state`` ``lbl:string``) =
    gas_events_blocks fuel C fn ^(entry ``vs:venom_state`` ``lbl:string``)
Proof
  cheat
QED

(* ===== After FmpPrune ===== *)

(* A GAS event of C whose instruction C' no longer has. *)
val removed = ``\e. ~?fn i. MEM fn C'.ctx_functions /\ fn.fn_name = FST e /\
                            MEM i (fn_insts fn) /\ i.inst_id = SND e``;

(* Position 57, input row 56, with no DJMP, as o2_dft_cfg_norm_exit asks at 58
   and 59.  Giver at 56 and at 57: o2_walk_stages_idle_fwd (o2IdleFwdDriver),
   whose row conjunct is o2_fn_row_no_djmp k at every k up to the last.  RemoveUnused deletes GAS instructions, so C'
   runs from w, whose readings are vs's with the deleted ones taken out.
   Reads ru_keep_sim_padding and ru_keep_event_prefix, landed at this shape
   for the variant that keeps ALLOCA; row 56 has none.  The memory row asks
   the labels bound: an unbound label in a deleted instruction stops only
   C's run, and C' then visits what C does not. *)
Theorem ru_tail_stage:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_no_djmp 56) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ gas_variant vs w /\
  (!name fn lbl fuel.
     C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl ==>
     gas_event_pad ^removed
       (gas_events_blocks fuel C fn ^(entry ``vs:venom_state`` ``lbl:string``))
       vs.vs_gas_readings w.vs_gas_readings) ==>
  ctx_sim_fuel I D C C' vs w /\
  ^(revert_in ``I:num -> num`` ``C:venom_context`` ``C':venom_context`` ``w:venom_state``) /\
  ^(prefix_in removed ``C:venom_context`` ``C':venom_context`` ``w:venom_state``) /\
  (ctx_labels_bound C vs.vs_labels /\ o1_lowered_inv C vs ==> o1_lowered_inv C' w)
Proof
  cheat
QED

(* Position 58, input row 57, no DJMP as at 56.  The O1 stage's facts at the O2 shape. *)
Theorem sue_tail_stage:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_no_djmp 57) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs ==>
  ctx_sim_fuel I D C C' vs vs /\
  ^(revert_in ``I:num -> num`` ``C:venom_context`` ``C':venom_context`` ``vs:venom_state``) /\
  ^(prefix_in ``(\e:string # num. F)`` ``C:venom_context`` ``C':venom_context`` ``vs:venom_state``) /\
  (o1_lowered_inv C vs ==> o1_lowered_inv C' vs)
Proof
  cheat
QED

(* The static end across position 60's step, no premise beyond it: every
   fn_eom by cfg_norm_function_supply_metadata, the reserved list by
   cfg_norm_stage_step_def, joined by collect_fn_eoms_rel. *)
Theorem cfg_norm_stage_step_max_live_eom:
  cfg_norm_stage_step unit relss ctx ==>
  max_live_eom ctx = max_live_eom unit.cu_context
Proof
  cheat
QED

(* ===== The tail in one ===== *)

(* What cfg_norm_create_exempt_join concludes, at the walk's output: the static
   arm and the trace arm, for a CREATE of too large a size reached at DFT's
   input on some readings. *)
val (static_arm, trace_arm) =
  requestCutTraceRouteTheory.cfg_norm_create_exempt_join
  |> concl |> strip_forall |> snd |> dest_imp |> snd
  |> subst [``C9:venom_context`` |-> ``stage (LENGTH o2_fn_passes) : venom_context``,
            ``X:bool`` |->
            ``?gs f j u.
                raw_reachable (vs_out with vs_gas_readings := gs)
                  (stage (LENGTH o2_fn_passes - 2)) f j u /\
                MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u``]
  |> dest_disj;

(* The passes 56 to 59, from the form 56 at w to the output at vs_out.  w is
   vs_out with other readings: DFT's rds, padded at the GAS instructions the
   RemoveUnused at 56 deletes.
   Citer: o2_run_venom_pipeline_correct_idle_fwd_full (o2IdleFwdDriver), at a
   non-static entry.  o2_gas_chain at this w gives the runs up to 56,
   o2_lowered_inv_56 the row at 56, and the three arms are the driver's.
   Reads ru_tail_stage, sue_tail_stage, o2_dft_cfg_norm_exit,
   o2_cfg_norm_create_exempt_join and, for the first two arms across
   CFGNormalization, o2_cfg_norm_function_supply_facts.
   Givers: the steps, shapes and rows are o2_walk_stages_idle_fwd's, the
   labels o2_stage_labels_bound's.  No clause speaks of the label pointer
   bound: that has its own route, o2_code_end_offset_ok_walk. *)
Theorem o2_tail_fold:
  (!k. 56 <= k /\ k < LENGTH o2_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o2_fn_passes)
         (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
            (DROP (SUC k) o2_fn_passes)) (stage k) (stage (SUC k))) /\
  (!k. 56 <= k /\ k <= LENGTH o2_fn_passes ==>
       o1_ctx_shape_at ShapeO2 (stage k) /\
       EVERY (o2_fn_row_no_djmp k) (stage k).ctx_functions) /\
  ctx_labels_bound (stage 56) vs_out.vs_labels /\
  ctx_labels_bound (stage 58) vs_out.vs_labels /\
  o1_run_state_ok vs_out ==>
  max_live_eom (stage 56) = max_live_eom (stage (LENGTH o2_fn_passes)) /\
  ?w. gas_variant w vs_out /\
    !D. dead_wf D ==>
      ctx_sim_fuel (cfg_norm_fuel (stage (LENGTH o2_fn_passes))) D
        (stage 56) (stage (LENGTH o2_fn_passes)) w vs_out /\
      (!fuel u.
         run_context fuel (stage 56) w = Abort Revert_abort u ==>
         ?u'. run_context (cfg_norm_fuel (stage (LENGTH o2_fn_passes)) fuel)
                (stage (LENGTH o2_fn_passes)) vs_out = Abort Revert_abort u' /\
              u'.vs_returndata = u.vs_returndata) /\
      (o1_lowered_inv (stage 56) w ==>
       o1_lowered_inv (stage (LENGTH o2_fn_passes)) vs_out \/
       (^static_arm \/ ^trace_arm) /\
       !fuel. terminates (run_context fuel (stage 56) w) ==>
              ?u. run_context fuel (stage 56) w = Abort ExHalt_abort u)
Proof
  cheat
QED
