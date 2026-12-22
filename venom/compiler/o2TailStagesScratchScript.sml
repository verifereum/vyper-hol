(*
 * Scratch, statements only: the run stages outside the walk's fold.  The
 * first SimplifyCFG and the prune before position 1, and positions 57, 58
 * and 60 after FmpPrune.  Position 59 (DFT) is not stated.  Every Theorem is
 * a statement (`cheat`), not a result.
 *
 * The output row of 57, 58 and 60 is o1_lowered_inv, which the O2 driver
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

(* Position 57, input row 56.  RemoveUnused deletes GAS instructions, so C'
   runs from w, whose readings are vs's with the deleted ones taken out.
   Reads ru_keep_sim_padding and ru_keep_event_prefix, landed at this shape
   for the variant that keeps ALLOCA; row 56 has none.  The memory row asks
   the labels bound: an unbound label in a deleted instruction stops only
   C's run, and C' then visits what C does not. *)
Theorem ru_tail_stage:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row 56) C.ctx_functions /\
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

(* Position 58, input row 57.  The O1 stage's facts at the O2 shape. *)
Theorem sue_tail_stage:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row 57) C.ctx_functions /\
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

(* Position 60, input row 59.  A split edge renames the jump-table label it
   cuts, so C' runs from w, vs with its labels renamed
   (cfg_norm_djmp_split_correct gives vs from w).  Reads
   ctx_relabel_bisim_ctx_sim_fuel, landed. *)
Theorem cfg_norm_tail_stage:
  cfg_norm_stage_step unit relss C' /\ unit.cu_context = C /\
  unit_labels_wf unit /\ unit_data_refs_ok unit /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row 59) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\
  labels_relabeled unit (FLAT relss) vs w /\
  djmp_targets_resolve vs.vs_labels C /\ djmp_targets_resolve w.vs_labels C' ==>
  ctx_sim_fuel (cfg_norm_fuel C') D C C' vs w /\
  ^(revert_in ``cfg_norm_fuel C'`` ``C:venom_context`` ``C':venom_context`` ``w:venom_state``) /\
  ^(prefix_in ``(\e:string # num. F)`` ``C:venom_context`` ``C':venom_context`` ``w:venom_state``) /\
  (o1_lowered_inv C vs ==> o1_lowered_inv C' w)
Proof
  cheat
QED
