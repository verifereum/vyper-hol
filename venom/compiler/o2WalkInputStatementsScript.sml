Theory o2WalkInputStatements
Ancestors
  compileUnit vyperTypeContract venomPipelineRunner venomCompilerWf
  o2DataLayout o2PassContract o2FunctionInlinerContract cfgTransform fcgDefs irSupply
  string list arithmetic

(* Statement review only. The quotations introduce no HOL constants or theorems. *)
val lowering_succeeds = ``\deploy mods exps rp runtime_bc unit.
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit``

val djmp_entry_only = ``\(unit : compilation_unit).
  !fn inst. MEM fn unit.cu_context.ctx_functions /\
    MEM inst (fn_insts fn) /\ inst.inst_opcode = DJMP ==>
    unit.cu_context.ctx_entry = SOME fn.fn_name``

val no_invoke_of_entry = ``\(unit : compilation_unit).
  !entry. unit.cu_context.ctx_entry = SOME entry ==>
    ~MEM entry (unit_invoke_targets unit)``

val walk_input_invariant = ``\(unit : compilation_unit) supply.
  ctx_wf unit.cu_context /\
  o1_ctx_shape_at ShapeO2 (reachable_ctx unit.cu_context) /\
  unit_labels_wf unit /\ unit_data_refs_ok unit /\ ir_supply_inst_ok supply /\
  ^djmp_entry_only unit /\ ^no_invoke_of_entry unit /\
  (!l. MEM l (unit_data_label_refs unit) ==>
    ?fn. MEM fn unit.cu_context.ctx_functions /\
         unit.cu_context.ctx_entry = SOME fn.fn_name /\ MEM l (fn_labels fn)) /\
  EVERY (\ds. ~isPREFIX "inl" ds.ds_label) unit.cu_data_segment``

val lower_vyper_unit_djmp_entry_only = ``
  !deploy mods exps rp runtime_bc unit.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit ==>
    ^djmp_entry_only unit``

val lower_vyper_unit_no_invoke_of_entry = ``
  !deploy mods exps rp runtime_bc unit.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit ==>
    ^no_invoke_of_entry unit``

val o2_lowered_walk_input = ``
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\ unit_wf unit ==>
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    unit_fmp_unsealed unit /\ o1_ctx_shape_at ShapeO2 unit.cu_context /\
    ^walk_input_invariant unit (init_ir_supply unit)``

val o2_simplify_cfg_walk_input_carry = ``
  !rp unit supply unit' supply'.
    ^walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    unit_fmp_unsealed unit /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') ==>
    ^walk_input_invariant unit' supply' /\
    o1_ctx_shape_at ShapeO2 unit'.cu_context /\
    EVERY (o1_fn_row 0) unit'.cu_context.ctx_functions``

val o2_forwarding_walk_input_carry = ``
  !rp unit supply unit' supply'.
    ^walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    EVERY (o1_fn_row 0) unit.cu_context.ctx_functions /\
    run_pipeline_stage rp
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      unit supply = SOME (unit',supply') ==>
    ^walk_input_invariant unit' supply' /\
    o1_ctx_shape_at ShapeO2 unit'.cu_context /\
    EVERY (o1_fn_row 0) unit'.cu_context.ctx_functions``

val o2_dret_desugar_walk_input_carry = ``
  !rp unit supply unit' supply'.
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      unit supply = SOME (unit',supply') ==>
    unit' = unit /\ supply' = supply``

val o2_inline_walk_input_carry = ``
  !rp threshold unit supply unit' supply'.
    ^walk_input_invariant unit supply /\
    inliner_shape_ok_at ShapeO2 unit.cu_context /\
    EVERY pre_fmp_syntax_ok (reachable_ctx unit.cu_context).ctx_functions /\
    EVERY (\label. ~isPREFIX "inl" label) (unit_label_namespace unit) /\
    EVERY (\fn. EVERY (\var. ~isPREFIX "inl" var) (cfgTransform$fn_all_vars fn))
      (reachable_ctx unit.cu_context).ctx_functions /\
    run_pipeline_stage rp (PS_InlineFunctions threshold) unit supply =
      SOME (unit',supply') ==>
    ^walk_input_invariant unit' supply' /\
    EVERY (\fn. fn_defs_reach_uses fn /\ pre_fmp_syntax_ok fn)
      (reachable_ctx unit'.cu_context).ctx_functions``

(* Discard is the existing run_pipeline_stage_discard theorem. *)

val o2_pruned_walk_input = ``
  !pre supply entry fcg walk names.
    ^walk_input_invariant pre supply /\ pre.cu_context.ctx_entry = SOME entry /\
    fcg = fcg_analyze pre.cu_context /\ reachable_fcg_acyclic pre.cu_context fcg /\
    walk = prune_unit_fcg_unreachable pre fcg /\
    names = fcg_postorder fcg entry ==>
    o1_ctx_shape_at ShapeO2 walk.cu_context /\
    unit_labels_wf walk /\ unit_data_refs_ok walk /\ ir_supply_inst_ok supply /\
    ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names walk.cu_context)) /\
    callee_first names walk.cu_context.ctx_functions``

(* P indexes the schedule's obligations, including its row-zero predicate.
   The driver supplies the checks on the raw unit, entry and call graph. *)
val o2_walk_input = ``
  !deploy mods exps rp runtime_bc unit layouts addr art stages pre supply
   entry fcg walk names P R.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\ unit_wf unit /\
    run_pipeline_stages rp stages unit (init_ir_supply unit) = SOME (pre,supply) /\
    pre.cu_context.ctx_entry = SOME entry /\
    fcg = fcg_analyze pre.cu_context /\ reachable_fcg_acyclic pre.cu_context fcg /\
    walk = prune_unit_fcg_unreachable pre fcg /\ names = fcg_postorder fcg entry /\
    (!u. o1_source_unit_ok_at ShapeO2 u /\ unit_defs_reach_uses u /\
         unit_fmp_unsealed u /\ o1_ctx_shape_at ShapeO2 u.cu_context /\
         ^walk_input_invariant u (init_ir_supply u) ==> P 0 u) /\
    (!k u s u' s'. k < LENGTH stages /\ ^walk_input_invariant u s /\ P k u /\
       run_pipeline_stage rp (EL k stages) u s = SOME (u',s') ==>
       ^walk_input_invariant u' s' /\ P (SUC k) u') /\
    (!u. P (LENGTH stages) u ==>
         EVERY (R 0) (reachable_ctx u.cu_context).ctx_functions) ==>
    o1_ctx_shape_at ShapeO2 walk.cu_context /\
    unit_labels_wf walk /\ unit_data_refs_ok walk /\ ir_supply_inst_ok supply /\
    EVERY (R 0) walk.cu_context.ctx_functions /\ ALL_DISTINCT names /\
    (!n. MEM n names <=> MEM n (ctx_fn_names walk.cu_context)) /\
    callee_first names walk.cu_context.ctx_functions``

val _ = List.app
  (fn (name, statement) =>
     if null (free_vars statement) then ()
     else raise Fail ("Unbound names in " ^ name ^ ": " ^
                      String.concatWith ", " (map term_to_string (free_vars statement))))
  [("lowering_succeeds", lowering_succeeds),
   ("djmp_entry_only", djmp_entry_only),
   ("no_invoke_of_entry", no_invoke_of_entry),
   ("walk_input_invariant", walk_input_invariant),
   ("lower_vyper_unit_djmp_entry_only", lower_vyper_unit_djmp_entry_only),
   ("lower_vyper_unit_no_invoke_of_entry", lower_vyper_unit_no_invoke_of_entry),
   ("o2_lowered_walk_input", o2_lowered_walk_input),
   ("o2_simplify_cfg_walk_input_carry", o2_simplify_cfg_walk_input_carry),
   ("o2_forwarding_walk_input_carry", o2_forwarding_walk_input_carry),
   ("o2_dret_desugar_walk_input_carry", o2_dret_desugar_walk_input_carry),
   ("o2_inline_walk_input_carry", o2_inline_walk_input_carry),
   ("o2_pruned_walk_input", o2_pruned_walk_input),
   ("o2_walk_input", o2_walk_input)]
