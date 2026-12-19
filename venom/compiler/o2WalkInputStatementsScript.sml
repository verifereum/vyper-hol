Theory o2WalkInputStatements
Ancestors
  compileUnit vyperTypeContract venomPipelineRunner venomCompilerWf
  o2DataLayout o2PassContract o2FunctionInlinerContract cfgTransform fcgDefs irSupply
  callLayoutDefs stackPlanGen string list arithmetic
  o1FnScheduleDecompHelpers venomPipelineRunnerProps dretDesugarProofs
  venomFnScheduleRunner venomFnScheduleRunnerProps venomPassDispatcher unitLabelMap

(* Statement review. The invariant is the only HOL definition here. *)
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

Definition walk_input_invariant_def:
  walk_input_invariant (unit : compilation_unit) supply <=>
    ctx_wf unit.cu_context /\
    o1_ctx_shape_at ShapeO2 (reachable_ctx unit.cu_context) /\
    unit_labels_wf unit /\ unit_data_refs_ok unit /\ ir_supply_inst_ok supply /\
    (!fn inst. MEM fn unit.cu_context.ctx_functions /\
      MEM inst (fn_insts fn) /\ inst.inst_opcode = DJMP ==>
      unit.cu_context.ctx_entry = SOME fn.fn_name) /\
    (!entry. unit.cu_context.ctx_entry = SOME entry ==>
      ~MEM entry (unit_invoke_targets unit)) /\
    (!l. MEM l (unit_data_label_refs unit) ==>
      ?fn. MEM fn unit.cu_context.ctx_functions /\
           unit.cu_context.ctx_entry = SOME fn.fn_name /\ MEM l (fn_labels fn)) /\
    EVERY (\ds. ~isPREFIX "inl" ds.ds_label) unit.cu_data_segment
End

val lowered_walk_facts = ``\(unit : compilation_unit).
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  unit_fmp_unsealed unit /\ o1_ctx_shape_at ShapeO2 unit.cu_context /\
  walk_input_invariant unit (init_ir_supply unit)``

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
    ^lowered_walk_facts unit``

val o2_lowered_walk_input_linear = ``
  !deploy mods exps rp runtime_bc unit layouts addr art.
    rp.rpol_frontend_dispatch = Linear /\
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\ unit_wf unit ==>
    ^lowered_walk_facts unit``

val o2_simplify_cfg_walk_input_carry = ``
  !rp unit supply unit' supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    unit_fmp_unsealed unit /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') ==>
    walk_input_invariant unit' supply' /\
    o1_ctx_shape_at ShapeO2 unit'.cu_context /\
    EVERY (o1_fn_row 0) unit'.cu_context.ctx_functions``

val o2_forwarding_walk_input_carry = ``
  !rp unit supply unit' supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    EVERY (o1_fn_row 0) unit.cu_context.ctx_functions /\
    run_pipeline_stage rp
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      unit supply = SOME (unit',supply') ==>
    walk_input_invariant unit' supply' /\
    o1_ctx_shape_at ShapeO2 unit'.cu_context /\
    EVERY (o1_fn_row 0) unit'.cu_context.ctx_functions``

val dret_desugar_mapped_identity = ``
  !rp unit supply unit' supply'.
    EVERY no_dret unit.cu_context.ctx_functions /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      unit supply = SOME (unit',supply') ==>
    unit' = unit /\ supply' = supply``

val o2_inline_walk_input_carry = ``
  !rp threshold unit supply unit' supply'.
    walk_input_invariant unit supply /\
    inliner_shape_ok_at ShapeO2 unit.cu_context /\
    EVERY pre_fmp_syntax_ok (reachable_ctx unit.cu_context).ctx_functions /\
    EVERY (\label. ~isPREFIX "inl" label) (unit_label_namespace unit) /\
    EVERY (\fn. EVERY (\var. ~isPREFIX "inl" var) (cfgTransform$fn_all_vars fn))
      (reachable_ctx unit.cu_context).ctx_functions /\
    run_pipeline_stage rp (PS_InlineFunctions threshold) unit supply =
      SOME (unit',supply') ==>
    walk_input_invariant unit' supply' /\
    EVERY (\fn. fn_defs_reach_uses fn /\ pre_fmp_syntax_ok fn)
      (reachable_ctx unit'.cu_context).ctx_functions``

(* Discard is the existing run_pipeline_stage_discard theorem. *)

val o2_pruned_walk_input = ``
  !pre supply entry fcg walk names.
    walk_input_invariant pre supply /\ pre.cu_context.ctx_entry = SOME entry /\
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
  !rp unit stages pre supply
   entry fcg walk names P R.
    ^lowered_walk_facts unit /\
    run_pipeline_stages rp stages unit (init_ir_supply unit) = SOME (pre,supply) /\
    pre.cu_context.ctx_entry = SOME entry /\
    fcg = fcg_analyze pre.cu_context /\ reachable_fcg_acyclic pre.cu_context fcg /\
    walk = prune_unit_fcg_unreachable pre fcg /\ names = fcg_postorder fcg entry /\
    P 0 unit /\
    (!k u s u' s'. k < LENGTH stages /\ walk_input_invariant u s /\ P k u /\
       run_pipeline_stage rp (EL k stages) u s = SOME (u',s') ==>
       walk_input_invariant u' s' /\ P (SUC k) u') /\
    (!u. P (LENGTH stages) u ==>
         EVERY (R 0) (reachable_ctx u.cu_context).ctx_functions) ==>
    o1_ctx_shape_at ShapeO2 walk.cu_context /\
    unit_labels_wf walk /\ unit_data_refs_ok walk /\ ir_supply_inst_ok supply /\
    EVERY (R 0) walk.cu_context.ctx_functions /\ ALL_DISTINCT names /\
    (!n. MEM n names <=> MEM n (ctx_fn_names walk.cu_context)) /\
    callee_first names walk.cu_context.ctx_functions``

val o2_walk_input_from_lowering = ``
  !deploy mods exps rp runtime_bc unit layouts addr art stages pre supply
   entry fcg walk names P R.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\ unit_wf unit /\
    run_pipeline_stages rp stages unit (init_ir_supply unit) = SOME (pre,supply) /\
    pre.cu_context.ctx_entry = SOME entry /\
    fcg = fcg_analyze pre.cu_context /\ reachable_fcg_acyclic pre.cu_context fcg /\
    walk = prune_unit_fcg_unreachable pre fcg /\ names = fcg_postorder fcg entry /\
    (^lowered_walk_facts unit ==> P 0 unit) /\
    (!k u s u' s'. k < LENGTH stages /\ walk_input_invariant u s /\ P k u /\
       run_pipeline_stage rp (EL k stages) u s = SOME (u',s') ==>
       walk_input_invariant u' s' /\ P (SUC k) u') /\
    (!u. P (LENGTH stages) u ==>
         EVERY (R 0) (reachable_ctx u.cu_context).ctx_functions) ==>
    o1_ctx_shape_at ShapeO2 walk.cu_context /\
    unit_labels_wf walk /\ unit_data_refs_ok walk /\ ir_supply_inst_ok supply /\
    EVERY (R 0) walk.cu_context.ctx_functions /\ ALL_DISTINCT names /\
    (!n. MEM n names <=> MEM n (ctx_fn_names walk.cu_context)) /\
    callee_first names walk.cu_context.ctx_functions``

(* The remaining inliner inputs are carried separately from entry layout. *)
val inline_support = ``\(unit : compilation_unit).
  EVERY (\label. ~isPREFIX "inl" label) (unit_label_namespace unit) /\
  EVERY (\fn. EVERY (\var. ~isPREFIX "inl" var) (cfgTransform$fn_all_vars fn))
    (reachable_ctx unit.cu_context).ctx_functions /\
  EVERY (\fn.
    EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts fn)) = 1)
      (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) (fn_insts fn)))) /\
    EVERY (\inst. inst.inst_opcode = INVOKE ==>
      ALL_DISTINCT inst.inst_outputs /\
      EVERY (\op. !v. op = Var v ==> ~MEM v inst.inst_outputs)
        (TL inst.inst_operands))
      (fn_insts fn))
    (reachable_ctx unit.cu_context).ctx_functions /\
  (!caller inst callee args.
     MEM caller (reachable_ctx unit.cu_context).ctx_functions /\
     MEM inst (fn_insts caller) /\
     MEM callee (reachable_ctx unit.cu_context).ctx_functions /\
     inst.inst_opcode = INVOKE /\ inst.inst_operands = Label callee.fn_name :: args ==>
     IS_SOME (fn_retpc_param callee) /\
     EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
       (fn_return_insts callee)) /\
  (?rank : string -> num.
     !caller callee. fn_directly_calls (reachable_ctx unit.cu_context) caller callee ==>
                     rank callee < rank caller)``

(* Open row for review. Both clauses depend on the current prefix form. *)
val inline_entry_param_layout = ``\(unit : compilation_unit).
  EVERY canonical_param_prefix (reachable_ctx unit.cu_context).ctx_functions /\
  (!caller inst callee args.
     MEM caller (reachable_ctx unit.cu_context).ctx_functions /\
     MEM inst (fn_insts caller) /\
     MEM callee (reachable_ctx unit.cu_context).ctx_functions /\
     inst.inst_opcode = INVOKE /\ inst.inst_operands = Label callee.fn_name :: args ==>
     LENGTH (rotate_invoke_ops inst.inst_operands) =
       LENGTH (get_params (fn_entry_insts callee)))``

val o2_lowered_inline_support = ``
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\ unit_wf unit ==>
    ^inline_support unit /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts unit.cu_context.ctx_functions))``

val o2_simplify_cfg_inline_support = ``
  !rp unit supply unit' supply'.
    ^inline_support unit /\ walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    unit_fmp_unsealed unit /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts unit.cu_context.ctx_functions)) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') ==>
    ^inline_support unit' /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts unit'.cu_context.ctx_functions))``

val o2_forwarding_inline_support = ``
  !rp unit supply unit' supply'.
    ^inline_support unit /\ walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    EVERY (o1_fn_row 0) unit.cu_context.ctx_functions /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts unit.cu_context.ctx_functions)) /\
    run_pipeline_stage rp
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      unit supply = SOME (unit',supply') ==>
    ^inline_support unit' /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts unit'.cu_context.ctx_functions))``

val o2_inline_input_shape = ``
  !unit supply.
    walk_input_invariant unit supply /\ ^inline_support unit /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    EVERY (o1_fn_row 0) unit.cu_context.ctx_functions /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts unit.cu_context.ctx_functions)) /\
    ^inline_entry_param_layout unit ==>
    inliner_shape_ok_at ShapeO2 unit.cu_context``

(* The displayed index-3 bridge has the open inline_entry_param_layout row. *)
val o2_pin_walk_rows = ``\k (u : compilation_unit).
  case k of
    0 => o1_source_unit_ok_at ShapeO2 u /\ unit_defs_reach_uses u /\
         unit_fmp_unsealed u /\ o1_ctx_shape_at ShapeO2 u.cu_context /\
         EVERY (\inst. inst.inst_opcode <> PHI)
           (FLAT (MAP fn_insts u.cu_context.ctx_functions)) /\
         ^inline_support u
  | 1 => o1_ctx_shape_at ShapeO2 u.cu_context /\
         EVERY (o1_fn_row 0) u.cu_context.ctx_functions /\
         EVERY (\inst. inst.inst_opcode <> PHI)
           (FLAT (MAP fn_insts u.cu_context.ctx_functions)) /\
         ^inline_support u
  | 2 => o1_ctx_shape_at ShapeO2 u.cu_context /\
         EVERY (o1_fn_row 0) u.cu_context.ctx_functions /\
         EVERY (\inst. inst.inst_opcode <> PHI)
           (FLAT (MAP fn_insts u.cu_context.ctx_functions)) /\
         ^inline_support u
  | 3 => inliner_shape_ok_at ShapeO2 u.cu_context /\
         EVERY pre_fmp_syntax_ok (reachable_ctx u.cu_context).ctx_functions /\
         ^inline_support u
  | 4 => EVERY (\fn. fn_defs_reach_uses fn /\ pre_fmp_syntax_ok fn)
           (reachable_ctx u.cu_context).ctx_functions
  | 5 => EVERY (\fn. fn_defs_reach_uses fn /\ pre_fmp_syntax_ok fn)
           (reachable_ctx u.cu_context).ctx_functions
  | _ => F``

val o2_pin_walk_input = ``
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply entry.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\
    unit_wf unit /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold;
       PS_DiscardAnalyses] unit (init_ir_supply unit) = SOME (pre,supply) /\
    pre.cu_context.ctx_entry = SOME entry /\
    reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) ==>
    ?walk names.
      walk = prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context) /\
      names = fcg_postorder (fcg_analyze pre.cu_context) entry /\
      o1_ctx_shape_at ShapeO2 walk.cu_context /\
      unit_labels_wf walk /\ unit_data_refs_ok walk /\ ir_supply_inst_ok supply /\
      EVERY (\fn. fn_defs_reach_uses fn /\ pre_fmp_syntax_ok fn) walk.cu_context.ctx_functions /\
      ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names walk.cu_context)) /\
      callee_first names walk.cu_context.ctx_functions``

val _ = List.app
  (fn (name, statement) =>
     if null (free_vars statement) then ()
     else raise Fail ("Unbound names in " ^ name ^ ": " ^
                      String.concatWith ", " (map term_to_string (free_vars statement))))
  [("lowering_succeeds", lowering_succeeds),
   ("djmp_entry_only", djmp_entry_only),
   ("no_invoke_of_entry", no_invoke_of_entry),
   ("lowered_walk_facts", lowered_walk_facts),
   ("lower_vyper_unit_djmp_entry_only", lower_vyper_unit_djmp_entry_only),
   ("lower_vyper_unit_no_invoke_of_entry", lower_vyper_unit_no_invoke_of_entry),
   ("o2_lowered_walk_input", o2_lowered_walk_input),
   ("o2_lowered_walk_input_linear", o2_lowered_walk_input_linear),
   ("o2_simplify_cfg_walk_input_carry", o2_simplify_cfg_walk_input_carry),
   ("o2_forwarding_walk_input_carry", o2_forwarding_walk_input_carry),
   ("dret_desugar_mapped_identity", dret_desugar_mapped_identity),
   ("o2_inline_walk_input_carry", o2_inline_walk_input_carry),
   ("o2_pruned_walk_input", o2_pruned_walk_input),
   ("o2_walk_input", o2_walk_input),
   ("o2_walk_input_from_lowering", o2_walk_input_from_lowering),
   ("inline_support", inline_support),
   ("inline_entry_param_layout", inline_entry_param_layout),
   ("o2_lowered_inline_support", o2_lowered_inline_support),
   ("o2_simplify_cfg_inline_support", o2_simplify_cfg_inline_support),
   ("o2_forwarding_inline_support", o2_forwarding_inline_support),
   ("o2_inline_input_shape", o2_inline_input_shape),
   ("o2_pin_walk_rows", o2_pin_walk_rows),
   ("o2_pin_walk_input", o2_pin_walk_input)]


Theorem apply_empty_unit_label_map[local]:
  apply_unit_label_map [] unit = SOME unit
Proof
  `subst_label_map_op [] = I` by
    (simp[FUN_EQ_THM] >> Cases >> simp[subst_label_map_op_def]) >>
  `subst_label_map_inst [] = I` by
    simp[FUN_EQ_THM, subst_label_map_inst_def] >>
  `subst_label_map_block [] = I` by
    simp[FUN_EQ_THM, subst_label_map_block_def] >>
  `subst_label_map_fn [] = I` by
    simp[FUN_EQ_THM, subst_label_map_fn_def] >>
  `map_unit_data_item [] = I` by
    (simp[FUN_EQ_THM] >> Cases >> simp[map_unit_data_item_def]) >>
  `map_unit_data_section [] = I` by
    simp[FUN_EQ_THM, map_unit_data_section_def] >>
  simp[apply_unit_label_map_def, resolve_label_map_def, resolve_label_entries_def,
       resolved_label_endpoints_valid_def, apply_resolved_unit_label_map_def,
       venomCompilerTypesTheory.compilation_unit_component_equality]
QED

Theorem dret_desugar_configured_noop[local]:
  EVERY no_dret unit.cu_context.ctx_functions /\
  run_configured_fn_passes execute_configured_fn_pass rp
    [CFP_Simple VP_DretDesugar] name unit supply = SOME (unit',supply') ==>
  unit' = unit /\ supply' = supply
Proof
  strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  `no_dret fn` by fs[EVERY_MEM] >>
  qpat_x_assum `run_configured_fn_pass_fold _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_configured_fn_pass_fold_def, execute_configured_fn_pass_dret,
       dret_desugar_function_identity, resolve_label_map_def,
       resolve_label_entries_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  `MAP (\f. if f.fn_name = fn.fn_name then fn else f)
       unit.cu_context.ctx_functions = MAP I unit.cu_context.ctx_functions` by
    (irule MAP_CONG >> rw[] >> metis_tac[lookup_unique_function_unique]) >>
  fs[MAP_ID] >>
  drule lookup_unique_function_FILTER >> strip_tac >>
  gvs[replace_unique_function_def, apply_empty_unit_label_map,
      apply_unit_data_relabels_def]
QED

Theorem dret_desugar_named_noop[local]:
  !names unit supply unit' supply'.
    EVERY no_dret unit.cu_context.ctx_functions /\
    run_named_fn_schedules execute_configured_fn_pass rp
      [CFP_Simple VP_DretDesugar] names unit supply = SOME (unit',supply') ==>
    unit' = unit /\ supply' = supply
Proof
  Induct >- simp[run_named_fn_schedules_def] >>
  rpt gen_tac >> strip_tac >>
  drule run_named_fn_schedules_cons_success >> strip_tac >>
  drule_all dret_desugar_configured_noop >> strip_tac >> gvs[] >>
  metis_tac[]
QED

Theorem dret_desugar_mapped_identity:
  ^dret_desugar_mapped_identity
Proof
  simp[run_pipeline_stage_def, run_mapped_functions_def] >>
  metis_tac[dret_desugar_named_noop]
QED
