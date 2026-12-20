Theory o2WalkInputStatements
Ancestors
  o2WalkInputInvariant compileUnit vyperTypeContract venomPipelineRunner venomCompilerWf
  o2DataLayout o2PassContract o2FunctionInlinerContract cfgTransform fcgDefs irSupply
  callLayoutDefs stackPlanGen string list arithmetic
  fcgPruning fcgPostorder fcgCorrectnessProof fcgBridge cfgHelpers ctxLookupAgree ctxLookupAgreeHelpers
  o1ComposeSupport o1PassContract venomWf venomInst venomFnScheduleRunner
  functionInlinerContract venomPipelineRunnerProps relation
  o1FnScheduleDecompHelpers dretDesugarProofs venomFnScheduleRunnerProps
  venomPassDispatcher unitLabelMap unitLabelMapEmpty simplifyCfgReachuses
  o1ContractSimplifyCfgSrcStatic simplifyCfgInvariant simplifyCfgPhiProps
  simplifyCfgShape simplifyCfgStruct simplifyCfgDefs simplifyCfgPhiRepair
  simplifyCfgCorrectness fmpRestoreCheck fmpRestoreEraseProps venomExecProofs
  unitShapeDefs stackPlanTypes runtimeSymSrcData deploySymSrcData
  linkedRuntimeLabelReadiness linkedDeployLabelReadiness runtimeLabelInvariant vyperCompiler
  icfOutputsSingle paramLayout
  o2ForwardingWalkInput o2ForwardingStageFields
  functionInlinerWalkInput functionInlinerStageOpcodes functionInlinerSnapshotFoldShape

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

val lowered_walk_facts = ``\(unit : compilation_unit).
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  unit_fmp_unsealed unit /\ o1_ctx_shape_at ShapeO2 unit.cu_context /\
  walk_input_invariant unit (init_ir_supply unit)``

val lower_vyper_unit_djmp_entry_only = ``
  !deploy mods exps rp runtime_bc unit.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit ==>
    ^djmp_entry_only unit``

val lower_vyper_unit_invoke_targets_internal = ``
  !deploy mods exps rp runtime_bc unit.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit ==>
    unit.cu_context.ctx_entry = SOME (if deploy then "__deploy" else "__entry") /\
    (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
       inst.inst_opcode = INVOKE ==>
       ?target args. inst.inst_operands = Label target :: args /\
         isPREFIX "internal " target /\ MEM target (ctx_fn_names unit.cu_context))``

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

val inline_entry_param_layout = ``\(unit : compilation_unit).
  EVERY param_layout_ok (reachable_ctx unit.cu_context).ctx_functions /\
  (!caller inst callee args.
     MEM caller (reachable_ctx unit.cu_context).ctx_functions /\
     MEM inst (fn_insts caller) /\
     MEM callee (reachable_ctx unit.cu_context).ctx_functions /\
     inst.inst_opcode = INVOKE /\ inst.inst_operands = Label callee.fn_name :: args ==>
     LENGTH (rotate_invoke_ops inst.inst_operands) =
       LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)))``

val inline_support = ``\(unit : compilation_unit).
  ^inline_entry_param_layout unit /\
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

val o2_lowered_inline_support = ``
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit ==>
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
      (FLAT (MAP fn_insts unit.cu_context.ctx_functions)) ==>
    inliner_shape_ok_at ShapeO2 unit.cu_context``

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

val o2_walk_no_params_in_tail = ``\(fn : ir_function).
  EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks)``

val o2_walk_add_label_first = ``\(fn : ir_function).
  EVERY (\inst. inst.inst_opcode = ADD ==>
    ~?op l. inst.inst_operands = [op; Label l]) (fn_insts fn)``

(* Reachability belongs to MakeSSA's input. *)
val o2_walk_row_zero_draft = ``\(fn : ir_function).
  fn_defs_reach_uses fn /\
  EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
  pre_fmp_syntax_ok fn /\
  ^o2_walk_no_params_in_tail fn /\
  ^o2_walk_add_label_first fn``

val o2_pin_walk_input = ``
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply entry.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\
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
      EVERY ^o2_walk_row_zero_draft walk.cu_context.ctx_functions /\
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
   ("lower_vyper_unit_invoke_targets_internal", lower_vyper_unit_invoke_targets_internal),
   ("lower_vyper_unit_no_invoke_of_entry", lower_vyper_unit_no_invoke_of_entry),
   ("o2_lowered_walk_input", o2_lowered_walk_input),
   ("o2_lowered_walk_input_linear", o2_lowered_walk_input_linear),
   ("o2_simplify_cfg_walk_input_carry", o2_simplify_cfg_walk_input_carry),
   ("o2_forwarding_walk_input_carry", o2_forwarding_walk_input_carry),
   ("dret_desugar_mapped_identity", dret_desugar_mapped_identity),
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
   ("o2_walk_no_params_in_tail", o2_walk_no_params_in_tail),
   ("o2_walk_add_label_first", o2_walk_add_label_first),
   ("o2_walk_row_zero_draft", o2_walk_row_zero_draft),
   ("o2_pin_walk_input", o2_pin_walk_input)]

Theorem o2_forwarding_walk_input_carry:
  ^o2_forwarding_walk_input_carry
Proof
  rpt gen_tac >> strip_tac >> drule_all_then strip_assume_tac o2_forwarding_stage_shape >>
  `o1_ctx_shape_at ShapeO2 (reachable_ctx unit'.cu_context)` by
    simp[o2_ctx_shape_reachable] >>
  drule_all_then assume_tac o2_forwarding_stage_invariant >> simp[]
QED

Theorem simplify_cfg_no_phi_input[local]:
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
  fn_defs_reach_uses fn /\
  EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
  scfg_jnz_condition_ok fn ==>
  scfg_reachuses_inv fn /\ EVERY no_phis fn.fn_blocks
Proof
  strip_tac >>
  `EVERY no_phis fn.fn_blocks` by
    (fs[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff,
        no_phis_def, EVERY_MEM] >>
     metis_tac[]) >>
  `MEM (HD fn.fn_blocks) fn.fn_blocks` by
    (Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def]) >>
  simp[scfg_reachuses_inv_def, scfg_phi_safe_def] >>
  fs[no_phis_def, EVERY_MEM] >> metis_tac[]
QED

Theorem simplify_cfg_o2_first_step:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    fn_defs_reach_uses fn /\
    EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
    scfg_jnz_condition_ok fn ==>
    wf_function (simplify_cfg_fn fn) /\ fn_inst_wf (simplify_cfg_fn fn) /\
    first_block_no_preds (simplify_cfg_fn fn) /\
    all_reachable (simplify_cfg_fn fn) /\ fn_defs_reach_uses (simplify_cfg_fn fn) /\
    EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts (simplify_cfg_fn fn))
Proof
  gen_tac >> strip_tac >>
  drule_all simplify_cfg_no_phi_input >> strip_tac >>
  `scfg_reachuses_inv (simplify_cfg_fn fn)` by
    simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def,
         simplify_cfg_iter_reachuses_inv] >>
  fs[scfg_reachuses_inv_def, simplify_cfg_establishes_all_reachable,
     simplify_cfg_fn_no_phi]
QED

Theorem collapse_dfs_no_fmp_returns[local]:
  EVERY (\i. i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP)
    (fn_insts (FST (collapse_dfs fn lm visited entry)))
Proof
  strip_tac >>
  irule (Q.INST [`P` |-> `\i. i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP`]
    collapse_dfs_every) >>
  simp[subst_label_inst_def, update_phi_bypass_opcode] >>
  rpt strip_tac >>
  mp_tac (Q.INST [`P` |-> `\op. op <> DRET /\ op <> RETFMP`, `inst` |-> `i`]
    canon_jnz_inst_opcode_property) >> simp[]
QED

Theorem simplify_cfg_round_pre_fmp[local]:
  scfg_reachuses_inv fn /\ EVERY no_phis fn.fn_blocks /\ pre_fmp_syntax_ok fn ==>
  pre_fmp_syntax_ok (FST (simplify_cfg_round_with_labels fn))
Proof
  strip_tac >> Cases_on `fn_entry_label fn`
  >- simp[simplify_cfg_round_with_labels_def] >>
  rename1 `fn_entry_label fn = SOME entry` >>
  qabbrev_tac `clean = remove_unreachable_blocks fn` >>
  `EVERY no_phis clean.fn_blocks` by
    simp[Abbr `clean`, remove_unreachable_blocks_no_phi] >>
  `fix_all_phis clean = clean` by simp[fix_all_phis_no_phi_identity] >>
  `scfg_collapse_inv clean` by
    metis_tac[repair_reachable_collapse_inv] >>
  `pre_fmp_syntax_ok clean` by
    (simp[Abbr `clean`] >> irule remove_unreachable_pre_fmp_syntax_ok >>
     fs[scfg_reachuses_inv_def]) >>
  Cases_on `collapse_dfs clean [] [] entry` >> PairCases_on `r` >>
  rename1 `collapse_dfs clean [] [] entry = (merged,labels,visited)` >>
  `scfg_collapse_inv merged` by
    (mp_tac (Q.SPECL [`clean`,`[]`,`[]`,`entry`] (cj 1 collapse_reachuses_inv_joint)) >>
     simp[]) >>
  `subst_block_labels_fn labels merged = merged` by
    (irule subst_block_labels_fn_inactive >>
     fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
     `ALL_DISTINCT (fn_labels clean)` by fs[wf_function_def] >>
     metis_tac[simplifyCfgStructTheory.collapse_dfs_sources_absent]) >>
  `EVERY (\i. i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP) (fn_insts clean)` by
    (simp[EVERY_MEM] >> rpt strip_tac >> drule_all pre_fmp_syntax_ok_opcode >>
     simp[pre_fmp_opcode_def] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP) (fn_insts merged)` by
    (mp_tac (Q.INST [`fn` |-> `clean`, `lm` |-> `[]`, `visited` |-> `[]`]
      collapse_dfs_no_fmp_returns) >> simp[]) >>
  `pre_fmp_syntax_ok merged` by
    (irule (Q.INST [`f` |-> `clean`] pre_fmp_syntax_ok_data_transfer) >>
     simp[] >> rpt conj_tac
     >- (rpt strip_tac
         >- (drule terminator_opcode_cases >> strip_tac >>
             gvs[pre_fmp_opcode_def, EVERY_MEM] >> metis_tac[]) >>
         fs[scfg_collapse_inv_def, scfg_reachuses_inv_def, fn_inst_wf_def,
            fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
         metis_tac[terminator_no_outputs])
     >- fs[scfg_collapse_inv_def, scfg_reachuses_inv_def, wf_function_def] >>
     mp_tac (Q.INST [`f` |-> `clean`, `lm` |-> `[]`, `vis` |-> `[]`,
                     `lbl` |-> `entry`] collapse_dfs_data_insts) >>
     simp[] >> strip_tac >> qexists_tac `clean` >> simp[] >>
     fs[scfg_collapse_inv_def, scfg_reachuses_inv_def]) >>
  `EVERY no_phis (remove_unreachable_blocks merged).fn_blocks` by
    (irule remove_unreachable_blocks_no_phi >>
     mp_tac (Q.INST [`fn` |-> `clean`, `lm` |-> `[]`, `vis` |-> `[]`,
                      `lbl` |-> `entry`] collapse_dfs_no_phi) >> simp[]) >>
  simp[simplify_cfg_round_with_labels_def, GSYM (Abbr `clean`),
       fix_all_phis_no_phi_identity] >>
  irule remove_unreachable_pre_fmp_syntax_ok >>
  fs[scfg_collapse_inv_def, scfg_reachuses_inv_def]
QED

Theorem simplify_cfg_iter_pre_fmp[local]:
  !n fn.
    scfg_reachuses_inv fn /\ EVERY no_phis fn.fn_blocks /\ pre_fmp_syntax_ok fn ==>
    pre_fmp_syntax_ok (FST (simplify_cfg_iter_with_labels n fn))
Proof
  Induct >- simp[simplify_cfg_iter_with_labels_def] >>
  rpt strip_tac >> Cases_on `simplify_cfg_round_with_labels fn` >>
  rename1 `simplify_cfg_round_with_labels fn = (next,labels)` >>
  simp[Once simplify_cfg_iter_with_labels_def] >>
  Cases_on `next.fn_blocks = fn.fn_blocks` >> simp[] >>
  `scfg_reachuses_inv next /\ EVERY no_phis next.fn_blocks /\ pre_fmp_syntax_ok next` by
    (mp_tac simplify_cfg_round_reachuses_inv >>
     mp_tac simplify_cfg_round_no_phi >>
     mp_tac simplify_cfg_round_pre_fmp >> simp[]) >>
  Cases_on `simplify_cfg_iter_with_labels n next` >> simp[] >>
  first_x_assum (qspec_then `next` mp_tac) >> simp[]
QED

Theorem simplify_cfg_o2_pre_fmp_syntax_ok:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    fn_defs_reach_uses fn /\
    EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
    scfg_jnz_condition_ok fn /\ pre_fmp_syntax_ok fn ==>
    pre_fmp_syntax_ok (simplify_cfg_fn fn)
Proof
  rpt strip_tac >> drule_all simplify_cfg_no_phi_input >> strip_tac >>
  simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def] >>
  irule simplify_cfg_iter_pre_fmp >> simp[]
QED

Theorem reachable_callee_in_pruned_context[local]:
  ctx_wf unit.cu_context /\
  wf_invoke_targets
    (prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context)).cu_context /\
  fcg_is_reachable (fcg_analyze unit.cu_context) caller /\
  fcg_callee_edge (fcg_analyze unit.cu_context) caller callee ==>
  fcg_is_reachable (fcg_analyze unit.cu_context) callee
Proof
  strip_tac >>
  `fn_directly_calls unit.cu_context caller callee` by
    (irule fcg_analyze_callees_sound_proof >>
     fs[fcg_callee_edge_def, fmap_lookup_list_fcg_callees]) >>
  fs[fn_directly_calls_def] >>
  `MEM func
      (prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context)).cu_context.ctx_functions` by
    (simp[MEM_prune_unit_fcg_unreachable_functions] >>
     metis_tac[lookup_function_MEM, lookup_function_selected_name]) >>
  fs[wf_invoke_targets_def] >>
  qpat_x_assum `!func inst. _` (qspecl_then [`func`,`inst`] mp_tac) >>
  simp[ctx_fn_names_def, prune_fcg_unreachable_names, MEM_FILTER]
QED

(* Only reachable callers are required to have valid targets. *)
Theorem walk_callee_first:
  fcg = fcg_analyze unit.cu_context /\ ctx_wf unit.cu_context /\
  wf_invoke_targets (prune_unit_fcg_unreachable unit fcg).cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\
  reachable_fcg_acyclic unit.cu_context fcg ==>
  ALL_DISTINCT (fcg_postorder fcg entry) /\
  (!n. MEM n (fcg_postorder fcg entry) <=>
       MEM n (ctx_fn_names (prune_unit_fcg_unreachable unit fcg).cu_context)) /\
  callee_first (fcg_postorder fcg entry)
    (prune_unit_fcg_unreachable unit fcg).cu_context.ctx_functions
Proof
  strip_tac >> gvs[] >>
  conj_tac >- simp[fcg_postorder_all_distinct] >>
  conj_tac
  >- (`!n. RTC (fcg_callee_edge (fcg_analyze unit.cu_context)) entry n ==>
              fcg_is_reachable (fcg_analyze unit.cu_context) n` by
        (ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> conj_tac
         >- simp[fcg_analyze_entry_reachable] >>
         metis_tac[reachable_callee_in_pruned_context]) >>
      simp[ctx_fn_names_def, prune_fcg_unreachable_names, MEM_FILTER] >>
      gen_tac >> iff_tac
      >- (simp[fcg_postorder_def] >> strip_tac >> drule dfs_post_walk_sound_thm >>
          rewrite_tac[GSYM fcg_callee_edge_def, ETA_AX] >> strip_tac >>
          metis_tac[fcg_analyze_reachable_in_context_proof, ctx_fn_names_def]) >>
      strip_tac >>
      drule_all fcg_analyze_reachable_sound_proof >> strip_tac >> gvs[] >>
      drule_all fcg_path_callee_rtc >> simp[fcg_callee_rtc_def] >>
      rw[fcg_postorder_def] >>
      irule dfs_post_walk_complete >>
      rewrite_tac[GSYM fcg_callee_edge_def, ETA_AX] >> first_assum ACCEPT_TAC) >>
  simp[callee_first_def, MEM_prune_unit_fcg_unreachable_functions] >>
  rpt strip_tac >>
  `fn_directly_calls unit.cu_context g.fn_name callee` by
    metis_tac[member_invoke_direct_call] >>
  drule_all fcg_analyze_callees_complete_proof >> strip_tac >>
  qpat_x_assum `reachable_fcg_acyclic _ _` mp_tac >>
  simp[reachable_fcg_acyclic_def, EVERY_MEM] >>
  fs[fcg_is_reachable_def] >> metis_tac[]
QED

Theorem prune_data_invariant[local]:
  walk_input_invariant unit supply /\ unit.cu_context.ctx_entry = SOME entry ==>
  unit_labels_wf (prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context)) /\
  unit_data_refs_ok (prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context))
Proof
  strip_tac >> gvs[] >>
  qabbrev_tac `walk = prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context)` >>
  `!fn. MEM fn walk.cu_context.ctx_functions <=>
         MEM fn unit.cu_context.ctx_functions /\
         fcg_is_reachable (fcg_analyze unit.cu_context) fn.fn_name` by
    simp[Abbr `walk`, MEM_prune_unit_fcg_unreachable_functions] >>
  `walk.cu_data_segment = unit.cu_data_segment /\
    unit_data_label_refs walk = unit_data_label_refs unit` by
    simp[Abbr `walk`, unit_data_label_refs_def, prune_unit_fcg_unreachable_fields] >>
  `!l. MEM l (unit_label_namespace walk) ==>
        MEM l (unit_label_namespace unit)` by
    (simp[] >> metis_tac[]) >>
  fs[walk_input_invariant_def, Excl "MEM_unit_label_namespace"] >>
  simp[unit_labels_wf_def, unit_data_labels_consistent_def] >>
  rpt conj_tac
  >- (fs[Abbr `walk`, unit_labels_wf_def, unit_label_namespace_def,
         prune_unit_fcg_unreachable_def] >>
      irule namespace_filter_distinct >> simp[])
  >- (simp[EVERY_MEM, Excl "MEM_unit_data_label_refs"] >>
      `fcg_is_reachable (fcg_analyze unit.cu_context) entry` by
        metis_tac[fcg_analyze_entry_reachable] >>
      simp[MEM_unit_data_label_refs] >> metis_tac[]) >>
  fs[unit_data_refs_ok_def, Excl "MEM_unit_label_namespace",
     Excl "MEM_unit_data_label_refs"] >>
  rpt conj_tac
  >- metis_tac[]
  >- metis_tac[]
  >- (rpt strip_tac >>
      qpat_x_assum `!ds. MEM ds unit.cu_data_segment ==> _`
        (qspec_then `ds` mp_tac) >> metis_tac[])
  >- (rpt strip_tac >>
      `ctx_djmp_listed unit.cu_context l` by
        (fs[ctx_djmp_listed_def] >> metis_tac[]) >>
      metis_tac[]) >>
  rpt strip_tac >>
  qpat_x_assum `!fn inst l. _ ==> ~MEM l (unit_label_namespace unit) /\ _`
    (qspecl_then [`fn`,`inst`,`l`] mp_tac) >>
  metis_tac[]
QED

Theorem o2_pruned_walk_input:
  ^o2_pruned_walk_input
Proof
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule_all prune_data_invariant >> strip_tac >>
  `o1_ctx_shape_at ShapeO2
     (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` by
    fs[walk_input_invariant_def, reachable_ctx_def, prune_unit_fcg_unreachable_def] >>
  `wf_invoke_targets
     (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, wf_invoke_targets_def,
        fn_invoke_ok_def, EVERY_MEM] >>
     rpt strip_tac >>
     qpat_x_assum `!fn. MEM fn _ ==> wf_function fn /\ _`
       (qspec_then `func` mp_tac) >>
     simp[] >> metis_tac[]) >>
  `ctx_wf pre.cu_context` by fs[walk_input_invariant_def] >>
  drule_all (Q.INST [`unit` |-> `pre`, `fcg` |-> `fcg_analyze pre.cu_context`] walk_callee_first
             |> SIMP_RULE bool_ss []) >>
  fs[walk_input_invariant_def]
QED

Theorem run_stages_walk_input[local]:
  !stages rp P unit supply pre pre_supply.
    walk_input_invariant unit supply /\ P 0 unit /\
    run_pipeline_stages rp stages unit supply = SOME (pre,pre_supply) /\
    (!k u s u' s'. k < LENGTH stages /\ walk_input_invariant u s /\ P k u /\
       run_pipeline_stage rp (EL k stages) u s = SOME (u',s') ==>
       walk_input_invariant u' s' /\ P (SUC k) u') ==>
    walk_input_invariant pre pre_supply /\ P (LENGTH stages) pre
Proof
  Induct >- simp[run_pipeline_stages_def] >>
  rpt gen_tac >> strip_tac >>
  drule run_pipeline_stages_cons_success >> strip_tac >>
  qpat_assum `!k u s u' s'. _`
    (qspecl_then [`0`,`unit`,`supply`,`unit1`,`supply1`] assume_tac) >>
  `walk_input_invariant unit1 supply1 /\ P (SUC 0) unit1` by
    (qpat_x_assum `_ ==> walk_input_invariant unit1 supply1 /\ _` mp_tac >>
     impl_tac >- simp[LENGTH, EL] >>
     simp[]) >>
  qpat_x_assum `!rp P unit supply pre pre_supply. _` (qspecl_then
    [`rp`,`\k. P (SUC k)`,`unit1`,`supply1`,`pre`,`pre_supply`] mp_tac) >>
  pure_rewrite_tac[LENGTH] >> CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_then irule >>
  simp[] >> rpt strip_tac >>
  qpat_x_assum `!k u s u' s'. _`
    (qspecl_then [`SUC k`,`u`,`s`,`u'`,`s'`] mp_tac) >>
  simp[]
QED

Theorem o2_walk_input:
  ^o2_walk_input
Proof
  rpt gen_tac >> strip_tac >>
  `walk_input_invariant unit (init_ir_supply unit)` by gvs[] >>
  drule_all run_stages_walk_input >> strip_tac >>
  drule_all o2_pruned_walk_input >> strip_tac >>
  first_x_assum drule >>
  fs[reachable_ctx_def, prune_unit_fcg_unreachable_def]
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
  gvs[replace_unique_function_def, no_ctor_empty_label_map,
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

Theorem o1_value_label_sites[local]:
  label_positions_ok inst /\ inst.inst_opcode <> PHI /\
  MEM (Label l) (inst_value_operands inst) ==>
  MEM (Label l) inst.inst_operands /\ (l = "code_end" \/ l = "runtime_begin")
Proof
  Cases_on `inst.inst_opcode` >>
  simp[label_positions_ok_def, inst_value_operands_def] >> strip_tac >>
  gvs[CasePreds ["list", "operand"], EVERY_MEM, is_label_operand_def] >>
  res_tac >> gvs[is_label_operand_def] >>
  Cases_on `inst.inst_operands` >>
  gvs[DISJ_IMP_THM, FORALL_AND_THM, is_label_operand_def]
QED

Theorem o1_source_label_space[local]:
  o1_source_unit_ok unit ==>
  (!l. reserved_label l ==> ~MEM l (unit_label_namespace unit)) /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
     inst.inst_opcode <> DJMP /\ inst.inst_opcode <> PHI /\ label_positions_ok inst)
Proof
  strip_tac >>
  `!fn. MEM fn unit.cu_context.ctx_functions ==> fn_shape_ok fn` by
    fs[o1_source_unit_ok_def, unit_shape_ok_def, EVERY_MEM] >>
  conj_tac
  >- (simp[fn_labels_def, MEM_MAP, PULL_EXISTS] >>
      fs[fn_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `inst_shape_ok inst` by
    (res_tac >> fs[fn_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  `raw_opcode_ok inst.inst_opcode \/ inst.inst_opcode = SETFMP` by
    (fs[o1_source_unit_ok_def, EVERY_MEM] >> metis_tac[]) >>
  fs[inst_shape_ok_def, raw_opcode_ok_def] >> gvs[]
QED

Theorem lowered_linear_data_facts:
  ^lowering_succeeds deploy mods exps rp runtime_bc unit /\ o1_source_unit_ok unit ==>
  unit_data_refs_ok unit /\ unit_data_label_refs unit = [] /\
  EVERY (\ds. ~isPREFIX "inl" ds.ds_label) unit.cu_data_segment
Proof
  strip_tac >> drule o1_source_label_space >> strip_tac >>
  `~MEM "code_end" (unit_label_namespace unit) /\
   ~MEM "revert" (unit_label_namespace unit) /\
   ~MEM "runtime_begin" (unit_label_namespace unit)` by
    (rpt conj_tac >> qpat_assum `!l. reserved_label l ==> _` irule >>
     simp[reserved_label_def]) >>
  `!l. ctx_djmp_listed unit.cu_context l ==> F` by
    (simp[ctx_djmp_listed_def] >> metis_tac[]) >>
  `!fn inst l. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
     MEM (Label l) (inst_value_operands inst) ==>
     MEM (Label l) inst.inst_operands /\ (l = "code_end" \/ l = "runtime_begin")` by
    metis_tac[o1_value_label_sites] >>
  Cases_on `deploy` >> gvs[Excl "MEM_unit_label_namespace"]
  >- (`unit.cu_data_segment =
         [<|ds_label := "runtime_begin"; ds_items := [DataBytes runtime_bc]|>]` by
        (qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
         simp[lower_vyper_deploy_unit_mods_def] >>
         pairarg_tac >> simp[] >> pairarg_tac >> simp[bool_case_eq] >>
         strip_tac >> drule_then ACCEPT_TAC run_deploy_lowering_data) >>
      simp[unit_data_refs_ok_def, unit_data_label_refs_def,
           data_section_label_refs_def, data_item_label_refs_def,
           isPREFIX_THM, Excl "MEM_unit_label_namespace"] >>
      metis_tac[]) >>
  `unit.cu_data_segment = []` by
    (qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
     simp[lower_vyper_runtime_unit_mods_def] >>
     pairarg_tac >> simp[bool_case_eq] >> strip_tac >> gvs[] >>
     metis_tac[run_grouped_lowering_data_empty, run_lowering_data_empty]) >>
  `!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
     ~MEM (Label "runtime_begin") inst.inst_operands` by
    (rpt strip_tac >> drule_all (Q.INST [`source_checks` |-> `({"runtime_begin"}, F)`]
      lower_vyper_runtime_unit_label_checks_mods) >>
     simp[source_inst_ok_def, rb_operand_ok_legacy, rb_operand_ok_def, EVERY_MEM]) >>
  simp[unit_data_refs_ok_def, unit_data_label_refs_def, Excl "MEM_unit_label_namespace"] >>
  metis_tac[]
QED

Theorem lowered_unit_entry_and_call_targets:
  ^lowering_succeeds deploy mods exps rp runtime_bc unit ==>
  unit.cu_context.ctx_entry = SOME (if deploy then "__deploy" else "__entry") /\
  wf_invoke_targets unit.cu_context
Proof
  Cases_on `deploy` >> simp[]
  >- (simp[lower_vyper_deploy_unit_mods_def] >>
      pairarg_tac >> simp[] >> pairarg_tac >> simp[bool_case_eq] >> strip_tac >>
      qpat_x_assum `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
      simp[run_deploy_lowering_def] >> pairarg_tac >>
      simp[AllCaseEqs()] >> strip_tac >>
      gvs[extract_context_with_internals_def, install_immutable_reservation_def,
          mk_venom_context_def, AllCaseEqs()] >>
      metis_tac[lowering_context_ok_integrity]) >>
  simp[lower_vyper_runtime_unit_mods_def] >>
  pairarg_tac >> simp[bool_case_eq] >> strip_tac >> gvs[]
  >- (qpat_x_assum `run_grouped_lowering _ _ _ _ _ = _` mp_tac >>
      simp[run_grouped_lowering_def] >> pairarg_tac >>
      simp[AllCaseEqs()] >> strip_tac >>
      gvs[extract_context_with_internals_def, mk_venom_context_def, AllCaseEqs()] >>
      metis_tac[lowering_context_ok_integrity]) >>
  metis_tac[run_lowering_entry, run_lowering_context_ok, lowering_context_ok_integrity]
QED

Theorem lowered_unit_add_label_first:
  ^lowering_succeeds deploy mods exps rp runtime_bc unit /\ o1_source_unit_ok unit ==>
  EVERY (\fn. ^o2_walk_add_label_first fn) unit.cu_context.ctx_functions
Proof
  strip_tac >> drule o1_source_label_space >> strip_tac >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  `label_positions_ok inst` by metis_tac[] >>
  `l = "code_end"` by
    (Cases_on `op` >> gvs[label_positions_ok_def, is_label_operand_def]) >>
  `source_inst_ok ({"code_end"}, F) inst` by
    (Cases_on `deploy` >> fs[] >>
     metis_tac[lower_vyper_runtime_unit_label_checks_mods,
               SIMP_RULE (srw_ss()) [] (Q.INST [`checks` |-> `({"code_end"}, F)`]
                 lower_vyper_deploy_unit_label_checks_mods)]) >>
  gvs[source_inst_ok_def, rb_operand_ok_for_def]
QED

Triviality data_label_operand_space:
  unit_data_refs_ok unit /\
  EVERY (\ds. ~isPREFIX "inl" ds.ds_label) unit.cu_data_segment /\
  MEM fn unit.cu_context.ctx_functions /\ MEM g unit.cu_context.ctx_functions /\
  MEM inst (fn_insts fn) /\ fn_data_label_operand inst l ==>
  ~MEM l (fn_labels g) /\ ~isPREFIX "inl" l
Proof
  strip_tac >>
  `MEM (Label l) (inst_value_operands inst)` by
    (fs[fn_data_label_operand_def] >> gvs[inst_value_operands_def]) >>
  fs[unit_data_refs_ok_def, Excl "MEM_unit_label_namespace"] >>
  qpat_x_assum `!fn inst l. _ ==> ~MEM l (unit_label_namespace unit) /\ _`
    (qspecl_then [`fn`,`inst`,`l`] mp_tac) >> simp[] >> strip_tac >>
  gvs[fn_data_label_operand_def, reserved_label_def, EVERY_MEM] >> metis_tac[]
QED

Theorem o2_inline_input_shape:
  ^o2_inline_input_shape
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `C = unit.cu_context` >> qabbrev_tac `R = reachable_ctx C` >>
  `!fn. MEM fn R.ctx_functions ==> MEM fn C.ctx_functions` by
    simp[Abbr `R`, reachable_ctx_def, MEM_FILTER] >>
  `R.ctx_entry = C.ctx_entry` by simp[Abbr `R`, reachable_ctx_def] >>
  `!fn. MEM fn C.ctx_functions ==> wf_function fn /\
     fn_defs_reach_uses fn /\ fn_phis_cover_preds fn` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, o1_fn_row_def,
        make_ssa_input_ok_def, EVERY_MEM] >> metis_tac[]) >>
  `!fn. MEM fn R.ctx_functions ==> opaque_use_ok fn /\ retpc_shape_ok fn` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, o2UnitShapeDefsTheory.fn_shape_ok_at_def, EVERY_MEM] >>
     metis_tac[]) >>
  fs[walk_input_invariant_def, Excl "MEM_unit_label_namespace"] >>
  qpat_x_assum `Abbrev (R = reachable_ctx C)` (fn th =>
    simp[inliner_shape_ok_at_def, SYM (REWRITE_RULE[markerTheory.Abbrev_def] th), EVERY_MEM]) >>
  rpt conj_tac
  >- fs[o1_ctx_shape_at_def]
  >- fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]
  >- (rpt strip_tac >> fs[EVERY_FLAT, EVERY_MAP, EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
      metis_tac[])
  >- (rpt strip_tac >> fs[EVERY_MEM] >> metis_tac[])
  >- (rpt strip_tac >>
      `MEM other.fn_name (fn_labels other)` by
        (`fn_entry_label other = SOME other.fn_name` by
           (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def,
               o2UnitShapeDefsTheory.fn_shape_ok_at_def, EVERY_MEM] >> metis_tac[]) >>
         pop_assum mp_tac >> Cases_on `other.fn_blocks` >>
         simp[fn_entry_label_def, entry_block_def, fn_labels_def] >> metis_tac[]) >>
      metis_tac[unit_labels_wf_namespace, unit_distinct_function_labels])
  >- (fs[unit_invoke_targets_def, fn_invoke_targets_def, fcg_scan_function_def,
          mem_get_invoke_targets, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[])
  >- metis_tac[]
  >- metis_tac[]
  >- (rpt gen_tac >> strip_tac >>
      `MEM fn C.ctx_functions /\ MEM g C.ctx_functions` by metis_tac[] >>
      fs[Abbr `C`] >>
      metis_tac[SIMP_RULE (srw_ss()) [] data_label_operand_space])
QED

Theorem o2_pin_walk_dret_row:
  !rp unit supply out supply'.
    walk_input_invariant unit supply /\ ^o2_pin_walk_rows 2 unit /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      unit supply = SOME (out,supply') ==>
    walk_input_invariant out supply' /\ ^o2_pin_walk_rows 3 out
Proof
  BETA_TAC >> simp[] >> rpt gen_tac >> strip_tac >>
  `EVERY no_dret unit.cu_context.ctx_functions` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
     metis_tac[]) >>
  drule_all dret_desugar_mapped_identity >> strip_tac >> gvs[] >>
  conj_tac
  >- (mp_tac (BETA_RULE (Q.SPECL [`out`,`supply`] o2_inline_input_shape)) >>
      simp[] >> metis_tac[]) >>
  fs[reachable_ctx_def, MEM_FILTER, o1_fn_row_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem o2_pin_walk_inline_suffix:
  !rp threshold unit supply pre pre_supply entry.
    walk_input_invariant unit supply /\ ^o2_pin_walk_rows 3 unit /\
    EVERY (icf_outputs_single_def {DALLOCA})
      (reachable_ctx unit.cu_context).ctx_functions /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
                ^o2_walk_add_label_first fn) unit.cu_context.ctx_functions /\
    run_pipeline_stages rp [PS_InlineFunctions threshold; PS_DiscardAnalyses]
      unit supply = SOME (pre,pre_supply) /\
    pre.cu_context.ctx_entry = SOME entry /\
    reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) ==>
    ?walk names.
      walk = prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context) /\
      names = fcg_postorder (fcg_analyze pre.cu_context) entry /\
      o1_ctx_shape_at ShapeO2 walk.cu_context /\
      unit_labels_wf walk /\ unit_data_refs_ok walk /\ ir_supply_inst_ok pre_supply /\
      EVERY ^o2_walk_row_zero_draft walk.cu_context.ctx_functions /\
      ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names walk.cu_context)) /\
      callee_first names walk.cu_context.ctx_functions
Proof
  BETA_TAC >> simp[run_pipeline_stages_def, AllCaseEqs(),
    Excl "isPREFIX", Excl "isPREFIX_def", Excl "isPREFIX_THM"] >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  drule_all o2_inline_walk_input_carry >> strip_tac >>
  `EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
     (reachable_ctx unit.cu_context).ctx_functions` by
    (simp_tac bool_ss [EVERY_MEM, EVERY_APPEND] >>
     fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >>
     metis_tac[MEM_unit_label_namespace]) >>
  `pre.cu_context = function_inliner_ctx threshold unit.cu_context` by
    gvs[run_pipeline_stage_def] >>
  `inliner_shape_ok_at ShapeO2 pre.cu_context` by
    metis_tac[function_inliner_ctx_shape_o2] >>
  `EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
     pre.cu_context.ctx_functions` by
    (drule_at (Pat `run_pipeline_stage _ _ _ _ = _`) run_inline_stage_selected_opcodes >>
     disch_then (qspec_then `\op. op <> PHI` mp_tac) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `EVERY ^o2_walk_add_label_first pre.cu_context.ctx_functions` by
    (drule_at (Pat `run_pipeline_stage _ _ _ _ = _`) run_inline_stage_add_label_first >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `EVERY param_layout_ok (reachable_ctx pre.cu_context).ctx_functions` by
    (qpat_assum `inliner_shape_ok_at ShapeO2 pre.cu_context`
       (mp_tac o SIMP_RULE bool_ss [inliner_shape_ok_at_def, LET_THM, EVERY_MEM]) >>
     simp_tac bool_ss [EVERY_MEM] >> metis_tac[]) >>
  `EVERY ^o2_walk_row_zero_draft (reachable_ctx pre.cu_context).ctx_functions` by
    (simp_tac bool_ss [EVERY_MEM] >> BETA_TAC >> gen_tac >> strip_tac >>
     `MEM fn pre.cu_context.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
     `param_layout_ok fn` by fs[EVERY_MEM] >>
     `EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks)` by
       (qpat_x_assum `param_layout_ok fn` mp_tac >>
        Cases_on `fn.fn_blocks` >> simp[param_layout_ok_def]) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  mp_tac (BETA_RULE (SIMP_RULE bool_ss [] (Q.SPECL
    [`pre`, `pre_supply`, `entry`, `fcg_analyze pre.cu_context`,
     `prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)`,
     `fcg_postorder (fcg_analyze pre.cu_context) entry`] o2_pruned_walk_input))) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  strip_tac >> gvs[prune_unit_fcg_unreachable_def, reachable_ctx_def]
QED
