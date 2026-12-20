(* Scratch: lowered variable names, the O2 row's no-alloca_ conjunct up to
   Mem2Var's input, and the inliner's no-inl name clauses.
   Statements only.

   Facts 3b's proof cites, all at walk-input head 28b17b2731:
   - inliner shape at the inline stage's input: o2_inline_input_shape
     (o2WalkInputStatements:829), from inline_support and the no-PHI fact
     o2_pre_inline_pin_opcodes (o2PreInlineAddOrder:77);
   - DALLOCA single definition on the reachable functions:
     o2_pre_inline_single_writers (o2PreWalkSingleWriters:268);
   - 3a's site premise: its label half is inline_support's second conjunct
     (no "inl" prefix in unit_label_namespace), its variable half the third
     (no "inl" prefix in fn_all_vars of reachable functions); its id half
     holds by inliner_initial_id_bound. 2c/2d cover function names only.
   Not theorems at that head: o2_lowered_inline_support (:194),
   o2_simplify_cfg_inline_support (:203) and o2_forwarding_inline_support
   (:217) are statement terms owned by the walk-input worker. Here 1 and
   2a-2d are cheats; 56bc338cf9 proves 1, and 2a-2d from it. *)
Theory o2LoweredNamesScratch
Ancestors
  compileUnit irSupply cfgTransform venomPassSchedule venomPipelineRunner
  fcgPruning fcgDefs functionInlinerContract o2FunctionInlinerContract
  functionInlinerSiteInv icfOutputsSingle vyperTypeContract venomCompilerWf
  string list

val lowering_succeeds = ``\deploy mods exps rp runtime_bc unit.
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME (unit : compilation_unit)``

val o2_pre_walk_stages = ``\threshold.
  [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
   PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                    CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
   PS_MapFunctions [CFP_Simple VP_DretDesugar];
   PS_InlineFunctions threshold;
   PS_DiscardAnalyses]``

(* The O2 row's fourteenth conjunct, for one function. *)
val no_alloca_names = ``\fn. EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars fn)``

(* 1. Every output and Var operand the lowering emits is "%" and a decimal:
   fresh_var (compileEnv:588) is the lowering's only variable source. *)
Theorem lowered_unit_var_names:
  !deploy mods exps rp runtime_bc unit.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit ==>
    EVERY (\v. ?n. v = "%" ++ toString n) (unit_ir_vars unit)
Proof
  cheat
QED

(* 2a. Row conjunct 14 on every lowered function. *)
Theorem lowered_unit_no_alloca_names:
  !deploy mods exps rp runtime_bc unit.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit ==>
    EVERY ^no_alloca_names unit.cu_context.ctx_functions
Proof
  cheat
QED

(* 2b. inline_support's variable clause on every lowered function;
   fn_all_vars_in (cfgTransformProps:60) gives inliner_input_guard's two
   variable conjuncts from it. *)
Theorem lowered_unit_no_inl_vars:
  !deploy mods exps rp runtime_bc unit.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit ==>
    EVERY (\fn. EVERY (\v. ~isPREFIX "inl" v) (cfgTransform$fn_all_vars fn))
      unit.cu_context.ctx_functions
Proof
  cheat
QED

(* 2c. inliner_input_guard's function-name conjunct: the lowering names a
   function by its entry label or internal_fn_label (compileEnv:180). *)
Theorem lowered_unit_no_inl_fn_names:
  !deploy mods exps rp runtime_bc unit.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit ==>
    EVERY (\fn. ~isPREFIX "inl" fn.fn_name) unit.cu_context.ctx_functions
Proof
  cheat
QED

(* 2d. 2c at the inliner's input: the first three pre-walk stages keep
   ctx_fn_names (run_pipeline_stage_structural, venomPipelineRunnerProps:114),
   and ctx_fn_names is MAP fn_name. *)
Theorem o2_inline_input_no_inl_fn_names:
  !deploy mods exps rp runtime_bc unit u s.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar]] unit
      (init_ir_supply unit) = SOME (u,s) ==>
    EVERY (\fn. ~isPREFIX "inl" fn.fn_name) u.cu_context.ctx_functions
Proof
  cheat
QED

(* 3a. Each pre-walk stage keeps conjunct 14. At the inline stage the
   splice writes the callee's i-th return value to EL i of the INVOKE's
   outputs, so the stage's input carries the inliner shape (its return-arity
   clause) and the loop invariant's two side premises, the site premise at
   the start state function_inliner_ctx builds. *)
Theorem o2_pre_walk_stage_no_alloca_names:
  !rp threshold stage unit supply unit' supply'.
    MEM stage (^o2_pre_walk_stages threshold) /\
    run_pipeline_stage rp stage unit supply = SOME (unit',supply') /\
    EVERY ^no_alloca_names unit.cu_context.ctx_functions /\
    (stage = PS_InlineFunctions threshold ==>
     inliner_shape_ok_at ShapeO2 unit.cu_context /\
     inliner_site_fresh unit.cu_context
       <| is_inline_count := 0; is_label_counter := 0;
          is_next_inst_id := FOLDL (\n id. MAX n (SUC id)) 0
            (FLAT (MAP fn_ir_inst_ids unit.cu_context.ctx_functions)) |> /\
     EVERY (icf_outputs_single_def {DALLOCA})
       (reachable_ctx unit.cu_context).ctx_functions) ==>
    EVERY ^no_alloca_names unit'.cu_context.ctx_functions
Proof
  cheat
QED

(* 3b. Row zero's conjunct 14 on the pruned walk input: 2a, 3a at each
   stage, MEM_prune_unit_fcg_unreachable_functions (fcgPruning:41).
   o2_inline_input_shape (o2WalkInputStatements) supplies the inliner shape
   at the inline stage's input. *)
Theorem o2_walk_input_no_alloca_names:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\
    unit_wf unit /\
    run_pipeline_stages rp (^o2_pre_walk_stages threshold) unit
      (init_ir_supply unit) = SOME (pre,supply) ==>
    EVERY ^no_alloca_names
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context.ctx_functions
Proof
  cheat
QED
