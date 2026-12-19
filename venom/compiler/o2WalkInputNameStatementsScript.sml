Theory o2WalkInputNameStatements
Ancestors
  cfgTransform cfgWf compileUnit list o2PassContract o2UnitShapeDefs
  o2WalkInputInvariant string venomInst venomPassDispatcher venomPipelineRunner
  venomWf

val function_outputs_every = ``\P fn.
  EVERY (\i. EVERY P i.inst_outputs) (fn_insts fn)``

val unit_outputs_every = ``\P (unit : compilation_unit).
  EVERY (^function_outputs_every P) unit.cu_context.ctx_functions``

val lower_vyper_unit_output_names = ``
  !deploy mods exps rp runtime_bc unit.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    ^unit_outputs_every (isPREFIX "%") unit``

val fn_all_vars_every_of_outputs = ``
  !P fn.
    all_reachable fn /\ fn_defs_reach_uses fn /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
    ^function_outputs_every P fn ==>
    EVERY P (cfgTransform$fn_all_vars fn)``

val o2_pre_inline_output_names = ``
  !P rp unit supply out supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    ^unit_outputs_every P unit /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar]]
      unit supply = SOME (out,supply') ==>
    ^unit_outputs_every P out``

val _ =
  List.app (fn (name, statement) =>
    if null (free_vars statement) then ()
    else raise Fail ("Unbound names in " ^ name ^ ": " ^
                     String.concatWith ", " (map term_to_string (free_vars statement))))
  [("function_outputs_every", function_outputs_every),
   ("unit_outputs_every", unit_outputs_every),
   ("lower_vyper_unit_output_names", lower_vyper_unit_output_names),
   ("fn_all_vars_every_of_outputs", fn_all_vars_every_of_outputs),
   ("o2_pre_inline_output_names", o2_pre_inline_output_names)]
