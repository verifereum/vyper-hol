Theory o2WalkInputRankStatements
Ancestors
  o2WalkInputInvariant venomPipelineRunner venomPassDispatcher fcgDefs
  o2FunctionInlinerContract icfOutputsSingle cfgTransform paramLayout list string

val reachable_calls_decrease = ``\(ctx : venom_context) (rank : string -> num).
  !caller callee. fn_directly_calls (reachable_ctx ctx) caller callee ==>
    rank callee < rank caller``;

val o2_pre_inline_stage_rank = ``
  !rp passes unit supply out supply' rank.
    MEM passes
      [[CFP_Simple VP_SimplifyCFG];
       [CFP_Simple VP_InternalReturnCopyForwarding;
        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       [CFP_Simple VP_DretDesugar]] /\
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    ^reachable_calls_decrease unit.cu_context rank /\
    run_pipeline_stage rp (PS_MapFunctions passes) unit supply =
      SOME (out,supply') ==>
    ^reachable_calls_decrease out.cu_context rank``;

val o2_inline_discard_rank = ``
  !rp threshold unit supply out supply' rank.
    inliner_shape_ok_at ShapeO2 unit.cu_context /\
    EVERY (icf_outputs_single_def {DALLOCA})
      (reachable_ctx unit.cu_context).ctx_functions /\
    EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
      (reachable_ctx unit.cu_context).ctx_functions /\
    ^reachable_calls_decrease unit.cu_context rank /\
    run_pipeline_stages rp [PS_InlineFunctions threshold; PS_DiscardAnalyses]
      unit supply = SOME (out,supply') ==>
    ^reachable_calls_decrease out.cu_context rank``;

val _ =
  case List.concat (map free_vars [o2_pre_inline_stage_rank, o2_inline_discard_rank]) of
    [] => ()
  | vars => raise Fail ("Unbound names: " ^ String.concatWith ", " (map (fst o dest_var) vars));
