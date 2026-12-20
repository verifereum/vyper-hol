Theory o2WalkInputRankStatements
Ancestors
  o2WalkInputInvariant venomPipelineRunner venomPassDispatcher fcgDefs
  o2FunctionInlinerContract icfOutputsSingle cfgTransform paramLayout list string
  functionInlinerSnapshotFoldShape functionInlinerSiteShape functionInlinerOrigin
  fmpAnalysisProps venomWf venomInst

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

val _ =
  case free_vars o2_pre_inline_stage_rank of
    [] => ()
  | vars => raise Fail ("Unbound names: " ^ String.concatWith ", " (map (fst o dest_var) vars));

Theorem o2_inline_discard_rank:
  !rp threshold unit supply out supply' (rank : string -> num).
    inliner_shape_ok_at ShapeO2 unit.cu_context /\
    EVERY (icf_outputs_single_def {DALLOCA})
      (reachable_ctx unit.cu_context).ctx_functions /\
    EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
      (reachable_ctx unit.cu_context).ctx_functions /\
    (!caller callee. fn_directly_calls (reachable_ctx unit.cu_context) caller callee ==>
                     rank callee < rank caller) /\
    run_pipeline_stages rp [PS_InlineFunctions threshold; PS_DiscardAnalyses]
      unit supply = SOME (out,supply') ==>
    !caller callee. fn_directly_calls (reachable_ctx out.cu_context) caller callee ==>
                    rank callee < rank caller
Proof
  (* o2_pre_inline_single_writers supplies the DALLOCA premise.
     lowered_unit_no_inl_vars and o2_pre_inline_output_names cover variables,
     with fn_all_vars_every_of_outputs. o2_inline_input_no_inl_fn_names
     covers function names.
     The label clause of o2_lowered_inline_support covers the namespace. *)
  simp[run_pipeline_stages_def, AllCaseEqs(), Excl "EVERY_APPEND",
    Excl "isPREFIX", Excl "isPREFIX_def", Excl "isPREFIX_THM"] >>
  rpt gen_tac >> strip_tac >>
  `out.cu_context = function_inliner_ctx threshold unit.cu_context` by
    gvs[run_pipeline_stage_def] >>
  asm_rewrite_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`R` |-> `\ctx.
     !caller callee. fn_directly_calls ctx caller callee ==> rank callee < rank caller`,
     `C` |-> `unit.cu_context`, `threshold` |-> `threshold`]
     function_inliner_ctx_reachable_invariant_o2)) >>
  simp_tac bool_ss [] >> impl_tac
  >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `fn_directly_calls _ _ _`
        (strip_assume_tac o REWRITE_RULE [fn_directly_calls_def]) >>
      rename1 `lookup_function caller _ = SOME fn` >>
      `MEM fn (reachable_ctx (A with ctx_functions := fs)).ctx_functions /\
       fn.fn_name = caller` by metis_tac[lookup_function_MEM, lookup_function_name] >>
      drule_all inline_at_site_call_origin_at >> strip_tac >>
      qpat_assum `!caller callee. fn_directly_calls (reachable_ctx A) caller callee ==> _`
        (mp_tac o MATCH_MP (SPEC_ALL inliner_call_path_rank)) >>
      gvs[] >> metis_tac[]) >>
  simp[]
QED
