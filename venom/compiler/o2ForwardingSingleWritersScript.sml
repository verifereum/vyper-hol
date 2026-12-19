Theory o2ForwardingSingleWriters
Ancestors
  cfgTransform icfOutputsSingle internalReturnCopyFwdAddOrder list mappedFnProperty
  readonlyInvokeCopyFwdLabels rich_list passSharedList unitLabelMap venomFnInstsProofs venomFnScheduleRunner
  venomInst venomInstIdsProps venomPassDispatcher venomPipelineRunner venomWf

val writers_with_distinct_ids = ``\fn.
  fn_inst_ids_distinct fn /\ icf_outputs_single_def {DALLOCA} fn``

Triviality relabel_writers_with_distinct_ids:
  ^writers_with_distinct_ids fn ==> ^writers_with_distinct_ids (subst_label_map_fn labels fn)
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- fs[fn_inst_ids_distinct_def, subst_label_map_fn_def, subst_label_map_block_def,
        subst_label_map_inst_def, MAP_MAP_o, combinTheory.o_DEF] >>
  irule icf_outputs_single_def_list_rel >> qexists_tac `fn` >> simp[] >>
  simp[fn_insts_def, fn_insts_blocks_flat, subst_label_map_fn_def] >>
  irule list_rel_flat >>
  simp[LIST_REL_MAP1, LIST_REL_MAP2] >> irule LIST_REL_refl >> gen_tac >> strip_tac >>
  simp[subst_label_map_block_def, LIST_REL_MAP2] >>
  irule LIST_REL_refl >> simp[subst_label_map_inst_def]
QED

Triviality forwarding_passes_writers:
  ^writers_with_distinct_ids f /\
  run_configured_fn_pass_fold execute_configured_fn_pass rp
    [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]
    unit s f [] [] = SOME (g,labels,relabels,s') ==>
  ^writers_with_distinct_ids g
Proof
  simp[run_configured_fn_pass_fold_def, execute_configured_fn_pass_def,
       fn_pass_output_def, resolve_label_map_def, resolve_label_entries_def,
       AllCaseEqs()] >>
  disch_then strip_assume_tac >> gvs[] >>
  qmatch_goalsub_abbrev_tac `ricf_transform_function _ _ _ mid` >>
  `fn_inst_ids_distinct mid /\ icf_outputs_single_def {DALLOCA} mid` by
    simp[Abbr `mid`, ircf_transform_function_inst_ids_distinct,
         ircf_transform_function_single_writers] >>
  mp_tac (Q.INST [`ops` |-> `{DALLOCA}`, `fn` |-> `mid`,
    `fn_meta` |-> `icf_fn_meta_of observed'.cu_context`,
    `ctx_fns` |-> `observed'.cu_context.ctx_functions`,
    `rma` |-> `readonly_mem_analyze observed'.cu_context`]
    ricf_transform_function_single_writers_and_ids) >> simp[]
QED

Theorem o2_forwarding_stage_single_writers:
  EVERY ^writers_with_distinct_ids unit.cu_context.ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions
      [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit s = SOME (out,s') ==>
  EVERY ^writers_with_distinct_ids out.cu_context.ctx_functions
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `^writers_with_distinct_ids`,
    `passes` |-> `[CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]`]
    run_pipeline_stage_preserves_fn_every) >>
  BETA_TAC >> simp[] >> impl_tac >-
    (conj_tac
     >- (rpt gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE forwarding_passes_writers)) >>
     rpt gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE relabel_writers_with_distinct_ids)) >>
  simp[]
QED
