(* General tuple assignment simulation. *)
Theory stmtSimAssignTupleTargets
Ancestors
  exprSimDefs exprSimProps exprSimStack exprOperandVar loweringPosts stmtSimDefs stmtSimProps
  stmtSimForced gasSummaryCompose fragGasMode
  tupleAssignParts tupleTargetStoreRun tupleTargetStoreProps tupleTargetStoreAbort tupleAssignPrefix
  tupleStageProps tupleLocalStoreProps stmtSimReturn stmtSimAssignTuple 
   exprLowering exprLoweringProps fragExec loweringSlice compileEnv loweringStateRelDefs freshWrites
  vyperInterpreter vyperState vyperValue vyperTyping vyperTypeDefaults valueEncoding stmtLowering
  list rich_list finite_map stmtSimDecl stmtSimDeclMem
  gasOutcome gasStorage vyperStorageFootprint
Libs
  monadsyntax

(* Off the storage domain no horizon is valid, so the storage maps can't be
   read off the state relation; a framed source then keeps the trace bad. *)
Theorem stmt_frag_storage_maps_intro:
  storage_trace_frame source /\
  (storage_vars_rel cenv cx /\ transient_vars_rel cenv cx ==>
     stmt_frag ctx func cx lctx RetQ cenv m source es) ==>
  stmt_frag ctx func cx lctx RetQ cenv m source es
Proof
  strip_tac >> rw[stmt_frag_def, stmt_framed_frag_def] >>
  reverse (Cases_on `storage_trace_domain cx st0 es.storage_trace`)
  >- (rw[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      rw[gas_bad_storage_at_def] >>
      qmatch_goalsub_abbrev_tac `source st1` >>
      `~storage_trace_domain cx st0 st1.storage_trace` by simp[Abbr `st1`] >>
      Cases_on `source st1` >> simp[] >>
      metis_tac[storage_trace_frame_preserves_bad_domain]) >>
  `storage_vars_rel cenv cx /\ transient_vars_rel cenv cx` by
    (fs[storage_trace_domain_def] >>
     qpat_x_assum `!H. valid_horizon _ _ H _ ==> _` drule >>
     simp[stmt_state_rel_def, state_rel_def]) >>
  qpat_x_assum `_ /\ _ ==> stmt_frag _ _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [stmt_frag_def, stmt_framed_frag_def]) >>
  simp[] >> disch_then drule >> simp[]
QED

Theorem tuple_target_aligned_sizes:
  !cenv cx g ty tv.
    tuple_target_aligned cenv cx g ty tv ==>
    evaluate_type (get_tenv cx) ty = SOME tv /\
    type_memory_bytes cenv ty = type_memory_size tv /\
    0 < type_memory_size tv
Proof
  rpt gen_tac >> simp[tuple_target_aligned_def] >> strip_tac
  >- gvs[]
  >- (drule_all word_type_sizes >>
      disch_then (qspec_then `cenv` strip_assume_tac) >> simp[])
  >> drule_all word_type_sizes >>
  disch_then (qspec_then `cenv` strip_assume_tac) >> simp[]
QED
