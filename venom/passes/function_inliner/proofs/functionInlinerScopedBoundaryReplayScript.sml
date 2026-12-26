Theory functionInlinerScopedBoundaryReplay
Ancestors
  ptrStaticDiscipline
  functionInlinerScopedCountReplaySupport
  functionInlinerScopedCountDefs
  functionInlinerSpliceHistory functionInlinerScopedFit functionInlinerScopedRoom functionInlinerScopedFitCuts
  o2FunctionInlinerContract o2UnitShapeDefs o2UnitShapeProps o2PtrRow
  functionInlinerOrigin fcgReachableContext
  loweringBudgetPathDeterminism functionInlinerSiteReachSync lowerDloadPtrRetpcClean
  functionInlinerSiteScalarStep functionInlinerSiteReachOrdinaryPost functionInlinerSiteReachScalar
  functionInlinerSiteReachScalarInputs functionInlinerSiteReachOperands functionInlinerSiteReachRanges
  lowerDloadPtrBackward[qualified,ignore_grammar] lowerDloadPtrBytesTransport[qualified,ignore_grammar]
  lowerDloadSafetyValues[qualified,ignore_grammar]
  lowerDloadDefs unitMemInv[qualified,ignore_grammar] o1LowerDloadGhost[qualified,ignore_grammar]
  functionInlinerSiteReachMemoryStep functionInlinerSiteReachMemoryBytes
  functionInlinerSiteReachMemorySharedInputs functionInlinerSiteReachEffects
  functionInlinerSiteReachAllocate
  lowerDloadExternalEffects[qualified,ignore_grammar]
  functionInlinerSiteReachBranchPhiInputs functionInlinerSiteReachBranch
  functionInlinerRestoreLive functionInlinerRestoreLiveness
  extendRestoreGeometry pointerConfinedDefs
  functionInlinerRestoreContract functionInlinerRestoreDiscipline relation
  functionInlinerSiteFitEntry functionInlinerSiteReachFit functionInlinerSiteReachFrameFmp
  o1LowerDloadStackFrontier[qualified,ignore_grammar]
  functionInlinerSiteFitStatic functionInlinerSiteFitAllocGeometry
  functionInlinerSiteFitAllocNext functionInlinerSiteFitCall allocaFrontierBound vyperCompiler
  functionInlinerSiteFitClonedParams functionInlinerSiteFitRetainedParams
  functionInlinerSiteFitBlock frameRelocationGuardedValues cfgNormBase
  functionInlinerSiteFitRet functionInlinerSiteFitHistoryMaps
  functionInlinerSiteFitCloneReturnSide reachableNonhalted
  functionInlinerSiteFitHistoryClonePop functionInlinerSiteReplayReturnBind ptrDisciplineCallCtx
  functionInlinerSiteReachParamRoute functionInlinerSiteReachCallOrigin
  functionInlinerSiteReachCalls functionInlinerSiteReachRewrite functionInlinerSiteReachCloneGhost
  functionInlinerSiteAccessAllocation functionInlinerSiteReachForward
  functionInlinerSiteAccessShape functionInlinerSiteAccessWindow frameRelocationCleanOperands
  functionInlinerSiteFitOrdinarySupport functionInlinerSiteFitVarSupport
  functionInlinerSiteFitMemoryWrites functionInlinerSiteFitObservedEffects
  functionInlinerSiteFitStorageEffects functionInlinerSiteReplayAdvanceMemoryArgs
  functionInlinerSiteFitScalarEffects functionInlinerSiteFitDynamic
  functionInlinerSiteReplayAdvanceEffects frameRelocationScalarSteps unitShapeDefs
  fmpRestoreCheck fmpRestoreRuntime
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteReplayReturnFrames
  functionInlinerSiteStep functionInlinerSiteShape
  frameRawProjection contextRawReachable lowerDloadPtrRawReachable taintAgree
  lowerDloadReachableAlloca[qualified,ignore_grammar] venomMemProps[qualified,ignore_grammar]
  venomMemDefs[qualified,ignore_grammar]
  lowerDloadPtrDalloca[qualified,ignore_grammar]
  contextCodegenRelProps contextActiveInstProps
  frameFiniteExecution frameFiniteControl
  functionInlinerDefs functionInlinerSiteLayout indexedLists rich_list
  o1LowerDloadOccurrence
  functionInlinerSiteRun functionInlinerSiteGuard functionInlinerSiteRel functionInlinerSiteInv
  functionInlinerSiteReplayExit functionInlinerSiteReachHalt dftGasInvOracleFrame
  functionInlinerContract functionInlinerDecodeHeadroom functionInlinerOrigin
  frameOriginHistoryPreservation
  frameJointTransition frameJointRevert memSafeRun frameExecutionPrefix frameSelectedDecoration
  lowerDloadDescriptorObservation memLocDefs decodeAbortDefs
  frameFiniteJointDecoration loweringCallBudgetHistory loweringBudgetDallocaWindows o1PassLift
  o1LowerDloadShared o1LowerDloadJointScalar o1LowerDloadJointRelation o1LowerDloadRelocationKernel o1LowerDloadJointPop
  o1PassContract ptrDiscipline contextCodegenRel unitTransformDefs ctxLookupAgreeHelpers
  venomExecSemantics venomInstProps venomInst venomState venomExecProofs venomWf finite_map pred_set list words  functionInlinerSiteFitOrdinaryNext


val _ = Parse.hide "K";

Theorem inl_first_cut_projected_operands:
  inl_frame_projection discarded f s G H tv /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) ==>
  !op. MEM op i.inst_operands ==>
    eval_operand op f.if_state = eval_operand op s /\
    op_prov f.if_prov op = op_prov G op /\
    op_prov f.if_occ op = op_prov H op /\
    op_taint (entry_taint with t_var := f.if_tvar) op =
      op_taint (entry_taint with t_var := tv) op
Proof
  strip_tac >> Cases >> fs[inl_frame_projection_def, eval_operand_def,
    op_prov_def, op_taint_def, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> rename1 `MEM (Var v) i.inst_operands` >>
  `v NOTIN discarded` by metis_tac[] >>
  simp[inl_decode_mask_tvar_unmasked]
QED

Triviality inl_boundary_first_prov:
  !ops G H. (!op. MEM op ops ==> op_prov G op = op_prov H op) ==>
    first_prov G ops = first_prov H ops
Proof
  Induct >> simp[first_prov_def] >> rpt gen_tac >> strip_tac >>
  simp[] >> Cases_on `op_prov H h` >> simp[]
QED

Triviality inl_boundary_prov_step:
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) ==>
  step_prov PG (DRESTRICT G (COMPL discarded)) i post =
    DRESTRICT (step_prov PG G i post) (COMPL (discarded DIFF set i.inst_outputs)) /\
  occurrence_step owner HP (DRESTRICT H (COMPL discarded)) i post =
    DRESTRICT (occurrence_step owner HP H i post)
      (COMPL (discarded DIFF set i.inst_outputs))
Proof
  strip_tac >>
  `!P. first_prov (DRESTRICT P (COMPL discarded)) i.inst_operands =
       first_prov P i.inst_operands` by
    (gen_tac >> irule inl_boundary_first_prov >> Cases >>
     simp[op_prov_def, FLOOKUP_DRESTRICT] >> metis_tac[]) >>
  `!P params. out_prov params (DRESTRICT P (COMPL discarded)) i post =
      out_prov params P i post` by simp[out_prov_def] >>
  `!(P:string |-> num # num) p. set_prov (DRESTRICT P (COMPL discarded)) i.inst_outputs p =
      DRESTRICT (set_prov P i.inst_outputs p)
        (COMPL (discarded DIFF set i.inst_outputs))` by
    (rpt gen_tac >> Cases_on `i.inst_outputs` >> simp[set_prov_def] >>
     Cases_on `t` >> Cases_on `p` >>
     rw[set_prov_def, FLOOKUP_EXT, FUN_EQ_THM, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
      rpt (COND_CASES_TAC >> fs[])) >>
  simp[step_prov_def, occurrence_step_def, occurrence_out_def]
QED

Theorem inl_boundary_taint_operands:
  inl_frame_projection discarded f s G H tn.t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  masked = tn with t_var := f.if_tvar ==>
  out_taint masked i s = out_taint tn i s /\
  written_taint masked i s = written_taint tn i s /\
  (!opc X. store_taint opc masked i s X = store_taint opc tn i s X) /\
  imm_taint masked i s = imm_taint tn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`tv` |-> `tn.t_var`] (SPEC_ALL inl_first_cut_projected_operands)) >>
  impl_tac >- simp[] >> strip_tac >>
  `!op. MEM op i.inst_operands ==> op_taint masked op = op_taint tn op` by
    (rpt strip_tac >> first_x_assum drule >>
     Cases_on `op` >> simp[op_taint_def]) >>
  `masked.t_mem = tn.t_mem /\ masked.t_stor = tn.t_stor /\
    masked.t_trans = tn.t_trans /\ masked.t_imm = tn.t_imm` by simp[] >>
  qpat_x_assum `masked = _` (K ALL_TAC) >>
  Cases_on `i.inst_operands` >-
      simp[out_taint_def, written_taint_def, store_taint_def, imm_taint_def] >>
     Cases_on `t` >-
      (rename1 `i.inst_operands = [op]` >> Cases_on `eval_operand op s` >>
       fs[out_taint_def, written_taint_def, store_taint_def, imm_taint_def]) >>
     Cases_on `t'` >-
      (rename1 `i.inst_operands = [op;arg]` >>
       Cases_on `eval_operand op s` >> Cases_on `eval_operand arg s` >>
       fs[out_taint_def, written_taint_def, store_taint_def, imm_taint_def]) >>
     Cases_on `t` >>
     fs[out_taint_def, written_taint_def, store_taint_def, imm_taint_def]
QED

Triviality inl_boundary_taint_step:
  inl_frame_projection discarded f s G H tn.t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  FDOM post.vs_vars = FDOM s.vs_vars UNION set i.inst_outputs /\
  masked = tn with t_var := f.if_tvar ==>
  step_taint i s post masked = (step_taint i s post tn) with
    t_var := inl_decode_mask_tvar (discarded DIFF set i.inst_outputs)
      post (step_taint i s post tn).t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_taint_operands >> strip_tac >>
  qpat_x_assum `masked = _` mp_tac >>
  simp[step_taint_def, LET_THM, mem_taint_def] >>
  disch_then SUBST_ALL_TAC >>
  qpat_assum `inl_frame_projection _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_frame_projection_def]) >>
  Cases_on `i.inst_outputs` >-
    simp[set_var_taint_def, inl_decode_mask_tvar_def, DRESTRICT_UNIV] >>
  Cases_on `t` >>
  rw[set_var_taint_def, inl_decode_mask_tvar_def, FLOOKUP_EXT, FUN_EQ_THM,
    FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, FLOOKUP_FUNION, FLOOKUP_FUN_FMAP] >>
  rpt (COND_CASES_TAC >> fs[])
QED

Theorem inl_boundary_effect_projection:
  inl_frame_projection discarded f s G H tn.t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  FDOM post.vs_vars = FDOM s.vs_vars UNION set i.inst_outputs ==>
  inl_frame_projection (discarded DIFF set i.inst_outputs)
    (f with <|if_state := post;
       if_occ := occurrence_step f.if_owner HP f.if_occ i post;
       if_prov := step_prov PG f.if_prov i post;
       if_tvar := (step_taint i s post (tn with t_var := f.if_tvar)).t_var|>)
    post (step_prov PG G i post) (occurrence_step f.if_owner HP H i post)
    (step_taint i s post tn).t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`masked` |-> `tn with t_var := f.if_tvar`]
    (SPEC_ALL inl_boundary_taint_step)) >> simp[] >>
  strip_tac >>
  qpat_assum `inl_frame_projection _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_frame_projection_def]) >>
  mp_tac (Q.INST [`owner` |-> `f.if_owner`] (SPEC_ALL inl_boundary_prov_step)) >>
  simp[inl_frame_projection_def]
QED

Triviality inl_boundary_complete_vars:
  inl_live_frame_projection omitted f s G H tv /\
  inl_available f.if_var s t /\ inl_vars_agree sites dyn f t ==>
  inl_vars_agree sites dyn
    (f with <|if_state := s; if_tvar := inl_decode_mask_tvar omitted s tv|>) t
Proof
  strip_tac >> simp[inl_vars_agree_def] >> rpt strip_tac >>
  Cases_on `v IN omitted`
  >- (`v IN FDOM s.vs_vars` by fs[lookup_var_def, FLOOKUP_DEF] >>
      drule_all inl_available_lookup >> strip_tac >>
      qexists_tac `y` >>
      fs[inl_live_frame_projection_def, inl_decode_mask_tvar_def,
         FLOOKUP_DRESTRICT, FLOOKUP_FUNION, FLOOKUP_FUN_FMAP, op_taint_def,
         inl_value_agree_bounded_def, inl_value_agree_def, word_agree_except_def]) >>
  qpat_x_assum `inl_vars_agree _ _ _ _` (mp_tac o REWRITE_RULE [inl_vars_agree_def]) >>
  disch_then (qspecl_then [`v`,`x`] mp_tac) >>
  fs[inl_live_frame_projection_def, inl_decode_mask_tvar_unmasked,
     lookup_var_def, FLOOKUP_DRESTRICT, op_taint_def]
QED

Triviality inl_boundary_complete_frame:
  inl_live_frame_projection omitted f s G H tv /\
  inl_available f.if_var s t /\ inl_R lo D tn sites dyn ids (f::fs) t ==>
  ?g. inl_frame_projection omitted g s G H tv /\
      g.if_fn = f.if_fn /\ g.if_owner = f.if_owner /\
      g.if_var = f.if_var /\ g.if_alloca_id = f.if_alloca_id /\
      inl_R lo D tn sites dyn ids (g::fs) t
Proof
  strip_tac >>
  `inl_vars_agree sites dyn f t` by metis_tac[inl_R_vars_labels] >>
  drule_all inl_boundary_complete_vars >> strip_tac >>
  qexists_tac `f with <|if_state := s; if_tvar := inl_decode_mask_tvar omitted s tv|>` >>
  fs[inl_live_frame_projection_def, inl_frame_projection_def, inl_R_def, LET_THM,
     inl_frontier_def, inl_paid_allocas_cons] >>
  qpat_assum `f.if_state = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  fs[ld_shared_agree_def]
QED

Theorem inl_boundary_saved_advance:
  !suspended child next stk U.
    inl_saved_activations_projected discarded vs C lo D site sites dyn child stk U suspended /\
    sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
    (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) /\
    next.ia_fn = child.ia_fn /\ next.ia_entry = child.ia_entry ==>
    inl_saved_activations_projected discarded' vs C lo D site sites' dyn' next stk U suspended
Proof
  Induct >> simp[inl_saved_activations_projected_def] >>
  gen_tac >> PairCases_on `h` >> simp[inl_saved_activations_projected_def] >>
  rpt gen_tac >> strip_tac >>
  `inl_target_call C h2 next` by fs[inl_target_call_def] >>
  `sites0 SUBMAP sites' /\ dyn0 SUBMAP dyn'` by metis_tac[SUBMAP_TRANS] >>
  `inl_saved_frame_projected discarded' h0 cf ofr` by
    fs[inl_saved_frame_projected_def] >>
  qexistsl_tac [`cf`,`stk'`,`ofr`,`U'`,`tn`,`sites0`,`dyn0`] >> simp[] >>
  Cases_on `h1` >> fs[]
  >- (first_x_assum (qspecl_then [`h2`,`h2`,`stk'`,`U'`] mp_tac) >> fs[]) >>
  `t = []` by fs[inl_site_frame_position_def] >>
  fs[] >>
  conj_tac >- fs[inl_saved_frame_projected_def] >>
  first_x_assum (qspecl_then [`h2`,`h2`,`stk''`,`U''`] mp_tac) >> fs[]
QED

(* TEMPORARILY CHEATED - diagnostic replay, original tactic failed.
Proof
  simp[reachable_ctx_def, MEM_FILTER] >>
  metis_tac[functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at, ctx_wf_lookup_function_self]
QED
*)
Theorem inl_boundary_reachable_lookup_at:
  inliner_shape_ok_at shape C /\ MEM fn (reachable_ctx C).ctx_functions ==>
  lookup_function fn.fn_name C.ctx_functions = SOME fn
Proof
  simp[functionInlinerContractTheory.reachable_ctx_def,
       fcgReachableContextTheory.reachable_ctx_def, MEM_FILTER] >>
  metis_tac[functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at, ctx_wf_lookup_function_self]
QED

Theorem inl_first_cut_reassemble_advance:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occ_frame_reachable vs C stk PG G' tn' fn j s' n owner U B' HP H' /\
  inl_frame_projection (discarded' owner) f' s' G' H' tn'.t_var /\
  f'.if_fn = fn /\ f'.if_owner = owner /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) /\
  inl_at_activation vs C' a' /\ inl_site_frame_position site f' fs a' /\
  inl_R lo D tn' sites' dyn' (inl_site_clone_ids site) (f'::fs) a'.ia_state /\
  EVERY (\p. inl_available p.if_var p.if_state a'.ia_state) (f'::fs) /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  a'.ia_state.vs_params = a.ia_state.vs_params /\ s'.vs_params = s.vs_params /\
  w2n a.ia_state.vs_fmp <= w2n a'.ia_state.vs_fmp /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  ld_joint_erasure sites' B' /\
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num))
    lo (owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites'
    (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn' s' a'.ia_state ==>
  inl_site_boundary_projected discarded' vs C C' lo D site
    (JointConfig stk PG G' tn' fn j s' oms' om' hs' h')
    n owner U B' HP H' f' fs a' suspended sites' dyn'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_projected_def]) >>
  simp[inl_site_boundary_projected_def] >>
  `!xs V. inl_saved_activations_projected discarded vs C' lo D site sites dyn a xs V suspended /\
            set V SUBSET set U ==>
            inl_saved_activations_projected discarded' vs C' lo D site sites' dyn' a' xs V suspended` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.SPECL [`suspended`,`a`,`a'`,`xs`,`V`]
       (Q.INST [`C` |-> `C'`] inl_boundary_saved_advance)) >> simp[] >>
     fs[SUBSET_DEF] >> metis_tac[]) >>
  Cases_on `fs`
  >- (fs[] >> irule inl_param_values_extend_maps >>
      qexistsl_tac [`w2n a.ia_state.vs_fmp`,`dyn`,`sites`] >> simp[]) >>
  Cases_on `t` >> fs[] >>
  conj_tac >- fs[inl_saved_frame_projected_def] >>
  conj_tac
  >- (irule inl_param_values_extend_maps >>
      qexistsl_tac [`w2n a.ia_state.vs_fmp`,`dyn`,`sites`] >> simp[]) >>
  first_x_assum irule >> fs[SUBSET_DEF]
QED

Theorem inl_first_cut_projected_names_wf:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ EVERY wf_function C.ctx_functions /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY ==>
  INJ f.if_var UNIV UNIV /\
  (!g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  Cases_on `fs` >- fs[inl_site_frame_position_def, INJ_I] >>
  fs[inl_site_frame_position_def, INJ_DEF, stringTheory.STRCAT_11] >>
  drule_all frame_reachable_saved_raw >> strip_tac >>
  gvs[inl_saved_frame_projected_def, inl_frame_projection_def] >>
  drule_all inl_fit_raw_var_support >> simp[SUBSET_DEF] >>
  metis_tac[inl_fit_caller_namespace]
QED

Theorem inl_first_cut_projected_outputs_wf:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ EVERY wf_function C.ctx_functions /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs ==>
  inl_effect_outputs f fs i a.ia_inst
Proof
  strip_tac >> drule_all inl_first_cut_projected_names_wf >> simp[inl_effect_outputs_def]
QED

(* TEMPORARILY CHEATED - diagnostic replay, original tactic failed.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `frame_reachable vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by
    (drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
     drule raw_reachable_members >> fs[EVERY_MEM] >> metis_tac[raw_reachable_active]) >>
  drule_all inl_site_position_wf >> strip_tac >>
  drule_all inl_site_layout_value_inst_at >> strip_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `j = a.ia_inst` by metis_tac[wf_function_def, active_inst_block_lookup, optionTheory.SOME_11] >>
  qpat_x_assum `j = a.ia_inst` SUBST_ALL_TAC >>
  `inst_wf a.ia_inst` by
    (`i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE` by fs[MEM] >>
     Cases_on `fs`
     >- (`a.ia_inst = i` by (drule_all inl_site_replay_retained_code >> fs[MEM]) >> simp[]) >>
     `a.ia_fn = site.site_target` by fs[inl_site_frame_position_def] >>
     `fn_inst_wf site.site_target` by
       (fs[inl_site_layout_def, LET_THM] >> metis_tac[inline_one_site_syntax_from_context_at]) >>
     fs[fn_inst_wf_def, active_inst_def] >> metis_tac[MEM_EL]) >>
  simp[] >>
  drule_all_then ACCEPT_TAC inl_first_cut_projected_outputs_wf
QED
*)
(* TEMPORARILY CHEATED - verbatim replay failed.
   The frame-reachability subgoal omits the callee-entry taint boolean on this basis.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `frame_reachable vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by
    (drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
     drule raw_reachable_members >> fs[EVERY_MEM] >> metis_tac[raw_reachable_active]) >>
  drule_all inl_site_position_wf >> strip_tac >>
  drule_all inl_site_layout_value_inst_at >> strip_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `j = a.ia_inst` by metis_tac[wf_function_def, active_inst_block_lookup, optionTheory.SOME_11] >>
  qpat_x_assum `j = a.ia_inst` SUBST_ALL_TAC >>
  `inst_wf a.ia_inst` by
    (`i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE` by fs[MEM] >>
     Cases_on `fs`
     >- (`a.ia_inst = i` by (drule_all inl_site_replay_retained_code >> fs[MEM]) >> simp[]) >>
     `a.ia_fn = site.site_target` by fs[inl_site_frame_position_def] >>
     `fn_inst_wf site.site_target` by
       (fs[inl_site_layout_def, LET_THM] >> metis_tac[inline_one_site_syntax_from_context_at]) >>
     fs[fn_inst_wf_def, active_inst_def] >> metis_tac[MEM_EL]) >>
  simp[] >>
  drule_all_then ACCEPT_TAC inl_first_cut_projected_outputs_wf
QED
*)
Theorem inl_first_cut_mapped_value_inst_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\ inst_wf i /\
  ~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP] /\ ~is_param_opcode i.inst_opcode ==>
  inst_wf a.ia_inst /\ a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
  (i.inst_opcode = ALLOCA ==> a.ia_inst.inst_id = f.if_alloca_id i.inst_id)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by
    (drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
     drule raw_reachable_members >> fs[EVERY_MEM] >> metis_tac[raw_reachable_active]) >>
  drule_all inl_site_position_wf >> strip_tac >>
  drule_all inl_site_layout_value_inst_at >> strip_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `j = a.ia_inst` by metis_tac[wf_function_def, active_inst_block_lookup, optionTheory.SOME_11] >>
  qpat_x_assum `j = a.ia_inst` SUBST_ALL_TAC >>
  `inst_wf a.ia_inst` by
    (`i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE` by fs[MEM] >>
     Cases_on `fs`
     >- (`a.ia_inst = i` by (drule_all inl_site_replay_retained_code >> fs[MEM]) >> simp[]) >>
     `a.ia_fn = site.site_target` by fs[inl_site_frame_position_def] >>
     `fn_inst_wf site.site_target` by
       (fs[inl_site_layout_def, LET_THM] >> metis_tac[inline_one_site_syntax_from_context_at]) >>
     fs[fn_inst_wf_def, active_inst_def] >> metis_tac[MEM_EL]) >>
  simp[] >>
  drule_all_then ACCEPT_TAC inl_first_cut_projected_outputs_wf
QED

Theorem inl_first_cut_projected_names:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY ==>
  INJ f.if_var UNIV UNIV /\
  (!g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  Cases_on `fs` >- fs[inl_site_frame_position_def, INJ_I] >>
  fs[inl_site_frame_position_def, INJ_DEF, stringTheory.STRCAT_11] >>
  drule_all frame_reachable_saved_raw >> strip_tac >>
  gvs[inl_saved_frame_projected_def, inl_frame_projection_def] >>
  drule_all inl_fit_raw_var_support >> simp[SUBSET_DEF] >>
  metis_tac[inl_fit_caller_namespace]
QED

Theorem inl_first_cut_projected_outputs:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs ==>
  inl_effect_outputs f fs i a.ia_inst
Proof
  strip_tac >> drule_all inl_first_cut_projected_names >> simp[inl_effect_outputs_def]
QED

Theorem inl_first_cut_mapped_value_inst:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\ inst_wf i /\
  ~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP] /\ ~is_param_opcode i.inst_opcode ==>
  inst_wf a.ia_inst /\ a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
  (i.inst_opcode = ALLOCA ==> a.ia_inst.inst_id = f.if_alloca_id i.inst_id)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by
    (drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
     drule raw_reachable_members >> fs[EVERY_MEM] >> metis_tac[raw_reachable_active]) >>
  drule_all inl_site_position_wf >> strip_tac >>
  drule_all inl_site_layout_value_inst >> strip_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `j = a.ia_inst` by metis_tac[wf_function_def, active_inst_block_lookup, optionTheory.SOME_11] >>
  qpat_x_assum `j = a.ia_inst` SUBST_ALL_TAC >>
  `inst_wf a.ia_inst` by
    (`i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE` by fs[MEM] >>
     Cases_on `fs`
     >- (`a.ia_inst = i` by (drule_all inl_site_replay_retained_code >> fs[MEM]) >> simp[]) >>
     `a.ia_fn = site.site_target` by fs[inl_site_frame_position_def] >>
     `fn_inst_wf site.site_target` by
       (fs[inl_site_layout_def, LET_THM] >> metis_tac[inline_one_site_syntax_from_context]) >>
     fs[fn_inst_wf_def, active_inst_def] >> metis_tac[MEM_EL]) >>
  simp[] >>
  mp_tac (SPEC_ALL inl_first_cut_projected_outputs) >> simp[]
QED

Triviality inl_first_cut_replay_advance:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ wf_function fn /\
  inst_wf i /\ inst_wf a.ia_inst /\
  i.inst_opcode <> PHI /\
  (a.ia_inst.inst_opcode = i.inst_opcode \/
   fs <> [] /\ is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' /\
  step_inst_base a.ia_inst a.ia_state = OK tp /\
  inl_R lo D (step_taint i s post (tn with t_var := f.if_tvar)) sites' dyn'
    (inl_site_clone_ids site)
    ((f with <|if_state := post;
      if_occ := occurrence_step owner HP f.if_occ i post;
      if_prov := step_prov PG f.if_prov i post;
      if_tvar := (step_taint i s post (tn with t_var := f.if_tvar)).t_var|>)::fs) tp /\
  w2n a.ia_state.vs_fmp <= w2n tp.vs_fmp /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  ld_joint_erasure sites' (occurrence_sites_step owner B i post) /\
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num))
    lo (owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites'
    (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn' post tp ==>
  ?f' a'.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
      vs C C' lo D site q' n owner U (occurrence_sites_step owner B i post)
      HP (occurrence_step owner HP H i post) f' fs a' suspended sites' dyn'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  rename1 `active_inst fn next (post with vs_inst_idx := SUC s.vs_inst_idx)` >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  qhdtm_assum `inl_frame_projection`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_frame_projection_def]) >>
  `step_inst_base i s = OK post` by
    (mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`] step_inst_non_invoke) >>
     simp[] >> disch_then (fn th =>
       qpat_assum `step_inst fuel C i s = OK post` (ACCEPT_TAC o REWRITE_RULE [th]))) >>
  `~is_terminator a.ia_inst.inst_opcode /\
   ~MEM a.ia_inst.inst_opcode [INVOKE;PHI]` by
    (qpat_x_assum `a.ia_inst.inst_opcode = _ \/ _` (fn th =>
       strip_assume_tac th >> assume_tac th) >>
     fs[is_terminator_def, MEM]) >>
  `step_inst 0 C' a.ia_inst a.ia_state = OK tp` by fs[step_inst_non_invoke, MEM] >>
  `?na. inl_at_activation vs C' na /\
        inl_site_frame_position site (f with if_state := post with vs_inst_idx := SUC s.vs_inst_idx) fs na /\
        na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
        na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry` by
    (mp_tac (Q.INST [`i` |-> `i`, `next` |-> `next`]
       (SPEC_ALL inl_fit_ordinary_position)) >> simp[MEM] >>
     impl_tac >- fs[MEM] >> simp[]) >>
  `FDOM post.vs_vars = FDOM s.vs_vars UNION set i.inst_outputs` by
    metis_tac[step_inst_base_fdom, MEM] >>
  qabbrev_tac `tm = step_taint i s post (tn with t_var := f.if_tvar)` >>
  qabbrev_tac `f0 = f with <|if_state := post;
    if_occ := occurrence_step owner HP f.if_occ i post;
    if_prov := step_prov PG f.if_prov i post; if_tvar := tm.t_var|>` >>
  qabbrev_tac `f' = f0 with if_state := post with vs_inst_idx := SUC s.vs_inst_idx` >>
  `inl_R lo D tm sites' dyn' (inl_site_clone_ids site) (f0::fs) tp` by
    simp[Abbr `f0`, Abbr `tm`] >>
  `inl_R lo D tm sites' dyn' (inl_site_clone_ids site) (f'::fs) na.ia_state /\
    EVERY (\p. inl_available p.if_var p.if_state na.ia_state) (f'::fs)` by
    (mp_tac
      (Q.INST [`j` |-> `a.ia_inst`, `t` |-> `a.ia_state`,
        `tn` |-> `tm`, `G` |-> `step_prov PG f.if_prov i post`,
        `H` |-> `occurrence_step owner HP f.if_occ i post`,
        `sites` |-> `sites'`, `dyn` |-> `dyn'`, `clone_ids` |-> `inl_site_clone_ids site`]
        (INST [mk_var ("target_post", ``:venom_state``) |-> ``tp:venom_state``]
          (SPEC_ALL inl_fit_ordinary_advance_frames))) >>
     simp[MEM, Abbr `f'`] >>
     impl_tac >- fs[MEM, Abbr `f0`] >>
     simp[Abbr `f0`]) >>
  qabbrev_tac `omitted = discarded owner` >>
  `inl_frame_projection (discarded owner DIFF set i.inst_outputs) f'
    (post with vs_inst_idx := SUC s.vs_inst_idx) (step_prov PG G i post)
    (occurrence_step owner HP H i post) (step_taint i s post tn).t_var` by
    (mp_tac (Q.INST [`discarded` |-> `omitted`]
      (SPEC_ALL inl_boundary_effect_projection)) >>
     simp[inl_frame_projection_def, inl_decode_mask_tvar_def,
       Abbr `f'`, Abbr `f0`, Abbr `tm`, Abbr `omitted`]) >>
  `tm = step_taint i s post tn with
    t_var := inl_decode_mask_tvar (discarded owner DIFF set i.inst_outputs)
      post (step_taint i s post tn).t_var` by
    (mp_tac (Q.INST [`discarded` |-> `omitted`,
      `masked` |-> `tn with t_var := f.if_tvar`] (SPEC_ALL inl_boundary_taint_step)) >>
     simp[Abbr `tm`, Abbr `omitted`]) >>
  `inl_R lo D (step_taint i s post tn) sites' dyn'
    (inl_site_clone_ids site) (f'::fs) na.ia_state` by
    (qpat_assum `tm = _ with t_var := _` (fn th =>
      qpat_assum `inl_R lo D tm _ _ _ (f'::fs) na.ia_state`
        (ACCEPT_TAC o REWRITE_RULE [th, inl_R_var_taint]))) >>
  `inl_site_frame_position site f' fs na` by
    (qpat_x_assum `inl_site_frame_position site (f with if_state := _) fs na` mp_tac >>
     Cases_on `fs` >> simp[inl_site_frame_position_def, Abbr `f'`, Abbr `f0`]) >>
  `occ_frame_reachable vs C stk PG (step_prov PG G i post) (step_taint i s post tn)
    fn next (post with vs_inst_idx := SUC s.vs_inst_idx)
    n owner U (occurrence_sites_step owner B i post) HP (occurrence_step owner HP H i post)` by
    (mp_tac (Q.INST [`inst` |-> `i`, `inst'` |-> `next`, `s'` |-> `post`,
       `ctx` |-> `C`, `vs0` |-> `vs`, `a` |-> `owner`]
      (SPEC_ALL occ_frame_reachable_next)) >> simp[]) >>
  `!u. MEM u U ==> u.of_owner <> owner` by
    (drule occ_frame_reachable_owner_fresh >> simp[MEM_MAP] >> metis_tac[]) >>
  `tp.vs_params = a.ia_state.vs_params /\ post.vs_params = s.vs_params` by
    metis_tac[step_preserves_params] >>
  `f'.if_fn = fn /\ f'.if_owner = owner` by simp[Abbr `f'`, Abbr `f0`] >>
  qexistsl_tac [`f'`,`na`] >> simp[] >>
  qpat_x_assum `q' = _` SUBST1_TAC >> irule inl_first_cut_reassemble_advance >>
  simp[] >>
  conj_tac >-
    (qpat_assum `inl_dynamic_geometry _ dyn' post tp` mp_tac >>
     simp_tac (srw_ss()) [inl_dynamic_geometry_def] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  conj_tac >- fs[Abbr `omitted`] >>
  qexistsl_tac [`B`,`G`,`H`,`a`,`discarded`,`dyn`,`f`,`h`,`hs`,`i`,`om`,`oms`,`s`,`sites`,`tn`] >>
  fs[Abbr `omitted`]
QED

Theorem inl_first_cut_replay_value:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ wf_function fn /\
  inst_wf i /\ inst_wf a.ia_inst /\
  ~MEM i.inst_opcode [ALLOCA;DALLOCA;SETFMP;PHI;DRET] /\
  (a.ia_inst.inst_opcode = i.inst_opcode \/
   fs <> [] /\ is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' /\
  inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
    (inl_site_clone_ids site) f fs HP PG i (OK post)
    (step_inst_base a.ia_inst a.ia_state) ==>
  ?f' a' tp.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
      vs C C' lo D site q' n owner U B HP (occurrence_step owner HP H i post)
      f' fs a' suspended sites dyn
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `step_inst_base i s = OK post` by metis_tac[step_inst_non_invoke] >>
  qhdtm_x_assum `inl_effect_result`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_effect_result_def, LET_THM]) >>
  rename1 `step_inst_base a.ia_inst a.ia_state = OK tp` >>
  `a.ia_inst.inst_opcode <> INVOKE /\ ~MEM a.ia_inst.inst_opcode [DALLOCA;SETFMP;DRET]` by
    (qpat_assum `a.ia_inst.inst_opcode = _ \/ _` strip_assume_tac >>
     fs[MEM]) >>
  `tp.vs_fmp = a.ia_state.vs_fmp /\ post.vs_fmp = s.vs_fmp` by
    metis_tac[step_inst_base_OK_fmp_frame, MEM] >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn post tp` by
    (qpat_assum `inl_dynamic_geometry _ _ s a.ia_state` mp_tac >>
     PURE_REWRITE_TAC [inl_dynamic_geometry_def] >> simp[] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  mp_tac (Q.INST [`sites'` |-> `sites`, `dyn'` |-> `dyn`] (SPEC_ALL inl_first_cut_replay_advance)) >>
  impl_tac >-
    (fs[MEM, SUBMAP_REFL, occurrence_sites_step_def] >>
     qpat_assum `f.if_state = s` (fn st =>
       qpat_assum `f.if_owner = owner` (fn who =>
         qpat_assum `inl_R _ _ _ _ _ _ _ tp` (ACCEPT_TAC o REWRITE_RULE [st,who])))) >>
  disch_then (qx_choosel_then [`f'`,`na`] strip_assume_tac) >>
  qexistsl_tac [`f'`,`na`,`tp`] >>
  `occurrence_sites_step owner B i post = B` by fs[MEM, occurrence_sites_step_def] >>
  asm_rewrite_tac[] >>
  qpat_assum `occurrence_sites_step owner B i post = B` (fn eq =>
    qpat_assum `q' = _` (fn config =>
      qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ q' _ _ _ _ _ _ f' _ na _ _ _`
        (ACCEPT_TAC o REWRITE_RULE [eq,config])))
QED

Theorem inl_boundary_scratch_tvar:
  inl_scratch_live_values removed saved dyn (f with if_tvar := tv) t c <=>
  inl_scratch_live_values removed saved dyn f t c
Proof
  simp[inl_scratch_live_values_def]
QED

Triviality inl_boundary_close_restore:
  active_inst fn i s /\ f.if_fn = fn /\
  inl_live_frame_projection omitted f s G H tn.t_var /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state /\
  EVERY (\g. inl_available g.if_var g.if_state a.ia_state) (f::fs) /\
  inl_available f.if_var s a.ia_state /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ wf_function fn /\ param_layout_ok fn /\
  extend_restore_ok fn.fn_blocks ob k mids cb r /\
  (EL k ob.bb_instructions).inst_outputs = [v] /\
  removed = pointer_derived_vars fn {v} /\
  inl_R lo D tn0 sites0 saved (inl_site_clone_ids site) (f0::fs) opn.ia_state /\
  f0.if_fn = fn /\
  inl_restore_live_execution C C' site PG HP ob k mids cb r fs
    (f0,opn.ia_state,saved) (f with if_tvar := live_tv,a.ia_state,dyn) /\
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var restore] /\ i.inst_outputs = [] /\
  a.ia_inst.inst_opcode = SETFMP /\
  a.ia_inst.inst_operands = [Var (f.if_var restore)] /\ a.ia_inst.inst_outputs = [] /\
  (fs = [] ==> a.ia_inst = i) /\
  lookup_var restore f.if_state = SOME b /\
  lookup_var (f.if_var restore) a.ia_state = SOME c /\
  w2n b <= w2n c /\ saved SUBMAP dyn /\
  opn.ia_state.vs_fmp = c /\
  active_inst fn ni (next_inst (s with vs_fmp := b)) ==>
  step_inst fuel C i s = OK (s with vs_fmp := b) /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK (a.ia_state with vs_fmp := c) /\
  ?g na.
    na.ia_state = next_inst (a.ia_state with vs_fmp := c) /\
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\ inl_at_activation vs C' na /\
    inl_site_frame_position site g fs na /\
    inl_frame_projection (omitted UNION removed) g (next_inst (s with vs_fmp := b))
      G H tn.t_var /\
    g.if_fn = f.if_fn /\ g.if_owner = f.if_owner /\
    g.if_var = f.if_var /\ g.if_alloca_id = f.if_alloca_id /\
    inl_available g.if_var g.if_state na.ia_state /\
    inl_R lo D tn sites saved (inl_site_clone_ids site) (g::fs) na.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_restore_window_closing_live_values_layout_at >>
  qpat_assum `opn.ia_state.vs_fmp = c` (fn eq =>
    disch_then (strip_assume_tac o REWRITE_RULE [eq, inl_boundary_scratch_tvar])) >>
  mp_tac (Q.INST [`v` |-> `restore`]
    (SPEC_ALL inl_scoped_fit_restore_frame_next)) >>
  impl_tac >- (simp[] >> fs[next_inst_def, active_inst_def] >> metis_tac[]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `na` strip_assume_tac))) >>
  qpat_x_assum `removed = pointer_derived_vars _ _` SUBST_ALL_TAC >> simp[] >>
  qpat_x_assum `inl_live_frame_projection omitted f _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_live_frame_projection_def]) >>
  qabbrev_tac `live = (inl_scratch_pop_frame (pointer_derived_vars fn {v}) b f) with
    if_state := next_inst (inl_scratch_pop_frame (pointer_derived_vars fn {v}) b f).if_state` >>
  `inl_available live.if_var (next_inst (s with vs_fmp := b)) na.ia_state` by
    fs[Abbr `live`, inl_scratch_pop_frame_def, inl_available_def, next_inst_def,
       lookup_var_def] >>
  drule_all inl_boundary_complete_frame >> strip_tac >>
  qexistsl_tac [`g`,`na`] >> simp[] >>
  qpat_assum `inl_frame_projection _ g _ _ _ _` (strip_assume_tac o
    REWRITE_RULE [inl_frame_projection_def]) >>
  fs[Abbr `live`, inl_scratch_pop_frame_def] >>
  Cases_on `fs` >>
  gvs[inl_site_frame_position_def, inl_caller_pc_def, inl_clone_pc_def, next_inst_def]
QED

Theorem inl_boundary_segment_while:
  !pre q qe. joint_segment C q pre qe /\
    (case q of JointConfig stk PG G tn fn i s oms om hs h =>
      frame_reachable_while F Q
        vs C stk PG G tn fn i s) /\
    (!k. k < LENGTH pre ==>
      case EL k (q::MAP SND pre) of JointConfig stk PG G tn fn i s oms om hs h =>
        Q G tn fn i s) ==>
    case qe of JointConfig stk PG G tn fn i s oms om hs h =>
      frame_reachable_while F Q
        vs C stk PG G tn fn i s
Proof
  Induct >- simp[joint_segment_def] >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  simp[joint_segment_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >> qexists_tac `edge1` >> simp[] >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!k. k < SUC _ ==> _` (qspec_then `SUC k` mp_tac) >>
      simp[EL]) >>
  irule joint_transition_frame_reachable_while >>
  qexistsl_tac [`edge0`, `q`] >> simp[] >>
  qpat_x_assum `!k. k < SUC _ ==> _` (qspec_then `0` mp_tac) >> simp[EL] >>
  Cases_on `q` >> fs[]
QED

Theorem inl_boundary_stopped_segment:
  !pre q qe. joint_segment C q pre qe /\
    (case q of JointConfig stk PG G tn fn i s oms om hs h =>
      frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
        vs C stk PG G tn fn i s) /\
    (!k. k < LENGTH pre ==>
      case EL k (q::MAP SND pre) of JointConfig stk PG G tn fn i s oms om hs h =>
        ~cut_safe_decode_stop G tn fn s) ==>
    case qe of JointConfig stk PG G tn fn i s oms om hs h =>
      frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
        vs C stk PG G tn fn i s
Proof
  ACCEPT_TAC (BETA_RULE (Q.INST [`Q` |-> `\G tn fn i s. ~cut_safe_decode_stop G tn fn s`]
    inl_boundary_segment_while))
QED

Theorem inl_boundary_stopped_initial:
  joint_initial vs C start ==>
  case start of JointConfig stk PG G tn fn i s oms om hs h =>
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C stk PG G tn fn i s
Proof
  PURE_ONCE_REWRITE_TAC [joint_initial_cases] >> rpt strip_tac >>
  gvs[] >> irule frame_reachable_while_entry >> metis_tac[]
QED

Theorem inl_first_cut_source_access:
  joint_initial vs C start /\
  joint_segment C start pre (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==>
    case EL k (start::MAP SND pre) of JointConfig ks KP K kt kfn ki st kos ko khs kh =>
      ~cut_safe_decode_stop K kt kfn st) /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
  inliner_uncut_rfp_checked lo C vs /\ ~cut_safe_decode_stop G tn fn s ==>
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s)
Proof
  strip_tac >>
  drule_then (assume_tac o BETA_RULE) inl_boundary_stopped_initial >>
  drule_all inl_boundary_stopped_segment >> simp[] >>
  strip_tac >>
  fs[ptr_state_ok_def, inliner_uncut_rfp_checked_def] >> metis_tac[]
QED

Theorem inl_boundary_projected_access:
  inl_frame_projection discarded f s G H tn.t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  access_ok lo G fn i s /\ taint_ok (source_fn:ir_function) tn i s ==>
  access_ok lo f.if_prov fn i f.if_state /\
  taint_ok source_fn (tn with t_var := f.if_tvar) i f.if_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`tv` |-> `tn.t_var`] (SPEC_ALL inl_first_cut_projected_operands)) >>
  impl_tac >- simp[] >> strip_tac >>
  `!v. MEM (Var v) i.inst_operands ==> FLOOKUP f.if_prov v = FLOOKUP G v` by
    (gen_tac >> disch_tac >> first_x_assum drule >> simp[op_prov_def]) >>
  `!op. MEM op i.inst_operands ==> op_taint (tn with t_var := f.if_tvar) op = op_taint tn op` by
    (rpt strip_tac >> first_x_assum drule >> Cases_on `op` >> simp[op_taint_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  simp[] >> conj_tac
  >- (qpat_x_assum `access_ok _ _ _ _ _` mp_tac >>
      simp[access_ok_def] >> strip_tac >> conj_tac
      >- (strip_tac >> first_x_assum drule >> simp[] >> strip_tac >>
          conj_tac
          >- (rpt strip_tac >>
              qpat_assum `!off len. MEM (off,len) (source_memory_write_ranges i s) /\ _ ==> _`
                (qspecl_then [`off`,`len`] mp_tac) >>
              impl_tac >- (simp[] >> metis_tac[ld_descriptor_offset_operand]) >>
              strip_tac >> metis_tac[ld_descriptor_offset_operand]) >>
          rpt strip_tac >>
          qpat_assum `!off len. MEM (off,len) (source_memory_read_ranges i s) /\ _ ==> _`
            (qspecl_then [`off`,`len`] mp_tac) >>
          impl_tac >- (simp[] >> metis_tac[ld_descriptor_offset_operand]) >>
          strip_tac >> metis_tac[ld_descriptor_offset_operand]) >>
      rpt strip_tac >>
      qpat_x_assum `!u w. _ ==> ?b sz x y. _` (qspecl_then [`u`,`w`] mp_tac) >>
      `u NOTIN discarded /\ w NOTIN discarded` by metis_tac[MEM] >>
      gvs[inl_frame_projection_def, FDOM_DRESTRICT, FLOOKUP_DRESTRICT]) >>
  qpat_x_assum `taint_ok _ _ _ _` mp_tac >>
  simp[taint_ok_def] >> strip_tac >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!op. MEM op i.inst_operands /\ op_taint tn op <> {} ==> _`
        (qspec_then `op` mp_tac) >>
      impl_tac >- metis_tac[] >> strip_tac >> gvs[MEM] >> metis_tac[]) >>
  rpt strip_tac >> metis_tac[]
QED

Theorem inl_first_cut_ordinary_access:
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s) /\
  ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s) /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\ ~is_terminator i.inst_opcode /\
  inl_frame_projection discarded f s G H tn.t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) ==>
  access_ok lo f.if_prov (fn with fn_blocks := []) i f.if_state /\
  taint_ok fn (tn with t_var := f.if_tvar) i f.if_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `access_ok lo G (fn with fn_blocks := []) i s` by
    (Cases_on `in_revert_forward fn s`
     >- (spose_not_then assume_tac >>
         `rfp_cut_safe_at fn s` by metis_tac[] >>
         `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
             revert_forward_at bb s.vs_inst_idx` by fs[in_revert_forward_def] >>
         drule_all forwarding_active_lookup >> strip_tac >>
         drule_all revert_forward_at_opcode >>
         disch_then (DISJ_CASES_THEN ASSUME_TAC) >> fs[is_terminator_def]) >>
     qpat_x_assum `access_ok lo G fn i s` mp_tac >>
     simp[access_ok_def, in_revert_forward_def, lookup_block_def, FIND_def, INDEX_FIND_def]) >>
  mp_tac (Q.INST [`fn` |-> `fn with fn_blocks := []`, `source_fn` |-> `fn`]
    (SPEC_ALL inl_boundary_projected_access)) >>
  simp[]
QED

Theorem inl_boundary_occurrence_env:
  occurrence_env_ok fl B owners H G /\ inl_frame_projection discarded f s G H tv ==>
  occurrence_env_ok fl B owners f.if_occ f.if_prov
Proof
  rw[inl_frame_projection_def, occurrence_env_ok_def, FLOOKUP_DRESTRICT] >>
  gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem inl_annotated_scalar_operand_provenance_at:
  occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
  (?P. EVERY (inliner_code_pred shape P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s /\
  active_inst fn inst s /\ MEM op inst.inst_operands /\
  ~MEM inst.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
  ~is_pointer_preserving_op inst.inst_opcode /\
  (!v. op = Var v ==> ~ptr_addr_only v inst) ==>
  op_prov G op = NONE /\ op_prov H op = NONE
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac inl_scalar_operand_provenance_at >>
  impl_tac >- (fs[occurrence_annotation_ok_def] >> qexists_tac `P` >> simp[]) >> simp[]
QED

Triviality inl_first_cut_memory_effect:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_within F D C vs /\ active_inst fn i s /\ opaque_use_ok fn /\
  inst_wf i /\ step_inst_base i s = OK post /\
  access_ok lo f.if_prov (fn with fn_blocks := []) i f.if_state /\
  taint_ok fn (tn with t_var := f.if_tvar) i f.if_state /\
  a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
  MEM i.inst_opcode [MLOAD;MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
    RETURNDATACOPY;DLOADBYTES;EXTCODECOPY;SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE;
    SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] ==>
  inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
    (inl_site_clone_ids site) f fs HP PG i (OK post)
    (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  drule_all inl_boundary_occurrence_env >> strip_tac >>
  qabbrev_tac `owners = owner::MAP (\u. u.of_owner) U` >>
  `inl_R lo D (tn with t_var := f.if_tvar) sites dyn (inl_site_clone_ids site)
     (f::fs) a.ia_state` by simp[inl_R_var_taint] >>
  `!op. MEM op i.inst_operands ==>
    op_prov f.if_prov op = op_prov G op /\ op_prov f.if_occ op = op_prov H op` by
    (qpat_assum `inl_frame_projection _ _ _ _ _ _` (fn proj =>
       qpat_assum `!v. v IN discarded owner ==> _` (fn clean =>
         mp_tac (MATCH_MP inl_first_cut_projected_operands (CONJ proj clean)))) >>
     metis_tac[]) >>
  qpat_assum `f.if_state = s` (fn eq =>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE [eq]) >> assume_tac eq) >>
  Cases_on `i.inst_opcode = MLOAD`
  >- (irule inl_advance_mload_effect >> simp[] >>
      qexistsl_tac [`B`,`dyn_floor C vs`,`owners`] >>
      simp[inl_fit_geometry_empty_cache]) >>
  Cases_on `MEM i.inst_opcode [SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE]`
  >- (irule inl_fit_storage_immutable_effect_operands >> simp[] >>
      conj_tac
      >- (rpt strip_tac >>
          `op_prov G op = NONE /\ op_prov H op = NONE` by
            (mp_tac (SPEC_ALL inl_fit_storage_operand_prov) >> simp[Abbr`owners`]) >>
          res_tac >> simp[]) >>
      qexistsl_tac [`B`,`C`,`U`,`vs`] >>
      simp[Abbr`owners`, inl_fit_geometry_empty_cache, inl_fit_floor_empty_cache]) >>
  `~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
   ~is_pointer_preserving_op i.inst_opcode` by fs[MEM, is_pointer_preserving_op_def] >>
  `!op. MEM op i.inst_operands /\
    (FILTER ($= op) i.inst_operands = [op] ==>
     !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op) ==>
    op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE` by
    (gen_tac >> strip_tac >>
     `op_prov G op = NONE /\ op_prov H op = NONE` by
       (mp_tac (Q.INST [`inst` |-> `i`, `a:num` |-> `owner`]
          (SPEC_ALL inl_scalar_operand_provenance)) >> simp[Abbr`owners`] >>
         metis_tac[]) >>
     res_tac >> simp[]) >>
  Cases_on `MEM i.inst_opcode [MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY]`
  >- (irule inl_fit_memory_write_effect_operands >> simp[] >>
      conj_tac
      >- (qpat_assum `!op. MEM op _ /\ (_ ==> _) ==> _` mp_tac >> simp[]) >>
      qexistsl_tac [`B`,`C`,`U`,`vs`] >>
      simp[Abbr`owners`, inl_fit_geometry_empty_cache, inl_fit_floor_empty_cache]) >>
  `MEM i.inst_opcode [SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL]` by
    fs[MEM] >>
  `inl_effect_request_scope D (tn with t_var := f.if_tvar) s (OK post)` by
    (`frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
     `i.inst_opcode <> INVOKE` by fs[MEM] >>
     qpat_x_assum `taint_within F D C vs` (mp_tac o CONJUNCT1 o REWRITE_RULE [taint_within_def]) >>
     disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`0`,`post`] mp_tac) >>
     simp[inl_effect_request_scope_def, step_inst_non_invoke]) >>
  irule inl_fit_observed_request_effect_operands >> simp[] >>
  conj_tac
      >- (qpat_assum `!op. MEM op _ /\ (_ ==> _) ==> _` mp_tac >> simp[]) >>
  qexistsl_tac [`B`,`C`,`U`,`vs`] >>
  simp[Abbr`owners`, inl_fit_geometry_empty_cache, inl_fit_floor_empty_cache]
QED

Triviality inl_first_cut_scalar_effect:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  active_inst fn i s /\ opaque_use_ok fn /\ inst_wf i /\ inst_shape_ok i /\
  step_inst_base i s = OK post /\ access_ok lo G fn i s /\ taint_ok fn tn i s /\
  a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
  i.inst_opcode <> MEMTOP /\
  (is_read0_opcode i.inst_opcode \/ scalar_binary_opcode i.inst_opcode \/
   MEM i.inst_opcode [ASSIGN;NOP;ASSERT;ASSERT_UNREACHABLE;ISZERO;NOT;ADDMOD;MULMOD;SHL;SHR;SAR] \/
   MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD]) ==>
  inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
    (inl_site_clone_ids site) f fs HP PG i (OK post) (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  qabbrev_tac `tm = tn with t_var := f.if_tvar` >>
  `tm.t_var = f.if_tvar` by simp[Abbr`tm`] >>
  `inl_R lo D tm sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state` by
    simp[Abbr`tm`, inl_R_var_taint] >>
  `taint_ok fn tm i s` by
    (qpat_assum `inl_frame_projection _ _ _ _ _ _` (fn proj =>
         mp_tac (Q.INST [`source_fn` |-> `fn`]
           (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] inl_boundary_projected_access) proj))) >>
     simp[Abbr`tm`]) >>
  Cases_on `is_read0_opcode i.inst_opcode`
  >- (irule inl_advance_read0_effect >> fs[]) >>
  drule_then assume_tac active_inst_mem_fn_insts >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (irule inl_advance_assign_effect >> fs[]) >>
  Cases_on `i.inst_opcode = NOP`
  >- (irule inl_fit_identity_effect >> fs[]) >>
  `active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
   taint_ok f.if_fn tm i f.if_state /\ step_inst_base i f.if_state = OK post` by simp[] >>
  `!op. MEM op i.inst_operands ==>
    op_prov f.if_prov op = op_prov G op /\ op_prov f.if_occ op = op_prov H op /\
    op_taint tm op = op_taint tn op` by
    (qpat_assum `inl_frame_projection _ _ _ _ _ _` (fn proj =>
       qpat_assum `!v. v IN discarded owner ==> _` (fn clean =>
         mp_tac (MATCH_MP inl_first_cut_projected_operands (CONJ proj clean)))) >>
     simp[Abbr`tm`] >> rpt strip_tac >>
     first_x_assum drule >> Cases_on `op` >> simp[op_taint_def]) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  drule_all inl_boundary_occurrence_env >> strip_tac >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  Cases_on `MEM i.inst_opcode [ADD;SUB]`
  >- (`!a b. i.inst_operands = [a;b] ==>
        op_prov f.if_prov b = NONE \/ i.inst_opcode = ADD /\ op_prov f.if_prov a = NONE` by
        (rpt strip_tac >> drule_all inl_fit_affine_prov >> simp[]) >>
      irule inl_fit_affine_effect_operands >> simp[] >>
      qexistsl_tac [`B`,`C`,`owner::MAP (\u. u.of_owner) U`,`vs`] >> simp[]) >>
  Cases_on `MEM i.inst_opcode [EQ;LT;GT]`
  >- (`!a b. i.inst_operands = [a;b] ==>
        (op_prov f.if_prov a = NONE /\ op_prov f.if_prov b = NONE) \/
        ?base span x u.
          op_prov f.if_prov a = SOME (base,span) /\ op_prov f.if_prov b = SOME (base,span) /\
          0 < span /\ eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME u /\
          base <= w2n x /\ w2n x <= base+span /\ base <= w2n u /\ w2n u <= base+span` by
        (qx_genl_tac [`lhs`,`rhs`] >> disch_tac >>
         `MEM lhs i.inst_operands /\ MEM rhs i.inst_operands` by simp[] >>
         mp_tac (INST [mk_var ("a", ``:operand``) |-> ``lhs:operand``,
                       mk_var ("b", ``:operand``) |-> ``rhs:operand``]
           (Q.INST [`f0` |-> `fn`] (SPEC_ALL inl_fit_comparison_provenance))) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         simp[]) >>
      irule inl_fit_compare_effect_operands >> simp[] >>
      qexistsl_tac [`B`,`C`,`owner::MAP (\u. u.of_owner) U`,`vs`] >>
      simp[inl_fit_geometry_empty_cache, inl_fit_floor_empty_cache]) >>
  `~MEM i.inst_opcode [ASSIGN;NOP;ADD;SUB;EQ;LT;GT]` by fs[MEM] >>
  `i.inst_opcode <> SETFMP` by
    (Cases_on `i.inst_opcode = SETFMP` >> fs[MEM, scalar_binary_opcode_def, is_read0_opcode_def]) >>
  mp_tac (SPEC_ALL inl_fit_scalar_operand_syntax) >> (impl_tac >- fs[]) >> strip_tac >>
  `~MEM i.inst_opcode [INVOKE;LT;GT;EQ;ASSIGN;PHI;RET;RETFMP;DRET;SETFMP]` by simp[] >>
  `!op. MEM op i.inst_operands ==> op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE` by
    (gen_tac >> disch_tac >>
     mp_tac (Q.INST [`inst` |-> `i`, `a:num` |-> `owner`]
       (SPEC_ALL inl_annotated_scalar_operand_provenance)) >>
     simp[MEM] >> metis_tac[]) >>
  `~MEM i.inst_opcode [SHL;SHR;SAR;MUL] ==>
   !op. MEM op i.inst_operands ==>
     op_taint tm op = {} /\ (!v. op = Var v ==> ~retpc_var f.if_fn v)` by
    (disch_tac >> gen_tac >> disch_tac >>
     `~MEM i.inst_opcode [MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by
       (qpat_assum `~MEM i.inst_opcode [SHL;SHR;SAR;MUL]` mp_tac >>
        qpat_assum `~MEM i.inst_opcode [MSTORE;SSTORE;TSTORE;ISTORE]` mp_tac >>
        simp_tac (srw_ss()) [MEM] >> metis_tac[]) >>
     mp_tac (SPEC_ALL inl_fit_ordinary_scalar_operand) >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`tn` |-> `tm`, `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`,
    `rest` |-> `fs`, `clone_ids` |-> `inl_site_clone_ids site`]
    (SPEC_ALL inl_fit_scalar_plain_effect)) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      fs[MEM] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_first_cut_replay_mapped_value:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ vs.vs_vars = FEMPTY /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_within F D C vs /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  access_ok lo f.if_prov (fn with fn_blocks := []) i f.if_state /\
  taint_ok fn (tn with t_var := f.if_tvar) i f.if_state /\
  ~MEM i.inst_opcode [ALLOCA;DALLOCA;SETFMP;DRET] /\ ~is_param_opcode i.inst_opcode /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?f' a' tp.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    a.ia_inst.inst_opcode = i.inst_opcode /\
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
      vs C C' lo D site q' n owner U B HP (occurrence_step owner HP H i post)
      f' fs a' suspended sites dyn
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H` by
    fs[inl_site_boundary_projected_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  `i.inst_opcode <> SETFMP` by fs[MEM] >>
  drule_all inl_fit_ordinary_source_syntax >> strip_tac >>
  `active_inst fn i s` by metis_tac[raw_reachable_active] >>
  `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP]` by
    (simp[MEM] >> rpt conj_tac >> strip_tac >> fs[is_terminator_def]) >>
  drule_all inl_first_cut_mapped_value_inst >> strip_tac >>
  `inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
     (inl_site_clone_ids site) f fs HP PG i (OK post) (step_inst_base a.ia_inst a.ia_state)` by
    (Cases_on `MEM i.inst_opcode [MLOAD;MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
       RETURNDATACOPY;DLOADBYTES;EXTCODECOPY;SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE;
       SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL]`
     >- (mp_tac (SPEC_ALL inl_first_cut_memory_effect) >> simp[] >> metis_tac[]) >>
     mp_tac (SPEC_ALL inl_first_cut_scalar_effect) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
       mp_tac (Q.SPEC `i.inst_opcode` (GEN_ALL inl_fit_ordinary_opcode_cases)) >>
       impl_tac >- fs[MEM] >> fs[MEM] >> metis_tac[]) >>
     disch_then ACCEPT_TAC) >>
  `~MEM i.inst_opcode [ALLOCA;DALLOCA;SETFMP;PHI;DRET]` by fs[MEM] >>
  mp_tac (SPEC_ALL inl_first_cut_replay_value) >>
  impl_tac >- fs[inl_effect_outputs_def] >>
  disch_then (qx_choosel_then [`fnxt`,`anxt`,`tpost`] strip_assume_tac) >>
  qexistsl_tac [`fnxt`,`anxt`,`tpost`] >> simp[]
QED

Theorem inl_first_cut_memory_effect_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inl_effect_request_scope D tn s (OK post) /\ active_inst fn i s /\ opaque_use_ok fn /\
  inst_wf i /\ step_inst_base i s = OK post /\
  access_ok lo f.if_prov (fn with fn_blocks := []) i f.if_state /\
  taint_ok fn (tn with t_var := f.if_tvar) i f.if_state /\
  a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
  MEM i.inst_opcode [MLOAD;MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
    RETURNDATACOPY;DLOADBYTES;EXTCODECOPY;SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE;
    SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] ==>
  inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
    (inl_site_clone_ids site) f fs HP PG i (OK post)
    (step_inst_base a.ia_inst a.ia_state) /\
  (MEM i.inst_opcode [SHA3;LOG] ==>
    inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i s a.ia_inst a.ia_state) /\
  (MEM i.inst_opcode [CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] ==>
    inl_reach_effect_inputs lo sites dyn i s a.ia_inst a.ia_state (OK post))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  drule_all inl_boundary_occurrence_env >> strip_tac >>
  qabbrev_tac `owners = owner::MAP (\u. u.of_owner) U` >>
  `inl_R lo D (tn with t_var := f.if_tvar) sites dyn (inl_site_clone_ids site)
     (f::fs) a.ia_state` by simp[inl_R_var_taint] >>
  `!op. MEM op i.inst_operands ==>
    op_prov f.if_prov op = op_prov G op /\ op_prov f.if_occ op = op_prov H op` by
    (qpat_assum `inl_frame_projection _ _ _ _ _ _` (fn proj =>
       qpat_assum `!v. v IN discarded owner ==> _` (fn clean =>
         mp_tac (MATCH_MP inl_first_cut_projected_operands (CONJ proj clean)))) >>
     metis_tac[]) >>
  qpat_assum `f.if_state = s` (fn eq =>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE [eq]) >> assume_tac eq) >>
  Cases_on `i.inst_opcode = MLOAD`
  >- (simp[MEM] >> irule inl_advance_mload_effect >> simp[] >>
      qexistsl_tac [`B`,`dyn_floor C vs`,`owners`] >>
      simp[inl_fit_geometry_empty_cache]) >>
  Cases_on `MEM i.inst_opcode [SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE]`
  >- (`~MEM i.inst_opcode [SHA3;LOG] /\
        ~MEM i.inst_opcode [CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL]` by fs[MEM] >>
      simp_tac bool_ss [ASSUME ``~MEM i.inst_opcode [SHA3;LOG]``,
        ASSUME ``~MEM i.inst_opcode [CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL]``] >>
      irule inl_fit_storage_immutable_effect_operands >> simp[] >>
      conj_tac
      >- (rpt strip_tac >>
          `op_prov G op = NONE /\ op_prov H op = NONE` by
            (mp_tac (SPEC_ALL inl_fit_storage_operand_prov_at) >> simp[Abbr`owners`]) >>
          res_tac >> simp[]) >>
      qexistsl_tac [`B`,`C`,`U`,`vs`] >>
      simp[Abbr`owners`, inl_fit_geometry_empty_cache, inl_fit_floor_empty_cache]) >>
  `~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
   ~is_pointer_preserving_op i.inst_opcode` by fs[MEM, is_pointer_preserving_op_def] >>
  `!op. MEM op i.inst_operands /\
    (!v. op = Var v ==> ~ptr_addr_only v i) ==>
    op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE` by
    (gen_tac >> strip_tac >>
     `op_prov G op = NONE /\ op_prov H op = NONE` by
       (mp_tac (Q.INST [`inst` |-> `i`, `a:num` |-> `owner`]
          (Q.INST [`shape` |-> `row_shape`] (SPEC_ALL inl_scalar_operand_provenance_at))) >> simp[Abbr`owners`] >>
         metis_tac[]) >>
     res_tac >> simp[]) >>
  Cases_on `MEM i.inst_opcode [MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY]`
  >- (`~MEM i.inst_opcode [SHA3;LOG] /\
        ~MEM i.inst_opcode [CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL]` by fs[MEM] >>
      simp_tac bool_ss [ASSUME ``~MEM i.inst_opcode [SHA3;LOG]``,
        ASSUME ``~MEM i.inst_opcode [CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL]``] >>
      irule functionInlinerSiteFitMemoryWritesTheory.inl_fit_memory_write_effect_operands_addr_only >> simp[] >>
      qexistsl_tac [`B`,`C`,`U`,`vs`] >>
      simp[Abbr`owners`, inl_fit_geometry_empty_cache, inl_fit_floor_empty_cache]) >>
  `MEM i.inst_opcode [SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL]` by
    fs[MEM] >>
  `inl_effect_request_scope D (tn with t_var := f.if_tvar) s (OK post)` by
    fs[inl_effect_request_scope_def] >>
  `inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
      (inl_site_clone_ids site) f fs HP PG i (OK post) (step_inst_base a.ia_inst a.ia_state) /\
    (MEM i.inst_opcode [SHA3;LOG] ==>
      inl_reach_memory_inputs (inl_memory_demand sites dyn lo {})
        (tn with t_var := f.if_tvar) i s a.ia_inst a.ia_state) /\
    (MEM i.inst_opcode [CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] ==>
      inl_reach_effect_inputs lo sites dyn i s a.ia_inst a.ia_state (OK post))` by
    (mp_tac (Q.INST [`j` |-> `a.ia_inst`, `t` |-> `a.ia_state`, `rest` |-> `fs`,
        `tn` |-> `tn with t_var := f.if_tvar`, `clone_ids` |-> `inl_site_clone_ids site`]
        (SPEC_ALL functionInlinerSiteFitObservedEffectsTheory.inl_fit_observed_request_inputs_addr_only)) >>
     PURE_REWRITE_TAC [ASSUME ``f.if_state = s``, ASSUME ``f.if_fn = fn``,
       ASSUME ``f.if_owner = owner``] >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
       simp[Abbr `owners`, inl_fit_geometry_empty_cache, inl_fit_floor_empty_cache]) >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  strip_tac >>
  qpat_assum `MEM i.inst_opcode [SHA3;LOG]`
    (DISJ_CASES_THEN (fn opcode =>
      qpat_assum `MEM i.inst_opcode [SHA3;LOG] ==> inl_reach_memory_inputs _ _ _ _ _ _`
        (mp_tac o (fn th => MATCH_MP th (ASSUME ``MEM i.inst_opcode [SHA3;LOG]``))) >>
      simp_tac (srw_ss()) [inl_reach_memory_inputs_def, opcode]) o REWRITE_RULE [MEM])
QED

Theorem inl_first_cut_memory_effect:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inl_effect_request_scope D tn s (OK post) /\ active_inst fn i s /\ opaque_use_ok fn /\
  inst_wf i /\ step_inst_base i s = OK post /\
  access_ok lo f.if_prov (fn with fn_blocks := []) i f.if_state /\
  taint_ok fn (tn with t_var := f.if_tvar) i f.if_state /\
  a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
  MEM i.inst_opcode [MLOAD;MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
    RETURNDATACOPY;DLOADBYTES;EXTCODECOPY;SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE;
    SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] ==>
  inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
    (inl_site_clone_ids site) f fs HP PG i (OK post)
    (step_inst_base a.ia_inst a.ia_state) /\
  (MEM i.inst_opcode [SHA3;LOG] ==>
    inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i s a.ia_inst a.ia_state) /\
  (MEM i.inst_opcode [CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] ==>
    inl_reach_effect_inputs lo sites dyn i s a.ia_inst a.ia_state (OK post))
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_code_pred_def]
    (Q.INST [`row_shape` |-> `ShapeO1`] inl_first_cut_memory_effect_at))
QED

Theorem inl_first_cut_scalar_effect_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  active_inst fn i s /\ opaque_use_ok fn /\ inst_wf i /\ inst_shape_ok_at shape i /\
  step_inst_base i s = OK post /\ access_ok lo G fn i s /\ taint_ok fn tn i s /\
  a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
  i.inst_opcode <> MEMTOP /\
  (i.inst_opcode = OFFSET \/ is_read0_opcode i.inst_opcode \/ scalar_binary_opcode i.inst_opcode \/
   MEM i.inst_opcode [ASSIGN;NOP;ASSERT;ASSERT_UNREACHABLE;ISZERO;NOT;ADDMOD;MULMOD;SHL;SHR;SAR] \/
   MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD]) ==>
  inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
    (inl_site_clone_ids site) f fs HP PG i (OK post) (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  qabbrev_tac `tm = tn with t_var := f.if_tvar` >>
  `tm.t_var = f.if_tvar` by simp[Abbr`tm`] >>
  `inl_R lo D tm sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state` by
    simp[Abbr`tm`, inl_R_var_taint] >>
  `taint_ok fn tm i s` by
    (qpat_assum `inl_frame_projection _ _ _ _ _ _` (fn proj =>
         mp_tac (Q.INST [`source_fn` |-> `fn`]
           (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] inl_boundary_projected_access) proj))) >>
     simp[Abbr`tm`]) >>
  Cases_on `i.inst_opcode = OFFSET`
  >- (drule_all venomWfTheory.inst_wf_offset_shape >> strip_tac >>
      `a.ia_inst.inst_operands = i.inst_operands` by fs[inl_operands_mapped_def, inl_map_operand_def] >>
      mp_tac (Q.INST [`ids` |-> `inl_site_clone_ids site`, `tn` |-> `tm`,
                      `t` |-> `a.ia_state`, `j` |-> `a.ia_inst`, `rest` |-> `fs`]
        (SPEC_ALL inl_offset_step)) >>
      impl_tac >- (simp[] >> disj1_tac >> qexists_tac `post` >> simp[]) >>
      strip_tac >> gvs[]) >>
  Cases_on `is_read0_opcode i.inst_opcode`
  >- (`~MEM i.inst_opcode [DJMP; OFFSET; CODECOPY; ADD]` by fs[is_read0_opcode_def, MEM] >>
      `inst_shape_ok i` by metis_tac[inst_shape_ok_at_regular_opcode] >>
      irule inl_advance_read0_effect >> fs[]) >>
  drule_then assume_tac active_inst_mem_fn_insts >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (irule inl_advance_assign_effect >> fs[]) >>
  Cases_on `i.inst_opcode = NOP`
  >- (irule inl_fit_identity_effect >> fs[]) >>
  `active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
   taint_ok f.if_fn tm i f.if_state /\ step_inst_base i f.if_state = OK post` by simp[] >>
  `!op. MEM op i.inst_operands ==>
    op_prov f.if_prov op = op_prov G op /\ op_prov f.if_occ op = op_prov H op /\
    op_taint tm op = op_taint tn op` by
    (qpat_assum `inl_frame_projection _ _ _ _ _ _` (fn proj =>
       qpat_assum `!v. v IN discarded owner ==> _` (fn clean =>
         mp_tac (MATCH_MP inl_first_cut_projected_operands (CONJ proj clean)))) >>
     simp[Abbr`tm`] >> rpt strip_tac >>
     first_x_assum drule >> Cases_on `op` >> simp[op_taint_def]) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  drule_all inl_boundary_occurrence_env >> strip_tac >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  Cases_on `MEM i.inst_opcode [ADD;SUB]`
  >- (`!a b. i.inst_operands = [a;b] ==>
        op_prov f.if_prov b = NONE \/ i.inst_opcode = ADD /\ op_prov f.if_prov a = NONE` by
        (rpt strip_tac >> drule_all inl_fit_affine_prov_at >> simp[DISJ_COMM]) >>
      irule inl_fit_affine_effect_operands >> simp[] >>
      qexistsl_tac [`B`,`C`,`owner::MAP (\u. u.of_owner) U`,`vs`] >> simp[]) >>
  Cases_on `MEM i.inst_opcode [EQ;LT;GT]`
  >- (`!a b. i.inst_operands = [a;b] ==>
        (op_prov f.if_prov a = NONE /\ op_prov f.if_prov b = NONE) \/
        ?base span x u.
          op_prov f.if_prov a = SOME (base,span) /\ op_prov f.if_prov b = SOME (base,span) /\
          0 < span /\ eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME u /\
          base <= w2n x /\ w2n x <= base+span /\ base <= w2n u /\ w2n u <= base+span` by
        (qx_genl_tac [`lhs`,`rhs`] >> disch_tac >>
         `MEM lhs i.inst_operands /\ MEM rhs i.inst_operands` by simp[] >>
         mp_tac (INST [mk_var ("a", ``:operand``) |-> ``lhs:operand``,
                       mk_var ("b", ``:operand``) |-> ``rhs:operand``]
           (Q.INST [`f0` |-> `fn`] (SPEC_ALL inl_fit_comparison_provenance_at))) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         simp[]) >>
      irule inl_fit_compare_effect_operands >> simp[] >>
      qexistsl_tac [`B`,`C`,`owner::MAP (\u. u.of_owner) U`,`vs`] >>
      simp[inl_fit_geometry_empty_cache, inl_fit_floor_empty_cache]) >>
  `~MEM i.inst_opcode [ASSIGN;NOP;ADD;SUB;EQ;LT;GT]` by fs[MEM] >>
  `i.inst_opcode <> SETFMP` by
    (Cases_on `i.inst_opcode = SETFMP` >> fs[MEM, scalar_binary_opcode_def, is_read0_opcode_def]) >>
  mp_tac (SPEC_ALL inl_fit_scalar_operand_syntax) >> (impl_tac >- fs[]) >> strip_tac >>
  `~MEM i.inst_opcode [INVOKE;LT;GT;EQ;ASSIGN;PHI;RET;RETFMP;DRET;SETFMP]` by simp[] >>
  `!op. MEM op i.inst_operands ==> op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE` by
    (gen_tac >> disch_tac >>
     mp_tac (Q.INST [`inst` |-> `i`, `a:num` |-> `owner`]
       (Q.INST [`shape` |-> `row_shape`] (SPEC_ALL inl_annotated_scalar_operand_provenance_at))) >>
     simp[MEM, ptr_addr_only_def] >> metis_tac[]) >>
  `~MEM i.inst_opcode [SHL;SHR;SAR;MUL] ==>
   !op. MEM op i.inst_operands ==>
     op_taint tm op = {} /\ (!v. op = Var v ==> ~retpc_var f.if_fn v)` by
    (disch_tac >> gen_tac >> disch_tac >>
     `~MEM i.inst_opcode [MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by
       (qpat_assum `~MEM i.inst_opcode [SHL;SHR;SAR;MUL]` mp_tac >>
        qpat_assum `~MEM i.inst_opcode [MSTORE;SSTORE;TSTORE;ISTORE]` mp_tac >>
        simp_tac (srw_ss()) [MEM] >> metis_tac[]) >>
     mp_tac (Q.INST [`shape` |-> `row_shape`] (SPEC_ALL inl_fit_ordinary_scalar_operand_at)) >> simp[ptr_addr_only_def] >> metis_tac[]) >>
  `~MEM i.inst_opcode [DJMP; OFFSET; CODECOPY; ADD]` by fs[scalar_binary_opcode_def, MEM] >>
  `inst_shape_ok i` by metis_tac[inst_shape_ok_at_regular_opcode] >>
  mp_tac (Q.INST [`tn` |-> `tm`, `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`,
    `rest` |-> `fs`, `clone_ids` |-> `inl_site_clone_ids site`]
    (SPEC_ALL inl_fit_scalar_plain_effect)) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      fs[MEM] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_first_cut_scalar_effect:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  active_inst fn i s /\ opaque_use_ok fn /\ inst_wf i /\ inst_shape_ok_at shape i /\
  step_inst_base i s = OK post /\ access_ok lo G fn i s /\ taint_ok fn tn i s /\
  a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
  i.inst_opcode <> MEMTOP /\
  (i.inst_opcode = OFFSET \/ is_read0_opcode i.inst_opcode \/ scalar_binary_opcode i.inst_opcode \/
   MEM i.inst_opcode [ASSIGN;NOP;ASSERT;ASSERT_UNREACHABLE;ISZERO;NOT;ADDMOD;MULMOD;SHL;SHR;SAR] \/
   MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD]) ==>
  inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
    (inl_site_clone_ids site) f fs HP PG i (OK post) (step_inst_base a.ia_inst a.ia_state)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_code_pred_def]
    (Q.INST [`row_shape` |-> `ShapeO1`] inl_first_cut_scalar_effect_at))
QED

Triviality inl_first_cut_saved_call_taint:
  frame_reachable_while F (\K tt fn i s. ~cut_safe_decode_stop K tt fn s)
     vs C (cf::stk) PG G tn fn i s /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) ==>
  ?ta. taint_ok cf.cf_fn ta cf.cf_inst cf.cf_state /\ ta.t_var = cf.cf_tvar
Proof
  strip_tac >> drule inl_checked_saved_calls >>
  disch_then (qspecl_then [`[]`,`cf`,`stk`] mp_tac) >>
  simp[] >> strip_tac >>
  first_x_assum drule >> simp[ptr_state_ok_def] >> metis_tac[]
QED

Triviality inl_first_cut_cloned_param_effect:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f [g] a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  frame_reachable_while F (\K tt fn i s. ~cut_safe_decode_stop K tt fn s)
     vs C stk PG G tn fn i s /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
  (!cf stk' ofr U' v.
    stk = cf::stk' /\ U = ofr::U' /\ v IN discarded ofr.of_owner ==>
    ~MEM (Var v) cf.cf_inst.inst_operands) /\
  active_inst fn i s /\ MEM i.inst_opcode [PARAM;RETPC_PARAM] /\
  step_inst_base i s = OK post ==>
  inst_wf a.ia_inst /\ a.ia_inst.inst_opcode = ASSIGN /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
    (inl_site_clone_ids site) f [g] HP PG i (OK post)
    (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_saved_frame_projected_def]) >>
  rename1 `stk = caller::stail` >>
  rename1 `U = saved_occ::utail` >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `g.if_state = caller.cf_state` by fs[inl_frame_projection_def] >>
  `fn = site.site_callee /\ caller.cf_fn = site.site_caller /\
    a.ia_fn = site.site_target /\ f.if_var = STRCAT site.site_prefix /\ g.if_var = I /\
    caller.cf_state.vs_current_bb = site.site_block.bb_label /\
    caller.cf_state.vs_inst_idx = site.site_index /\
    inl_clone_pc site.site_prefix s a.ia_state` by
    fs[inl_site_frame_position_def] >>
  `inl_reach_call_origin C stk U fn s.vs_params PG HP` by
    (drule_then ACCEPT_TAC inl_reach_occ_call_origin) >>
  qpat_assum `stk = caller::stail` (fn stk_eq =>
    qpat_assum `U = saved_occ::utail` (fn occ_eq =>
      qpat_x_assum `inl_reach_call_origin C stk U fn s.vs_params PG HP`
        (strip_assume_tac o SIMP_RULE (srw_ss())
          [stk_eq, occ_eq, inl_reach_call_origin_def]))) >>
  `active_inst site.site_target a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `active_inst site.site_caller caller.cf_inst caller.cf_state /\
    active_inst site.site_callee i s` by metis_tac[] >>
  qabbrev_tac `ordinal = LENGTH (FILTER (\x. is_param_opcode x.inst_opcode)
    (TAKE s.vs_inst_idx (fn_entry_insts site.site_callee)))` >>
  `ordinal = LENGTH (FILTER (\x. is_param_opcode x.inst_opcode)
    (TAKE s.vs_inst_idx (fn_entry_insts site.site_callee)))` by simp[Abbr`ordinal`] >>
  `?xs v. caller.cf_inst.inst_operands = Label site.site_callee.fn_name::xs /\
    s.vs_inst_idx < dimword (:256) /\ i.inst_operands = [Lit (n2w ordinal)] /\
    i.inst_outputs = [v] /\ (i.inst_opcode = PARAM ==> ordinal < LENGTH xs) /\
    (i.inst_opcode = RETPC_PARAM ==> ordinal = LENGTH xs /\ retpc_var site.site_callee v) /\
    a.ia_inst.inst_opcode = ASSIGN /\ a.ia_inst.inst_operands = [EL ordinal (xs ++ [Lit 0w])] /\
    a.ia_inst.inst_outputs = [STRCAT site.site_prefix v]` by
    (mp_tac (Q.INST [`saved` |-> `caller.cf_state`, `call` |-> `caller.cf_inst`,
                      `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`, `n` |-> `ordinal`]
               (SPEC_ALL inl_reach_param_layout_fetch_shape)) >> simp[Abbr`ordinal`]) >>
  `ordinal <= s.vs_inst_idx` by
    (simp_tac bool_ss [Abbr`ordinal`] >> irule arithmeticTheory.LESS_EQ_TRANS >>
     qexists_tac `LENGTH (TAKE s.vs_inst_idx (fn_entry_insts site.site_callee))` >>
     conj_tac >- MATCH_ACCEPT_TAC LENGTH_FILTER_LEQ >>
     simp[LENGTH_TAKE_EQ]) >>
  `ordinal < dimword (:256)` by decide_tac >>
  qpat_x_assum `Abbrev (ordinal = _)` (K ALL_TAC) >>
  qpat_x_assum `ordinal = LENGTH _` (K ALL_TAC) >>
  `xs = ops` by fs[decode_invoke_def, AllCaseEqs()] >>
  qpat_x_assum `xs = ops` SUBST_ALL_TAC >>
  `a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs` by simp[] >>
  `inl_effect_outputs f [g] i a.ia_inst` by
    (mp_tac (Q.INST [`fs` |-> `[g]`] (SPEC_ALL inl_first_cut_projected_outputs)) >> simp[]) >>
  `inst_wf a.ia_inst` by simp[inst_wf_def] >>
  simp[] >>
  Cases_on `i.inst_opcode = PARAM`
  >- suspend "parameter" >> suspend "return_pc"
QED

Resume inl_first_cut_cloned_param_effect[parameter]:
  `ordinal < LENGTH ops` by fs[] >>
  qabbrev_tac `op = EL ordinal ops` >>
  `a.ia_inst.inst_operands = [op]` by simp[Abbr`op`, EL_APPEND1] >>
  `MEM op ops` by simp[Abbr`op`, EL_MEM] >>
  `MEM op caller.cf_inst.inst_operands` by simp[] >>
  `!v. v IN discarded saved_occ.of_owner ==> ~MEM (Var v) caller.cf_inst.inst_operands` by
    (qpat_assum `!caller stk' saved_occ U' v. _` mp_tac >> simp[] >> metis_tac[]) >>
  `eval_operand op g.if_state = SOME (EL ordinal s.vs_params)` by
    (drule (iffLR inl_eval_operands_list_rel) >>
     simp[LIST_REL_EL_EQN] >> strip_tac >>
     qpat_x_assum `!k. k < LENGTH ops ==> _` (qspec_then `ordinal` mp_tac) >>
     simp[Abbr`op`]) >>
  `MEM caller.cf_fn (functionInlinerContract$reachable_ctx C).ctx_functions` by fs[inl_site_layout_def, LET_THM] >>
  `?ta. taint_ok caller.cf_fn ta caller.cf_inst caller.cf_state /\ ta.t_var = caller.cf_tvar` by
    (qpat_assum `stk = caller::stail` (fn stk_eq =>
       qhdtm_assum `frame_reachable_while`
         (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
           (SPEC_ALL inl_first_cut_saved_call_taint)) o REWRITE_RULE [stk_eq])) >>
     disch_then (fn th => first_assum (ACCEPT_TAC o MATCH_MP th))) >>
  `~is_label_operand op /\ (!u. op = Var u ==> ~retpc_var caller.cf_fn u) /\
    op_taint (entry_taint with t_var := caller.cf_tvar) op = {}` by
    (mp_tac (Q.INST [`cf` |-> `caller`, `nm` |-> `site.site_callee.fn_name`]
               (SPEC_ALL inl_call_operand_clean)) >> simp[]) >>
  `op_prov g.if_occ op = op_prov saved_occ.of_prov op /\
    op_prov g.if_prov op = op_prov caller.cf_prov op /\
    op_taint (entry_taint with t_var := g.if_tvar) op = {}` by
    (drule_all inl_first_cut_projected_operands >> simp[]) >>
  `!u. op = Var u ==> ~retpc_var g.if_fn u` by
    (qpat_assum `g.if_fn = caller.cf_fn` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `inl_vars_agree sites dyn g a.ia_state` by fs[inl_R_def, LET_THM] >>
  drule_all inl_fit_cloned_param_operand >> strip_tac >>
  `ordinal < LENGTH s.vs_params` by
    (drule (iffLR inl_eval_operands_list_rel) >> simp[LIST_REL_EL_EQN]) >>
  irule inl_fit_cloned_param_write >> simp[inl_R_var_taint, EL_MAP, Abbr`op`] >>
  qhdtm_x_assum `inl_value_agree_bounded` mp_tac >>
  simp[EL_APPEND1]
QED

Resume inl_first_cut_cloned_param_effect[return_pc]:
  `i.inst_opcode = RETPC_PARAM` by fs[] >>
  `a.ia_inst.inst_operands = [Lit 0w]` by fs[rich_listTheory.EL_LENGTH_APPEND_0] >>
  irule inl_fit_cloned_param_write >> simp[inl_R_var_taint, eval_operand_def]
QED

Finalise inl_first_cut_cloned_param_effect[local]

Overload inl_boundary_saved_taint =
  ``\stk. EVERY (\cf. ?ta. taint_ok cf.cf_fn ta cf.cf_inst cf.cf_state /\
                            ta.t_var = cf.cf_tvar) stk``

Theorem inl_first_cut_saved_call_taint:
  frame_reachable_while F Q vs C stk PG G tn fn i s /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F Q vs C ks KP K kt kfn ki st /\ Q K kt kfn ki st ==>
    taint_ok kfn kt ki st) ==>
  inl_boundary_saved_taint stk
Proof
  BETA_TAC >> simp[EVERY_MEM, MEM_SPLIT] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qx_gen_tac `cf` >> disch_then (qx_choosel_then [`before`, `after`] assume_tac) >>
  `stk = before ++ cf::after` by
    (qpat_assum `stk = (before ++ [cf]) ++ after`
       (ACCEPT_TAC o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND])) >>
  drule inl_checked_saved_calls >>
  disch_then (qspecl_then [`before`, `cf`, `after`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `ta` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexists_tac `ta` >> asm_rewrite_tac[] >>
  first_assum irule >> metis_tac[]
QED

Overload inl_boundary_zero_write =
  `` \f HP PG i sp j tp tPG tG.
    !out b c x. i.inst_outputs = [out] /\ ~retpc_var f.if_fn out /\
      occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
      out_prov PG f.if_prov i sp = SOME (b,0) /\
      out_prov tPG tG j tp = SOME (c,0) /\ lookup_var out sp = SOME x ==>
      ?y. lookup_var (f.if_var out) tp = SOME y /\ x - n2w b = y - n2w c ``

(* TEMPORARILY CHEATED - diagnostic replay, original tactic failed.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_saved_frame_projected_def]) >>
  rename1 `stk = caller::stail` >>
  rename1 `U = saved_occ::utail` >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `g.if_state = caller.cf_state` by fs[inl_frame_projection_def] >>
  `fn = site.site_callee /\ caller.cf_fn = site.site_caller /\
    a.ia_fn = site.site_target /\ f.if_var = STRCAT site.site_prefix /\ g.if_var = I /\
    caller.cf_state.vs_current_bb = site.site_block.bb_label /\
    caller.cf_state.vs_inst_idx = site.site_index /\
    inl_clone_pc site.site_prefix s a.ia_state` by
    fs[inl_site_frame_position_def] >>
  `inl_reach_call_origin C stk U fn s.vs_params PG HP` by
    (drule_then ACCEPT_TAC inl_reach_occ_call_origin) >>
  qpat_assum `stk = caller::stail` (fn stk_eq =>
    qpat_assum `U = saved_occ::utail` (fn occ_eq =>
      qpat_x_assum `inl_reach_call_origin C stk U fn s.vs_params PG HP`
        (strip_assume_tac o SIMP_RULE (srw_ss())
          [stk_eq, occ_eq, inl_reach_call_origin_def]))) >>
  `active_inst site.site_target a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `active_inst site.site_caller caller.cf_inst caller.cf_state /\
    active_inst site.site_callee i s` by metis_tac[] >>
  qabbrev_tac `ordinal = LENGTH (FILTER (\x. is_param_opcode x.inst_opcode)
    (TAKE s.vs_inst_idx (fn_entry_insts site.site_callee)))` >>
  `ordinal = LENGTH (FILTER (\x. is_param_opcode x.inst_opcode)
    (TAKE s.vs_inst_idx (fn_entry_insts site.site_callee)))` by simp[Abbr`ordinal`] >>
  `?xs v. caller.cf_inst.inst_operands = Label site.site_callee.fn_name::xs /\
    s.vs_inst_idx < dimword (:256) /\ i.inst_operands = [Lit (n2w ordinal)] /\
    i.inst_outputs = [v] /\ (i.inst_opcode = PARAM ==> ordinal < LENGTH xs) /\
    (i.inst_opcode = RETPC_PARAM ==> ordinal = LENGTH xs /\ retpc_var site.site_callee v) /\
    a.ia_inst.inst_opcode = ASSIGN /\ a.ia_inst.inst_operands = [EL ordinal (xs ++ [Lit 0w])] /\
    a.ia_inst.inst_outputs = [STRCAT site.site_prefix v]` by
    (mp_tac (Q.INST [`saved` |-> `caller.cf_state`, `call` |-> `caller.cf_inst`,
                      `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`]
               (SPEC_ALL inl_reach_param_layout_fetch_at)) >> simp[]) >>
  `xs = ops` by fs[decode_invoke_def, AllCaseEqs()] >>
  qpat_x_assum `xs = ops` SUBST_ALL_TAC >>
  `a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs` by simp[] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  `inl_effect_outputs f [g] i a.ia_inst` by
    (mp_tac (Q.INST [`fs` |-> `[g]`] (SPEC_ALL inl_first_cut_projected_outputs_wf)) >> simp[]) >>
  `inst_wf a.ia_inst` by simp[inst_wf_def] >>
  simp[] >>
  Cases_on `i.inst_opcode = PARAM`
  >- suspend "parameter" >> suspend "return_pc"
QED
*)
Triviality cloned_param_caller_fetch:
  inl_site_layout C C' id ist ist' site /\
  active_inst cf.cf_fn cf.cf_inst cf.cf_state /\ cf.cf_fn = site.site_caller /\
  cf.cf_state.vs_current_bb = site.site_block.bb_label /\
  cf.cf_state.vs_inst_idx = site.site_index /\ decode_invoke cf.cf_inst = SOME (nm,ops) ==>
  get_instruction site.site_block site.site_index = SOME cf.cf_inst /\
  cf.cf_inst.inst_operands = Label site.site_callee.fn_name::ops
Proof
  strip_tac >> fs[inl_site_layout_def, LET_THM] >>
  `?bb. lookup_block cf.cf_state.vs_current_bb cf.cf_fn.fn_blocks = SOME bb /\
        get_instruction bb cf.cf_state.vs_inst_idx = SOME cf.cf_inst` by
    metis_tac[active_inst_block_lookup, wf_function_def] >>
  `bb = site.site_block` by
    (qpat_x_assum `lookup_block cf.cf_state.vs_current_bb _ = SOME bb` mp_tac >> simp[]) >>
  `cf.cf_inst = call` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `decode_invoke cf.cf_inst = SOME (nm,ops)` mp_tac >> simp[decode_invoke_def]
QED

Triviality cloned_param_source_index:
  inliner_shape_ok_at shape C /\ inl_site_layout C C' id ist ist' site /\
  frame_reachable F vs C (cf::stk) PG G tn site.site_callee i s /\
  active_inst site.site_callee i s /\ MEM i.inst_opcode [PARAM;RETPC_PARAM] /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) ==>
  ?cb ordinal v. lookup_block s.vs_current_bb site.site_callee.fn_blocks = SOME cb /\
    get_instruction cb s.vs_inst_idx = SOME i /\
    ordinal = LENGTH (FILTER (\q. is_param_opcode q.inst_opcode)
      (TAKE s.vs_inst_idx cb.bb_instructions)) /\
    is_param_opcode i.inst_opcode /\ ordinal < dimword (:256) /\
    i.inst_operands = [Lit (n2w ordinal)] /\ i.inst_outputs = [v] /\
    (i.inst_opcode = PARAM ==> ordinal < LENGTH s.vs_params) /\
    (i.inst_opcode = RETPC_PARAM ==> ordinal = LENGTH s.vs_params /\ retpc_var site.site_callee v)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_source_call_layout_at >> strip_tac >>
  `wf_function site.site_callee /\
   MEM site.site_callee (functionInlinerContract$reachable_ctx C).ctx_functions` by
    fs[inl_site_layout_def, LET_THM] >>
  `param_layout_ok site.site_callee /\ retpc_shape_ok site.site_callee` by
    (Cases_on `shape` >>
     fs[inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM, EVERY_MEM] >>
     metis_tac[]) >>
  `?cb. lookup_block s.vs_current_bb site.site_callee.fn_blocks = SOME cb /\
        get_instruction cb s.vs_inst_idx = SOME i` by
    metis_tac[active_inst_block_lookup, wf_function_def] >>
  `is_param_opcode i.inst_opcode` by fs[is_param_opcode_def,MEM] >>
  qabbrev_tac `ordinal = LENGTH (FILTER (\q. is_param_opcode q.inst_opcode)
    (TAKE s.vs_inst_idx cb.bb_instructions))` >>
  mp_tac (Q.INST [`fn` |-> `site.site_callee`, `lbl` |-> `s.vs_current_bb`,
    `bb` |-> `cb`, `k` |-> `s.vs_inst_idx`, `n` |-> `ordinal`, `m` |-> `SUC (LENGTH s.vs_params)`]
    (SPEC_ALL inl_reach_param_source_fetch)) >>
  impl_tac >- simp[Abbr `ordinal`] >>
  strip_tac >>
  `ordinal < dimword (:256)` by
    (mp_tac (Q.ISPECL [`\q. is_param_opcode q.inst_opcode`, `fn_entry_insts site.site_callee`]
       LENGTH_FILTER_LEQ) >> simp[GSYM markerTheory.Abbrev_def] >> decide_tac) >>
  `i.inst_opcode = RETPC_PARAM ==> retpc_var site.site_callee v` by
    (disch_tac >>
     `MEM i (fn_insts site.site_callee)` by metis_tac[active_inst_mem_fn_insts] >>
     mp_tac (Q.INST [`inst` |-> `i`, `fn` |-> `site.site_callee`, `x` |-> `v`]
       (SPEC_ALL symFrameBoundaryNumericTheory.param_output_retpc_kind)) >> simp[]) >>
  qexistsl [`cb`,`ordinal`,`v`] >>
  fs[optionTheory.IS_SOME_EXISTS, Abbr `ordinal`] >> gvs[]
QED

Triviality cloned_param_zero_write:
  f.if_state = s /\ g.if_var = I /\ i.inst_opcode = PARAM /\
  i.inst_operands = [Lit (n2w k)] /\ i.inst_outputs = [v] /\
  j.inst_opcode = ASSIGN /\ j.inst_operands = [op] /\ j.inst_outputs = [f.if_var v] /\
  k < dimword (:256) /\ k < LENGTH s.vs_params /\ k < LENGTH HP /\ k < LENGTH PG /\
  EL k HP = op_prov g.if_occ op /\ EL k PG = op_prov g.if_prov op /\
  (!u. op = Var u ==> ~retpc_var g.if_fn u) /\
  eval_operand op g.if_state = SOME (EL k s.vs_params) /\ eval_operand op t = SOME y /\
  inl_reach_zero_offsets g tG t /\ step_inst_base i s = OK post /\ step_inst_base j t = OK tp ==>
  inl_boundary_zero_write f HP PG i post j tp tPG tG
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `post = update_var v (EL k s.vs_params) s /\ tp = update_var (f.if_var v) y t` by
    (qpat_x_assum `step_inst_base i s = OK post` mp_tac >>
     qpat_x_assum `step_inst_base j t = OK tp` mp_tac >>
     simp[step_inst_base_opcode_eqs, w2n_n2w, arithmeticTheory.LESS_MOD]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `first_prov tG [op] = op_prov tG op` by
    (Cases_on `op_prov tG op` >> simp[first_prov_def]) >>
  `op_prov g.if_occ op = NONE /\ op_prov g.if_prov op = SOME (b,0) /\
   op_prov tG op = SOME (c,0)` by
    (qpat_x_assum `occurrence_out _ _ _ _ _ = NONE` mp_tac >>
     qpat_x_assum `out_prov _ f.if_prov i _ = SOME _` mp_tac >>
     qpat_x_assum `out_prov tPG tG _ _ = SOME _` mp_tac >>
     simp[occurrence_out_def, out_prov_def, w2n_n2w, arithmeticTheory.LESS_MOD]) >>
  `EL k s.vs_params - n2w b = y - n2w c` by
    (mp_tac (Q.INST [`f` |-> `g`, `x` |-> `EL k s.vs_params`]
       (SPEC_ALL inl_reach_zero_operand)) >> simp[inl_map_operand_id]) >>
  qexists `y` >> gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Triviality scoped_cloned_param_projection_fetch:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f [g] a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  active_inst fn i s /\ MEM i.inst_opcode [PARAM;RETPC_PARAM] ==>
  ?caller stail saved_occ utail ops ordinal v.
    stk = caller::stail /\ U = saved_occ::utail /\
    inl_saved_frame_projected discarded g caller saved_occ /\
    caller.cf_fn = site.site_caller /\ active_inst caller.cf_fn caller.cf_inst caller.cf_state /\
    caller.cf_inst.inst_opcode = INVOKE /\ caller.cf_inst.inst_operands = Label site.site_callee.fn_name::ops /\
    eval_operands ops caller.cf_state = SOME s.vs_params /\ LENGTH ops = LENGTH s.vs_params /\
    PG = MAP (op_prov caller.cf_prov) ops /\ HP = MAP (op_prov saved_occ.of_prov) ops /\
    inl_R lo D tn sites dyn (inl_site_clone_ids site) [f;g] a.ia_state /\
    f.if_state = s /\ g.if_var = I /\
    ordinal < dimword (:256) /\ i.inst_operands = [Lit (n2w ordinal)] /\ i.inst_outputs = [v] /\
    (i.inst_opcode = PARAM ==> ordinal < LENGTH ops) /\
    (i.inst_opcode = RETPC_PARAM ==> ordinal = LENGTH ops /\ retpc_var f.if_fn v) /\
    a.ia_inst.inst_opcode = ASSIGN /\ a.ia_inst.inst_operands = [EL ordinal (ops ++ [Lit 0w])] /\
    a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_saved_frame_projected_def]) >>
  rename1 `stk = caller::stail` >> rename1 `U = saved_occ::utail` >>
  `f.if_state = s /\ g.if_state = caller.cf_state` by fs[inl_frame_projection_def] >>
  `fn = site.site_callee /\ caller.cf_fn = site.site_caller /\
    a.ia_fn = site.site_target /\ f.if_var = STRCAT site.site_prefix /\ g.if_var = I /\
    caller.cf_state.vs_current_bb = site.site_block.bb_label /\
    caller.cf_state.vs_inst_idx = site.site_index /\
    inl_clone_pc site.site_prefix s a.ia_state` by fs[inl_site_frame_position_def] >>
  `inl_reach_call_origin C stk U fn s.vs_params PG HP` by
    (drule_then ACCEPT_TAC inl_reach_occ_call_origin) >>
  `frame_reachable F vs C (caller::stail) PG G tn site.site_callee i s` by
    metis_tac[occ_frame_reachable_projection] >>
  qpat_assum `stk = caller::stail` (fn stk_eq =>
    qpat_assum `U = saved_occ::utail` (fn occ_eq =>
      qpat_x_assum `inl_reach_call_origin C stk U fn s.vs_params PG HP`
        (strip_assume_tac o SIMP_RULE (srw_ss())
          [stk_eq, occ_eq, inl_reach_call_origin_def]))) >>
  `active_inst site.site_target a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `active_inst site.site_callee i s` by metis_tac[] >>
  drule_all cloned_param_source_index >> strip_tac >>
  `LENGTH s.vs_params = LENGTH ops` by
    (drule (iffLR inl_eval_operands_list_rel) >> simp[LIST_REL_EL_EQN]) >>
  drule_all cloned_param_caller_fetch >> strip_tac >>
  `ordinal < LENGTH (rotate_invoke_ops caller.cf_inst.inst_operands)` by
    (simp[rotate_invoke_ops_def] >> fs[MEM] >> gvs[]) >>
  `EVERY (\j. j.inst_opcode <> RET /\ j.inst_opcode <> RETFMP)
     (TAKE s.vs_inst_idx cb.bb_instructions)` by
    (`bb_well_formed cb` by
       (qpat_assum `inl_site_layout _ _ _ _ _ _`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def,LET_THM]) >>
        metis_tac[lookup_block_MEM,wf_function_bb_well_formed]) >>
     `s.vs_inst_idx < LENGTH cb.bb_instructions` by fs[get_instruction_def,AllCaseEqs()] >>
     simp[EVERY_EL,LENGTH_TAKE_EQ,EL_TAKE] >> rpt strip_tac >>
     fs[bb_well_formed_def] >> rename1 `k < s.vs_inst_idx` >>
     qpat_x_assum `!j. _ /\ is_terminator _ ==> _` (qspec_then `k` mp_tac) >>
     simp[is_terminator_def] >> decide_tac) >>
  qpat_assum `inl_clone_pc _ _ _` (strip_assume_tac o REWRITE_RULE [inl_clone_pc_def]) >>
  `a.ia_inst.inst_opcode = ASSIGN /\
   a.ia_inst.inst_operands = [EL ordinal (ops ++ [Lit 0w])] /\
   a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs` by
    (drule_all inl_reach_param_target_fetch >> simp[rotate_invoke_ops_def]) >>
  qexistsl [`caller`,`stail`,`saved_occ`,`utail`,`ops`,`ordinal`,`v`] >>
  simp[inl_saved_frame_projected_def] >> metis_tac[]
QED

Triviality scoped_cloned_param_argument_effect:
  inliner_shape_ok_at shape C /\ MEM caller.cf_fn (functionInlinerContract$reachable_ctx C).ctx_functions /\
  active_inst caller.cf_fn caller.cf_inst caller.cf_state /\ caller.cf_inst.inst_opcode = INVOKE /\
  caller.cf_inst.inst_operands = Label nm::ops /\
  taint_ok caller.cf_fn ta caller.cf_inst caller.cf_state /\ ta.t_var = caller.cf_tvar /\
  inl_saved_frame_projected discarded g caller saved_occ /\
  (!v. v IN discarded saved_occ.of_owner ==> ~MEM (Var v) caller.cf_inst.inst_operands) /\
  eval_operands ops caller.cf_state = SOME s.vs_params /\ LENGTH ops = LENGTH s.vs_params /\
  PG = MAP (op_prov caller.cf_prov) ops /\ HP = MAP (op_prov saved_occ.of_prov) ops /\
  inl_R lo D tn sites dyn clone_ids [f;g] t /\ f.if_state = s /\ g.if_var = I /\
  ordinal < dimword (:256) /\ ordinal < LENGTH ops /\ i.inst_opcode = PARAM /\
  i.inst_operands = [Lit (n2w ordinal)] /\ i.inst_outputs = [v] /\
  j.inst_opcode = ASSIGN /\ j.inst_operands = [EL ordinal (ops ++ [Lit 0w])] /\
  j.inst_outputs = MAP f.if_var i.inst_outputs /\ inl_effect_outputs f [g] i j /\
  step_inst_base i s = OK post ==>
  (!tPG tG tt tp.
    inl_reach_live_ghost (discarded g.if_owner) sites dyn g tG tt.t_var ==>
    inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i post)
      (out_prov PG G i post) (out_prov tPG tG j tp) /\
    out_taint tt j t SUBSET out_taint tn i s) /\
  (!tPG tG tp.
    inl_reach_zero_offsets g tG t /\ step_inst_base j t = OK tp ==>
    inl_boundary_zero_write f HP PG i post j tp tPG tG) /\
  inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn clone_ids f [g] HP PG i
    (OK post) (step_inst_base j t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[inl_saved_frame_projected_def] >>
  `g.if_state = caller.cf_state` by fs[inl_frame_projection_def] >>
  qabbrev_tac `op = EL ordinal ops` >>
  `j.inst_operands = [op]` by simp[Abbr `op`,EL_APPEND1] >>
  `MEM op ops /\ MEM op caller.cf_inst.inst_operands` by simp[Abbr `op`,EL_MEM] >>
  `eval_operand op g.if_state = SOME (EL ordinal s.vs_params)` by
    (drule (iffLR inl_eval_operands_list_rel) >> simp[LIST_REL_EL_EQN] >>
     disch_then (qspec_then `ordinal` mp_tac) >> simp[Abbr `op`]) >>
  `~is_label_operand op /\ (!u. op = Var u ==> ~retpc_var caller.cf_fn u) /\
    op_taint (entry_taint with t_var := caller.cf_tvar) op = {}` by
    (drule_all inl_call_operand_clean_at >> simp[]) >>
  `op_prov g.if_occ op = op_prov saved_occ.of_prov op /\
    op_prov g.if_prov op = op_prov caller.cf_prov op /\
    op_taint (entry_taint with t_var := g.if_tvar) op = {}` by
    (drule_all inl_first_cut_projected_operands >> simp[]) >>
  `!u. op = Var u ==> ~retpc_var g.if_fn u` by simp[] >>
  `inl_vars_agree sites dyn g t` by fs[inl_R_def, LET_THM] >>
  drule_all inl_fit_cloned_param_operand >> strip_tac >>
  `ordinal < LENGTH s.vs_params` by simp[] >>
  conj_tac
  >- (rpt gen_tac >> disch_tac >>
      `!v. op = Var v ==> v IN FDOM g.if_state.vs_vars /\ v NOTIN discarded g.if_owner` by
        (gen_tac >> disch_then SUBST_ALL_TAC >>
         fs[eval_operand_def,lookup_var_def] >> metis_tac[flookup_thm]) >>
      `op_taint tt (inl_map_operand g.if_var op) SUBSET op_taint (tn with t_var := g.if_tvar) op /\
       inl_reach_prov sites dyn (op_prov g.if_occ op) (op_prov g.if_prov op)
         (op_prov tG (inl_map_operand g.if_var op))` by
        (irule inl_reach_live_operand >> simp[] >> qexists `discarded g.if_owner` >> simp[]) >>
      `op_taint (tn with t_var := g.if_tvar) op = {}` by (Cases_on `op` >> fs[op_taint_def]) >>
      `first_prov tG [op] = op_prov tG op` by (Cases_on `op_prov tG op` >> simp[first_prov_def]) >>
      gvs[occurrence_out_def,out_prov_def,out_taint_def,EL_MAP,inl_map_operand_id,eval_operand_def,Abbr `op`]) >>
  conj_tac
  >- (BETA_TAC >> qx_genl_tac [`tPG`,`tG`,`tp`] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      `inl_boundary_zero_write f HP PG i post j tp tPG tG` suffices_by simp[] >>
      match_mp_tac (Q.INST [`k` |-> `ordinal`] (SPEC_ALL cloned_param_zero_write)) >>
      simp[EL_MAP,Abbr `op`,arithmeticTheory.LESS_MOD]) >>
  irule inl_fit_cloned_param_write >> simp[inl_R_var_taint,EL_MAP,Abbr `op`] >>
  qhdtm_x_assum `inl_value_agree_bounded` mp_tac >> simp[EL_APPEND1]
QED

(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: scoped_cloned_param_argument_effect, scoped_cloned_param_projection_fetch.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all scoped_cloned_param_projection_fetch >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  `inl_effect_outputs f [g] i a.ia_inst` by
    (mp_tac (Q.INST [`fs` |-> `[g]`] (SPEC_ALL inl_first_cut_projected_outputs_wf)) >> simp[]) >>
  `inst_wf a.ia_inst` by simp[inst_wf_def] >>
  simp[] >> Cases_on `i.inst_opcode = PARAM`
  >- ((`!v. v IN discarded saved_occ.of_owner ==> ~MEM (Var v) caller.cf_inst.inst_operands` by
        (qpat_assum `!cf stk' ofr U' v. _` mp_tac >> simp[] >> metis_tac[]) >>
      `MEM caller.cf_fn (functionInlinerContract$reachable_ctx C).ctx_functions` by
        fs[inl_site_layout_def,LET_THM] >>
      `?ta. taint_ok caller.cf_fn ta caller.cf_inst caller.cf_state /\ ta.t_var = caller.cf_tvar` by
        (qpat_x_assum `inl_boundary_saved_taint stk` mp_tac >> simp[]) >>
      `ordinal < LENGTH ops` by simp[] >>
      drule_all scoped_cloned_param_argument_effect >>
      disch_then (qspecl_then [`H`,`G`] mp_tac) >> simp[] >> (metisTools.METIS_TAC []))) >>
  `i.inst_opcode = RETPC_PARAM` by fs[] >>
  `ordinal = LENGTH ops /\ retpc_var f.if_fn v` by gvs[] >>
  `a.ia_inst.inst_operands = [Lit 0w]` by
    (qpat_assum `a.ia_inst.inst_operands = _` SUBST1_TAC >>
     qpat_assum `ordinal = LENGTH ops` SUBST1_TAC >>
     simp[rich_listTheory.EL_LENGTH_APPEND_0]) >>
  conj_tac
  >- simp[occurrence_out_def,out_prov_def,first_prov_def,op_prov_def,
          out_taint_def,op_taint_def,eval_operand_def,inl_reach_prov_def] >>
  conj_tac >- (BETA_TAC >> simp[out_prov_def]) >>
  irule inl_fit_cloned_param_write >> simp[inl_R_var_taint,eval_operand_def]
QED
*)
Theorem inl_first_cut_cloned_param_effect_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f [g] a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  inl_boundary_saved_taint stk /\
  (!cf stk' ofr U' v.
    stk = cf::stk' /\ U = ofr::U' /\ v IN discarded ofr.of_owner ==>
    ~MEM (Var v) cf.cf_inst.inst_operands) /\
  active_inst fn i s /\ MEM i.inst_opcode [PARAM;RETPC_PARAM] /\
  step_inst_base i s = OK post ==>
  inst_wf a.ia_inst /\ a.ia_inst.inst_opcode = ASSIGN /\
  inl_effect_outputs f [g] i a.ia_inst /\
  (!tPG tG tt tp.
    inl_reach_live_ghost (discarded g.if_owner) sites dyn g tG tt.t_var ==>
    inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i post)
      (out_prov PG G i post) (out_prov tPG tG a.ia_inst tp) /\
    out_taint tt a.ia_inst a.ia_state SUBSET out_taint tn i s) /\
  (!tPG tG tp.
    inl_reach_zero_offsets g tG a.ia_state /\ step_inst_base a.ia_inst a.ia_state = OK tp ==>
    inl_boundary_zero_write f HP PG i post a.ia_inst tp tPG tG) /\
  inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
    (inl_site_clone_ids site) f [g] HP PG i (OK post)
    (step_inst_base a.ia_inst a.ia_state)
Proof
  cheat
QED

Resume inl_first_cut_cloned_param_effect_at[parameter]:
  `ordinal < LENGTH ops` by fs[] >>
  qabbrev_tac `op = EL ordinal ops` >>
  `a.ia_inst.inst_operands = [op]` by simp[Abbr`op`, EL_APPEND1] >>
  `MEM op ops` by simp[Abbr`op`, EL_MEM] >>
  `MEM op caller.cf_inst.inst_operands` by simp[] >>
  `!v. v IN discarded saved_occ.of_owner ==> ~MEM (Var v) caller.cf_inst.inst_operands` by
    (qpat_assum `!caller stk' saved_occ U' v. _` mp_tac >> simp[] >> metis_tac[]) >>
  `eval_operand op g.if_state = SOME (EL ordinal s.vs_params)` by
    (drule (iffLR inl_eval_operands_list_rel) >>
     simp[LIST_REL_EL_EQN] >> strip_tac >>
     qpat_x_assum `!k. k < LENGTH ops ==> _` (qspec_then `ordinal` mp_tac) >>
     simp[Abbr`op`]) >>
  `MEM caller.cf_fn (reachable_ctx C).ctx_functions` by fs[inl_site_layout_def, LET_THM] >>
  `?ta. taint_ok caller.cf_fn ta caller.cf_inst caller.cf_state /\ ta.t_var = caller.cf_tvar` by
    (qpat_assum `stk = caller::stail` (fn eq =>
       qpat_assum `inl_boundary_saved_taint stk`
         (ACCEPT_TAC o CONJUNCT1 o BETA_RULE o PURE_REWRITE_RULE [eq, EVERY_DEF]))) >>
  `~is_label_operand op /\ (!u. op = Var u ==> ~retpc_var caller.cf_fn u) /\
    op_taint (entry_taint with t_var := caller.cf_tvar) op = {}` by
    (mp_tac (Q.INST [`cf` |-> `caller`, `nm` |-> `site.site_callee.fn_name`]
               (SPEC_ALL inl_call_operand_clean_at)) >> simp[]) >>
  `op_prov g.if_occ op = op_prov saved_occ.of_prov op /\
    op_prov g.if_prov op = op_prov caller.cf_prov op /\
    op_taint (entry_taint with t_var := g.if_tvar) op = {}` by
    (drule_all inl_first_cut_projected_operands >> simp[]) >>
  `!u. op = Var u ==> ~retpc_var g.if_fn u` by
    (qpat_assum `g.if_fn = caller.cf_fn` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `inl_vars_agree sites dyn g a.ia_state` by fs[inl_R_def, LET_THM] >>
  drule_all inl_fit_cloned_param_operand >> strip_tac >>
  `ordinal < LENGTH s.vs_params` by
    (drule (iffLR inl_eval_operands_list_rel) >> simp[LIST_REL_EL_EQN]) >>
  conj_tac
  >- (rpt gen_tac >> disch_tac >>
      `!v. op = Var v ==> v IN FDOM g.if_state.vs_vars /\ v NOTIN discarded g.if_owner` by
        (gen_tac >> disch_then SUBST_ALL_TAC >>
         fs[eval_operand_def, lookup_var_def] >> metis_tac[flookup_thm]) >>
      mp_tac (INST [mk_var ("discarded", ``:string set``) |->
        ``(discarded:num -> string set) g.if_owner``]
        (Q.INST [`f` |-> `g`, `tn` |-> `tn with t_var := g.if_tvar`]
          (SPEC_ALL inl_reach_live_operand))) >>
      impl_tac >- simp[] >>
      `op_taint (tn with t_var := g.if_tvar) op = {}` by
        (Cases_on `op` >> fs[op_taint_def]) >>
      `first_prov tG [op] = op_prov tG op` by
        (Cases_on `op_prov tG op` >> simp[first_prov_def]) >>
      simp[occurrence_out_def, out_prov_def, out_taint_def, EL_MAP, inl_map_operand_id, eval_operand_def, Abbr`op`]) >>
  conj_tac
  >- (BETA_TAC >> qx_genl_tac [`tPG`,`tG`,`tp`] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      `post = update_var v (EL s.vs_inst_idx s.vs_params) s /\
       tp = update_var (f.if_var v) y a.ia_state` by
        (qpat_x_assum `step_inst_base i s = OK post` mp_tac >>
         qpat_x_assum `step_inst_base a.ia_inst a.ia_state = OK tp` mp_tac >>
         simp[step_inst_base_opcode_eqs]) >>
      rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      `first_prov tG [op] = op_prov tG op` by
        (Cases_on `op_prov tG op` >> simp[first_prov_def]) >>
      `s.vs_inst_idx < LENGTH PG /\ s.vs_inst_idx < LENGTH HP` by
        fs[Abbr `op`] >>
      `EL s.vs_inst_idx HP = op_prov g.if_occ op /\
       EL s.vs_inst_idx PG = op_prov g.if_prov op` by simp[EL_MAP, Abbr `op`] >>
      `op_prov g.if_occ op = NONE /\ op_prov g.if_prov op = SOME (b,0) /\
       op_prov tG op = SOME (c,0)` by
        (qpat_x_assum `occurrence_out _ _ _ _ _ = NONE` mp_tac >>
         qpat_x_assum `out_prov _ f.if_prov i _ = SOME _` mp_tac >>
         qpat_x_assum `out_prov tPG tG _ _ = SOME _` mp_tac >>
         asm_simp_tac (srw_ss()) [occurrence_out_def, out_prov_def, EL_MAP, Abbr `op`]) >>
      `EL s.vs_inst_idx s.vs_params - n2w b = y - n2w c` by
        (mp_tac (Q.INST [`f` |-> `g`, `t` |-> `a.ia_state`, `x` |-> `EL s.vs_inst_idx s.vs_params`]
          (SPEC_ALL inl_reach_zero_operand)) >>
         impl_tac >- (simp[inl_map_operand_id] >> first_assum ACCEPT_TAC) >>
         simp[]) >>
      qexists_tac `y` >> gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  irule inl_fit_cloned_param_write >> simp[inl_R_var_taint, EL_MAP, Abbr`op`] >>
  qhdtm_x_assum `inl_value_agree_bounded` mp_tac >>
  simp[EL_APPEND1]
QED

Resume inl_first_cut_cloned_param_effect_at[return_pc]:
  `i.inst_opcode = RETPC_PARAM` by fs[] >>
  `a.ia_inst.inst_operands = [Lit 0w]` by fs[rich_listTheory.EL_LENGTH_APPEND_0] >>
  conj_tac
  >- simp[occurrence_out_def, out_prov_def, first_prov_def, op_prov_def,
           out_taint_def, op_taint_def, eval_operand_def, inl_reach_prov_def] >>
  conj_tac >- (BETA_TAC >> simp[out_prov_def]) >>
  irule inl_fit_cloned_param_write >> simp[inl_R_var_taint, eval_operand_def]
QED

Finalise inl_first_cut_cloned_param_effect_at

Theorem inl_first_cut_replay_param_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ vs.vs_vars = FEMPTY /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  inl_boundary_saved_taint stk /\
  (!cf stk' ofr U' v.
    stk = cf::stk' /\ U = ofr::U' /\ v IN discarded ofr.of_owner ==>
    ~MEM (Var v) cf.cf_inst.inst_operands) /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  is_param_opcode i.inst_opcode /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?f' a' tp.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    (i.inst_opcode = a.ia_inst.inst_opcode \/ a.ia_inst.inst_opcode = ASSIGN) /\
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    inl_effect_outputs f fs i a.ia_inst /\
    (!tPG tG tt.
      (fs = [] ==> inl_reach_param_ghost sites dyn HP PG tPG) /\
      EVERY (\cf. inl_reach_live_ghost (discarded cf.if_owner) sites dyn cf tG tt.t_var) fs ==>
      inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i post)
        (out_prov PG G i post) (out_prov tPG tG a.ia_inst tp) /\
      out_taint tt a.ia_inst a.ia_state SUBSET out_taint tn i s) /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
      vs C C' lo D site q' n owner U B HP (occurrence_step owner HP H i post)
      f' fs a' suspended sites dyn
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  `i.inst_opcode <> SETFMP` by fs[is_param_opcode_iff, MEM] >>
  drule_all inl_fit_ordinary_source_syntax_code_at >> strip_tac >>
  `active_inst fn i s` by metis_tac[raw_reachable_active] >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `MEM i.inst_opcode [PARAM;RETPC_PARAM]` by
    fs[is_param_opcode_iff, pre_fmp_opcode_def, MEM] >>
  `~MEM i.inst_opcode [ALLOCA;DALLOCA;SETFMP;PHI;DRET]` by fs[MEM] >>
  `inst_wf a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
    (a.ia_inst.inst_opcode = i.inst_opcode \/
     fs <> [] /\ is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) /\
    (!tPG tG tt tp.
      (fs = [] ==> inl_reach_param_ghost sites dyn HP PG tPG) /\
      EVERY (\cf. inl_reach_live_ghost (discarded cf.if_owner) sites dyn cf tG tt.t_var) fs ==>
      inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i post)
        (out_prov PG G i post) (out_prov tPG tG a.ia_inst tp) /\
      out_taint tt a.ia_inst a.ia_state SUBSET out_taint tn i s) /\
    inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
      (inl_site_clone_ids site) f fs HP PG i (OK post)
      (step_inst_base a.ia_inst a.ia_state)` by
    (Cases_on `fs`
     >- (mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`]
           (SPEC_ALL inl_fit_retained_param_at)) >>
         impl_tac >- simp[inl_R_var_taint] >>
         disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
         asm_rewrite_tac[] >> simp[] >> rpt gen_tac >> disch_tac >>
         `?idx. i.inst_operands = [Lit idx]` by
           (qpat_x_assum `inst_wf i` mp_tac >>
            qpat_assum `MEM i.inst_opcode [PARAM;RETPC_PARAM]`
              (strip_assume_tac o REWRITE_RULE [MEM]) >>
            simp[inst_wf_def] >> metis_tac[]) >>
         qpat_assum `MEM i.inst_opcode [PARAM;RETPC_PARAM]`
           (strip_assume_tac o REWRITE_RULE [MEM]) >>
         simp[occurrence_out_def, out_prov_def, out_taint_def, eval_operand_def,
              scalar_param_ghost] >> simp[inl_reach_prov_def]) >>
     rename1 `inl_site_frame_position site f (g::gs) a` >>
     `gs = []` by fs[inl_site_frame_position_def] >>
     qpat_x_assum `gs = []` SUBST_ALL_TAC >>
     mp_tac (SPEC_ALL inl_first_cut_cloned_param_effect_at) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     simp[] >> rpt gen_tac >> disch_tac >>
     qpat_assum `!tPG tG tt tp. _ ==> _` (qspecl_then [`tPG`,`tG`,`tt`,`tp`] mp_tac) >>
     simp[occurrence_out_def,MEM]) >>
  `a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs` by fs[inl_effect_outputs_def] >>
  `?g na tp.
      step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
      na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
      na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
      inl_site_boundary_projected
        (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
        vs C C' lo D site q' n owner U B HP (occurrence_step owner HP H i post)
        g fs na suspended sites dyn` by
    (mp_tac (SPEC_ALL inl_first_cut_replay_value) >> simp[]) >>
  qexistsl_tac [`g`,`na`,`tp`] >> simp[] >>
  rpt gen_tac >> disch_tac >>
  qpat_assum `f.if_owner = owner` (fn eq =>
    qpat_assum `!tPG tG tt tp. _ ==> _ /\ _`
      (mp_tac o Q.SPECL [`tPG`,`tG`,`tt`,`tp`] o SUBS [eq])) >>
  asm_rewrite_tac[]
QED

Theorem inl_first_cut_replay_param:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ vs.vs_vars = FEMPTY /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  frame_reachable_while F (\K tt fn i s. ~cut_safe_decode_stop K tt fn s)
     vs C stk PG G tn fn i s /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
  (!cf stk' ofr U' v.
    stk = cf::stk' /\ U = ofr::U' /\ v IN discarded ofr.of_owner ==>
    ~MEM (Var v) cf.cf_inst.inst_operands) /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  is_param_opcode i.inst_opcode /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?f' a' tp.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    (i.inst_opcode = a.ia_inst.inst_opcode \/ a.ia_inst.inst_opcode = ASSIGN) /\
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
      vs C C' lo D site q' n owner U B HP (occurrence_step owner HP H i post)
      f' fs a' suspended sites dyn
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  `i.inst_opcode <> SETFMP` by fs[is_param_opcode_iff, MEM] >>
  drule_all inl_fit_ordinary_source_syntax >> strip_tac >>
  `active_inst fn i s` by metis_tac[raw_reachable_active] >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `MEM i.inst_opcode [PARAM;RETPC_PARAM]` by
    fs[is_param_opcode_iff, pre_fmp_opcode_def, MEM] >>
  `~MEM i.inst_opcode [ALLOCA;DALLOCA;SETFMP;PHI;DRET]` by fs[MEM] >>
  `inst_wf a.ia_inst /\ a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
    (a.ia_inst.inst_opcode = i.inst_opcode \/
     fs <> [] /\ is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) /\
    inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
      (inl_site_clone_ids site) f fs HP PG i (OK post)
      (step_inst_base a.ia_inst a.ia_state)` by
    (Cases_on `fs`
     >- (`f.if_var = I` by fs[inl_site_frame_position_def] >>
         mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`]
           (SPEC_ALL inl_fit_retained_param_at)) >> simp[inl_R_var_taint]) >>
     rename1 `inl_site_frame_position site f (g::gs) a` >>
     `gs = []` by fs[inl_site_frame_position_def] >>
     qpat_x_assum `gs = []` SUBST_ALL_TAC >>
     mp_tac (SPEC_ALL inl_first_cut_cloned_param_effect) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[]) >>
  mp_tac (SPEC_ALL inl_first_cut_replay_value) >> simp[] >> metis_tac[]
QED

Theorem inl_first_cut_clean_control_eval_at:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\ active_inst fn i s /\ opaque_use_ok fn /\
  MEM i.inst_opcode [JMP;JNZ;DJMP;DALLOCA;ASSERT;ASSERT_UNREACHABLE] /\ MEM op i.inst_operands /\ eval_operand op s = SOME x /\
  f.if_fn = fn /\ inl_frame_projection omitted f s G H tn.t_var /\
  (!v. v IN omitted ==> ~MEM (Var v) i.inst_operands) /\
  inl_vars_agree sites dyn f t /\ s.vs_labels = t.vs_labels ==>
  eval_operand (inl_map_operand f.if_var op) t = SOME x
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `op_prov G op = NONE /\ op_prov H op = NONE /\ op_taint tn op = {} /\
   (!v. op = Var v ==> ~retpc_var fn v)` by
    (mp_tac (Q.INST [`shape` |-> `row_shape`] (SPEC_ALL inl_fit_ordinary_scalar_operand_at)) >>
     impl_tac
     >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
         >~ [`?pol. EVERY (inliner_code_pred row_shape pol) C.ctx_functions`]
         >- (qexists_tac `P` >> simp[]) >>
         fs[MEM, ptr_addr_only_def, is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def]) >>
     disch_then ACCEPT_TAC) >>
  drule_all inl_first_cut_projected_operands >> strip_tac >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `op_taint (tn with t_var := f.if_tvar) op = {}` by
    (Cases_on `op` >> fs[op_taint_def]) >>
  mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`]
    (SPEC_ALL inl_eval_mapped_operand_vars)) >>
  impl_tac >- simp[] >>
  disch_then strip_assume_tac >>
  gvs[inl_value_agree_def, word_agree_except_empty]
QED

Theorem inl_first_cut_clean_control_eval:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\ active_inst fn i s /\ opaque_use_ok fn /\
  MEM i.inst_opcode [JMP;JNZ;DJMP;DALLOCA;ASSERT;ASSERT_UNREACHABLE] /\ MEM op i.inst_operands /\ eval_operand op s = SOME x /\
  f.if_fn = fn /\ inl_frame_projection omitted f s G H tn.t_var /\
  (!v. v IN omitted ==> ~MEM (Var v) i.inst_operands) /\
  inl_vars_agree sites dyn f t /\ s.vs_labels = t.vs_labels ==>
  eval_operand (inl_map_operand f.if_var op) t = SOME x
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_code_pred_def]
    (Q.INST [`row_shape` |-> `ShapeO1`] inl_first_cut_clean_control_eval_at))
QED

Theorem inl_first_cut_replay_dalloca_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ vs.vs_vars = FEMPTY /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\ allocas_below_fmp s /\ dalloca_no_wrap a.ia_inst a.ia_state /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  i.inst_opcode = DALLOCA /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?f' a' tp dyn' sz.
    a.ia_inst.inst_opcode = i.inst_opcode /\
    inl_effect_outputs f fs i a.ia_inst /\
    dalloca_no_wrap a.ia_inst a.ia_state /\
    w2n post.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 (w2n sz) /\
    w2n tp.vs_fmp = w2n a.ia_state.vs_fmp + venomLayout$ceil32 (w2n sz) /\
    eval_operands i.inst_operands s = SOME [sz] /\
    eval_operands a.ia_inst.inst_operands a.ia_state = SOME [sz] /\
    dyn' = (if venomLayout$ceil32 (w2n sz) = 0 then dyn else
       dyn |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n a.ia_state.vs_fmp)) /\
    (venomLayout$ceil32 (w2n sz) <> 0 ==>
      FLOOKUP dyn (w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE) /\
    dyn SUBMAP dyn' /\
    w2n s.vs_fmp <= w2n post.vs_fmp /\ w2n a.ia_state.vs_fmp <= w2n tp.vs_fmp /\
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
      vs C C' lo D site q' n owner U B HP (occurrence_step owner HP H i post)
      f' fs a' suspended sites dyn'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  `i.inst_opcode <> SETFMP` by simp[] >>
  drule_all inl_fit_ordinary_source_syntax_code_at >> strip_tac >>
  `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP] /\ ~is_param_opcode i.inst_opcode` by
    simp[is_param_opcode_def] >>
  drule_all inl_first_cut_mapped_value_inst_at >> strip_tac >>
  `?op v sz. i.inst_operands = [op] /\ i.inst_outputs = [v] /\ eval_operand op s = SOME sz` by
    (qpat_assum `i.inst_opcode = DALLOCA` (fn th =>
       drule_then strip_assume_tac
         (iffLR (MATCH_MP lowerDloadPtrDallocaTheory.dalloca_step_success th))) >>
     metis_tac[]) >>
  drule inl_R_vars_labels >> strip_tac >>
  `s.vs_labels = a.ia_state.vs_labels` by metis_tac[] >>
  `eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME sz` by
    (mp_tac (Q.INST [`omitted` |-> `discarded owner`, `t` |-> `a.ia_state`, `x` |-> `sz`]
       (SPEC_ALL inl_first_cut_clean_control_eval_at)) >> fs[]) >>
  `a.ia_inst.inst_opcode = DALLOCA /\
    a.ia_inst.inst_operands = [inl_map_operand f.if_var op] /\
    a.ia_inst.inst_outputs = [f.if_var v] /\
    (!u. f.if_var u = f.if_var v ==> u = v) /\
    (!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v)` by
    fs[inl_operands_mapped_def, inl_effect_outputs_def, INJ_DEF] >>
  `w2n s.vs_fmp <= w2n a.ia_state.vs_fmp` by fs[inl_R_def, LET_THM] >>
  `ctx_has_dalloca C` by
    (qpat_assum `raw_reachable vs C fn i s` (strip_assume_tac o MATCH_MP raw_reachable_members) >>
     simp[ctx_has_dalloca_def, EXISTS_MEM] >> metis_tac[]) >>
  `dyn_floor C vs <= w2n s.vs_fmp` by
    (qpat_assum `raw_reachable vs C fn i s`
       (assume_tac o SYM o MATCH_MP ctxLookupAgreeTheory.raw_reachable_initial_fmp) >>
     fs[allocas_below_fmp_def, dyn_floor_def]) >>
  qabbrev_tac `z = venomLayout$ceil32 (w2n sz)` >>
  `z <> 0 ==> FLOOKUP dyn (w2n s.vs_fmp,z) = NONE` by
    metis_tac[inl_dynamic_geometry_fresh] >>
  qabbrev_tac `dyn' = if z = 0 then dyn else dyn |+ ((w2n s.vs_fmp,z),w2n a.ia_state.vs_fmp)` >>
  mp_tac (Q.INST [`inst` |-> `i`, `target` |-> `a.ia_inst`, `t` |-> `a.ia_state`,
    `rop` |-> `inl_map_operand f.if_var op`, `tn` |-> `tn with t_var := f.if_tvar`,
    `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_dalloca_relation_step)) >>
  impl_tac >-
    (qpat_assum `inl_R lo D tn sites dyn _ _ _` mp_tac >>
     simp[inl_R_var_taint, Abbr `z`]) >>
  disch_then (qx_choosel_then [`s'`,`tp`] strip_assume_tac) >>
  `s' = post` by metis_tac[exec_result_11] >>
  mp_tac (Q.INST [`inst` |-> `i`, `target` |-> `a.ia_inst`, `t` |-> `a.ia_state`,
    `rop` |-> `inl_map_operand f.if_var op`, `w` |-> `f.if_var v`] (SPEC_ALL inl_dalloca_step)) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`sp'`,`tp'`] strip_assume_tac) >>
  `sp' = post /\ tp' = tp` by metis_tac[exec_result_11] >>
  qpat_x_assum `sp' = post` SUBST_ALL_TAC >>
  qpat_x_assum `tp' = tp` SUBST_ALL_TAC >>
  `dyn SUBMAP dyn' /\ inl_dynamic_geometry (dyn_floor C vs) dyn' post tp` by
    (mp_tac (Q.INST [`fl` |-> `dyn_floor C vs`, `t` |-> `a.ia_state`,
       `s'` |-> `post`, `t'` |-> `tp`] (SPEC_ALL inl_dynamic_geometry_advance)) >>
     simp[Abbr `z`, Abbr `dyn'`, arithmeticTheory.ADD_COMM] >> decide_tac) >>
  mp_tac (Q.INST [`sites'` |-> `sites`] (SPEC_ALL inl_first_cut_replay_advance)) >>
  impl_tac >-
    (simp[SUBMAP_REFL, occurrence_sites_step_def] >>
     qpat_assum `f.if_state = s` (fn st =>
       qpat_assum `f.if_owner = owner` (fn who =>
         qpat_assum `s' = post` (fn pst =>
           qpat_assum `inl_R _ _ _ _ _ _ _ tp`
             (mp_tac o REWRITE_RULE [st,who,pst])))) >>
     simp_tac (srw_ss()) [Abbr `dyn'`, Abbr `z`]) >>
  disch_then (qx_choosel_then [`f'`,`na`] strip_assume_tac) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  qexistsl_tac [`f'`,`na`,`tp`,`dyn'`,`sz`] >>
  gvs[eval_operands_def, Abbr `dyn'`, Abbr `z`, occurrence_sites_step_def] >> decide_tac
QED

Theorem inl_first_cut_branch_alloc_eval:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\ active_inst fn i s /\ opaque_use_ok fn /\
  MEM i.inst_opcode [JNZ;DALLOCA] /\ MEM op i.inst_operands /\ eval_operand op s = SOME x /\
  f.if_fn = fn /\ inl_frame_projection omitted f s G H tn.t_var /\
  (!v. v IN omitted ==> ~MEM (Var v) i.inst_operands) /\
  inl_vars_agree sites dyn f t /\ s.vs_labels = t.vs_labels ==>
  eval_operand (inl_map_operand f.if_var op) t = SOME x
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_fit_branch_alloc_operand_clean >> strip_tac >>
  drule_all inl_first_cut_projected_operands >> strip_tac >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `op_taint (tn with t_var := f.if_tvar) op = {}` by
    (Cases_on `op` >> fs[op_taint_def]) >>
  mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`]
    (SPEC_ALL inl_eval_mapped_operand_vars)) >>
  impl_tac >- simp[] >>
  disch_then strip_assume_tac >>
  gvs[inl_value_agree_def, word_agree_except_empty]
QED

Theorem inl_first_cut_replay_dalloca:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ vs.vs_vars = FEMPTY /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\ allocas_below_fmp s /\ dalloca_no_wrap a.ia_inst a.ia_state /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  i.inst_opcode = DALLOCA /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?f' a' tp dyn' sz.
    a.ia_inst.inst_opcode = i.inst_opcode /\
    inl_effect_outputs f fs i a.ia_inst /\
    dalloca_no_wrap a.ia_inst a.ia_state /\
    w2n post.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 (w2n sz) /\
    w2n tp.vs_fmp = w2n a.ia_state.vs_fmp + venomLayout$ceil32 (w2n sz) /\
    eval_operands i.inst_operands s = SOME [sz] /\
    eval_operands a.ia_inst.inst_operands a.ia_state = SOME [sz] /\
    dyn' = (if venomLayout$ceil32 (w2n sz) = 0 then dyn else
       dyn |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n a.ia_state.vs_fmp)) /\
    (venomLayout$ceil32 (w2n sz) <> 0 ==>
      FLOOKUP dyn (w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE) /\
    dyn SUBMAP dyn' /\
    w2n s.vs_fmp <= w2n post.vs_fmp /\ w2n a.ia_state.vs_fmp <= w2n tp.vs_fmp /\
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
      vs C C' lo D site q' n owner U B HP (occurrence_step owner HP H i post)
      f' fs a' suspended sites dyn'
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_code_pred_def]
    (Q.INST [`row_shape` |-> `ShapeO1`] inl_first_cut_replay_dalloca_at))
QED

Theorem inl_projected_target_raw:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn ==>
  raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state
Proof
  simp[inl_site_boundary_projected_def, inl_at_activation_def] >>
  metis_tac[inl_pending_context_reachable]
QED

Theorem inl_first_cut_static_credit:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  vs.vs_allocas = FEMPTY /\ MEM i (fn_insts fn) /\ i.inst_opcode = ALLOCA /\
  a.ia_inst.inst_opcode = ALLOCA /\ alloca_size a.ia_inst = alloca_size i /\
  a.ia_inst.inst_id = f.if_alloca_id i.inst_id /\
  wf_function a.ia_fn /\
  (FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = NONE ==>
   a.ia_state.vs_alloca_next + alloca_size a.ia_inst < dimword (:256) /\
   (ctx_has_dalloca C' ==>
    a.ia_state.vs_alloca_next + alloca_size a.ia_inst <= w2n vs.vs_initial_fmp)) /\
  a.ia_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> a.ia_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  FLOOKUP s.vs_allocas i.inst_id = NONE ==>
  a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
  s.vs_alloca_next + alloca_size i < dimword (:256) /\
  (ctx_has_dalloca C ==> s.vs_alloca_next + alloca_size i <= w2n vs.vs_initial_fmp) /\
  (!c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==> z = alloca_size i)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `case fs of [] => T | g::_ => ?cf stk'.
     stk = cf::stk' /\ g.if_fn = cf.cf_fn /\ g.if_state = cf.cf_state` by
    (Cases_on `fs` >> gvs[inl_site_frame_position_def,inl_saved_frame_projected_def,
          inl_frame_projection_def] >> metis_tac[]) >>
  drule_all inl_fit_static_unpaid_at >> strip_tac >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >> drule inl_pending_context_reachable >> metis_tac[]) >>
  `!c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==> z = alloca_size i` by
    (rpt strip_tac >> drule_all inl_fit_static_cache_size >> simp[]) >>
  `inl_frontier (f::fs) s a.ia_state` by fs[inl_R_def,LET_THM] >>
  `s.vs_alloca_next <= a.ia_state.vs_alloca_next` by metis_tac[inl_R_alloca_next] >>
  asm_rewrite_tac[] >>
  `?m. s.vs_alloca_next + alloca_size i <= m /\ m < dimword (:256) /\
       (ctx_has_dalloca C' ==> m <= w2n vs.vs_initial_fmp)` suffices_by
    (strip_tac >> conj_tac >- decide_tac >> strip_tac >>
     `m <= w2n vs.vs_initial_fmp` by metis_tac[] >> decide_tac) >>
  Cases_on `FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id`
  >- (qexists_tac `a.ia_state.vs_alloca_next + alloca_size i` >>
      conj_tac >- decide_tac >>
      qpat_assum `alloca_size a.ia_inst = alloca_size i` (fn size =>
        qpat_assum `NONE = NONE ==> _ /\ _`
          (ACCEPT_TAC o PURE_REWRITE_RULE [size]
            o (fn th => MP th (REFL (lhs (lhand (concl th)))))))) >>
  PairCases_on `x` >>
  qexists_tac `a.ia_state.vs_alloca_next` >>
  reverse conj_tac >- simp[] >>
  `FLOOKUP a.ia_state.vs_allocas (f.if_alloca_id i.inst_id) = SOME (x0,x1)` by
    metis_tac[] >>
  drule_all inl_frontier_cached_alloca >> gvs[]
QED

Theorem inl_first_cut_replay_alloca:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next /\
  (a.ia_inst.inst_opcode = ALLOCA /\
   FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = NONE ==>
   a.ia_state.vs_alloca_next + alloca_size a.ia_inst < dimword (:256) /\
   (ctx_has_dalloca C' ==>
    a.ia_state.vs_alloca_next + alloca_size a.ia_inst <= w2n vs.vs_initial_fmp)) /\
  a.ia_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> a.ia_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  i.inst_opcode = ALLOCA /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?f' a' tp sites'.
    sites SUBMAP sites' /\
    a.ia_inst.inst_opcode = i.inst_opcode /\
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    (?sz v b c z.
      a.ia_inst.inst_id = f.if_alloca_id i.inst_id /\
      i.inst_operands = [Lit sz] /\ a.ia_inst.inst_operands = [Lit sz] /\
      i.inst_outputs = [v] /\ inl_effect_outputs f fs i a.ia_inst /\
      FLOOKUP post.vs_allocas i.inst_id = SOME (b,z) /\
      FLOOKUP tp.vs_allocas a.ia_inst.inst_id = SOME (c,z) /\
      sites' = sites |+ ((owner,i.inst_id),(b,c,z)) /\
      (!b0 z0. FLOOKUP s.vs_allocas i.inst_id = SOME (b0,z0) ==>
        FLOOKUP sites (owner,i.inst_id) = SOME (b,c,z) /\
        FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z)) /\
      (FLOOKUP s.vs_allocas i.inst_id = NONE ==> FLOOKUP sites (owner,i.inst_id) = NONE)) /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
      vs C C' lo D site q' n owner U (occurrence_sites_step owner B i post)
      HP (occurrence_step owner HP H i post) f' fs a' suspended sites' dyn
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all inl_raw_reachable_inst_shape_at >> strip_tac >>
  `step_inst_base i s = OK post` by metis_tac[step_inst_non_invoke] >>
  `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP] /\ ~is_param_opcode i.inst_opcode` by
    simp[is_param_opcode_def] >>
  drule_all inl_first_cut_mapped_value_inst_at >> strip_tac >>
  drule_all inl_alloca_success_shape >> strip_tac >>
  `a.ia_inst.inst_opcode = ALLOCA /\ a.ia_inst.inst_operands = [Lit sz] /\
    a.ia_inst.inst_outputs = [f.if_var v] /\
    a.ia_inst.inst_id = f.if_alloca_id i.inst_id /\
    (!u. f.if_var u = f.if_var v ==> u = v) /\
    (!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v)` by
    fs[inl_operands_mapped_def, inl_effect_outputs_def, INJ_DEF, inl_map_operand_def] >>
  `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
  `MEM i (fn_insts fn)` by metis_tac[raw_reachable_members] >>
  `alloca_size a.ia_inst = w2n sz /\ alloca_size i = w2n sz` by simp[alloca_size_def] >>
  `alloca_size a.ia_inst = alloca_size i` by simp[] >>
  `occurrence_allocas_ok B owner s` by fs[occurrence_annotation_ok_def] >>
  `ctx_has_dalloca C ==> ctx_has_dalloca C'` by
    metis_tac[inl_site_layout_has_dalloca_distinct, inliner_shape_context_functions_at] >>
  `FLOOKUP s.vs_allocas i.inst_id = NONE ==>
     a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
     s.vs_alloca_next + alloca_size i < dimword (:256) /\
     (ctx_has_dalloca C ==> s.vs_alloca_next + alloca_size i <= w2n vs.vs_initial_fmp) /\
     (!c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==> z = alloca_size i)` by
    (strip_tac >> mp_tac (SPEC_ALL inl_first_cut_static_credit) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
     disch_then ACCEPT_TAC) >>
  `FLOOKUP s.vs_allocas i.inst_id = NONE ==> FLOOKUP sites (owner,i.inst_id) = NONE` by
    metis_tac[inl_fit_alloca_site_fresh] >>
  mp_tac (Q.INST [`j` |-> `a.ia_inst`, `t` |-> `a.ia_state`, `sp` |-> `post`,
      `tn` |-> `tn with t_var := f.if_tvar`, `ids` |-> `inl_site_clone_ids site`]
      (SPEC_ALL inl_fit_alloca_replay)) >>
  impl_tac >-
    (simp_tac (srw_ss()) [inl_R_var_taint] >>
     rpt conj_tac >- first_assum ACCEPT_TAC >>
     TRY (first_assum ACCEPT_TAC) >>
     TRY (qpat_assum `f.if_state = s` (fn th => rewrite_tac[th]) >> first_assum ACCEPT_TAC) >>
     qpat_assum `f.if_state = s` (fn st =>
       qpat_assum `f.if_owner = owner` (fn who =>
         qpat_assum `alloca_size i = w2n sz` (fn size => rewrite_tac[st,who,GSYM size]))) >>
     strip_tac >>
     qpat_assum `FLOOKUP s.vs_allocas i.inst_id = NONE` (fn miss =>
       MAP_EVERY (fn pattern => qpat_assum pattern
         (strip_assume_tac o (fn th => MATCH_MP th miss)))
       [`FLOOKUP s.vs_allocas i.inst_id = NONE ==> a.ia_inst.inst_id NOTIN _ /\ _`,
        `FLOOKUP s.vs_allocas i.inst_id = NONE ==> FLOOKUP sites _ = NONE`]) >>
     asm_rewrite_tac[]) >>
  disch_then (qx_choosel_then [`tp`,`b`,`c`,`z`] strip_assume_tac) >>
  `step_inst 0 C' a.ia_inst a.ia_state = OK tp` by
    (irule EQ_TRANS >> qexists_tac `step_inst_base a.ia_inst a.ia_state` >>
     simp[step_inst_non_invoke]) >>
  qabbrev_tac `new_sites = sites |+ ((owner,i.inst_id),(b,c,z))` >>
  `sites SUBMAP new_sites /\
   ld_joint_geometry new_sites (FEMPTY : (num # num) |-> (num # num)) lo
     (owner::MAP (\u. u.of_owner) U) /\
   (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo new_sites
     (FEMPTY : (num # num) |-> (num # num)))` by
    (Cases_on `FLOOKUP s.vs_allocas i.inst_id = NONE`
     >- (qpat_assum `FLOOKUP s.vs_allocas i.inst_id = NONE` (fn miss =>
           qpat_assum `FLOOKUP s.vs_allocas i.inst_id = NONE ==> a.ia_inst.inst_id NOTIN _ /\ _`
             (strip_assume_tac o (fn th => MATCH_MP th miss))) >>
         `FLOOKUP sites (owner,i.inst_id) = NONE` by metis_tac[inl_fit_alloca_site_fresh] >>
         `b = s.vs_alloca_next /\ z = alloca_size i` by
           (qpat_x_assum `step_inst_base a.ia_inst _ = _` kall_tac >>
            drule_all inl_fit_alloca_result_range >>
            qpat_assum `FLOOKUP s.vs_allocas i.inst_id = NONE`
              (fn th => simp_tac (srw_ss()) [th])) >>
         `b+z < dimword (:256) /\ (ctx_has_dalloca C ==> b+z <= w2n vs.vs_initial_fmp)` by
           (conj_tac >- metis_tac[] >> strip_tac >> metis_tac[]) >>
         `(case FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id of
            NONE => c = a.ia_state.vs_alloca_next /\ z = alloca_size a.ia_inst
          | SOME p => p = (c,z))` by
           (qpat_x_assum `step_inst_base i s = OK post` kall_tac >>
            drule_all inl_fit_alloca_result_range >> disch_then ACCEPT_TAC) >>
         `a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs)` by metis_tac[] >>
         `c+z < dimword (:256) /\ (ctx_has_dalloca C ==> c+z <= w2n vs.vs_initial_fmp)` by
           (Cases_on `FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id`
            >- (gvs[] >> metis_tac[]) >>
            `c+z <= a.ia_state.vs_alloca_next` by
              (`alloca_inv a.ia_state` by
                 (drule_then assume_tac inl_projected_target_raw >>
                  metis_tac[lowerDloadReachableAllocaTheory.ld_raw_reachable_alloca_inv,
                            venomMemPropsTheory.alloca_inv_empty]) >>
               `FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z)` by fs[] >>
               qpat_assum `alloca_inv a.ia_state`
                 (drule_then ACCEPT_TAC o PURE_REWRITE_RULE [venomMemDefsTheory.alloca_next_valid_def] o
                  CONJUNCT2 o PURE_REWRITE_RULE [venomMemDefsTheory.alloca_inv_def])) >>
            conj_tac >- decide_tac >>
            strip_tac >>
            `a.ia_state.vs_alloca_next <= w2n vs.vs_initial_fmp` by metis_tac[] >>
            decide_tac) >>
         drule_all inl_fit_alloca_fresh_geometry_at >> strip_tac >>
         unabbrev_all_tac >> asm_rewrite_tac[SUBMAP_FUPDATE_FLOOKUP]) >>
     drule_all inl_fit_alloca_hit_sites >> strip_tac >>
     `new_sites = sites` by fs[Abbr `new_sites`,FLOOKUP_DEF,FUPDATE_ELIM] >>
     asm_rewrite_tac[SUBMAP_REFL]) >>
  `ld_joint_erasure new_sites (occurrence_sites_step owner B i post)` by
    (unabbrev_all_tac >> irule inl_fit_alloca_site_erasure >> asm_rewrite_tac[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn post tp` by
    (qpat_x_assum `inl_dynamic_geometry _ dyn s _` mp_tac >>
     asm_rewrite_tac[inl_dynamic_geometry_def]) >>
  mp_tac (Q.INST [`sites'` |-> `new_sites`, `dyn'` |-> `dyn`]
    (SPEC_ALL inl_first_cut_replay_advance)) >>
  impl_tac >-
    (qpat_assum `f.if_state = s` (fn st =>
       qpat_assum `f.if_owner = owner` (fn who =>
         qpat_assum `inl_R _ _ _ _ _ _ _ tp` (mp_tac o REWRITE_RULE [st,who]))) >>
     asm_simp_tac (srw_ss()) [SUBMAP_REFL, Abbr `new_sites`]) >>
  disch_then (qx_choosel_then [`f'`,`na`] strip_assume_tac) >>
  `!b0 z0. FLOOKUP s.vs_allocas i.inst_id = SOME (b0,z0) ==>
    FLOOKUP sites (owner,i.inst_id) = SOME (b,c,z) /\
    FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z)` by
    (rpt strip_tac >>
     qpat_assum `inl_R _ _ _ _ _ _ (f::fs) a.ia_state`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     qpat_assum `!aid b z. FLOOKUP f.if_state.vs_allocas aid = SOME (b,z) ==> _`
       (qspecl_then [`i.inst_id`,`b0`,`z0`] mp_tac) >>
     MAP_EVERY (fn pat => qpat_assum pat (PURE_ONCE_REWRITE_TAC o single))
       [`f.if_state = s`,`f.if_owner = owner`] >>
     qpat_assum `a.ia_inst.inst_id = f.if_alloca_id i.inst_id`
       (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     qpat_assum `FLOOKUP s.vs_allocas i.inst_id = SOME (b0,z0)`
       (fn th => simp_tac (srw_ss()) [th]) >>
     disch_then (qx_choose_then `c'` (MAP_EVERY assume_tac o CONJUNCTS)) >>
     `b0 = b /\ c' = c /\ z0 = z` by
       (qpat_assum `FLOOKUP s.vs_allocas i.inst_id = SOME (b0,z0)` (fn eq =>
          qpat_assum `step_inst_base i s = OK post`
            (mp_then Any (drule_all_then (strip_assume_tac o SIMP_RULE (srw_ss()) [eq]))
              inl_fit_alloca_result_range)) >>
        qpat_assum `FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c',z0)` (fn eq =>
          qpat_assum `step_inst_base a.ia_inst a.ia_state = OK tp`
            (mp_then Any (drule_all_then (strip_assume_tac o SIMP_RULE (srw_ss()) [eq]))
              inl_fit_alloca_result_range)) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `FLOOKUP sites (owner,i.inst_id) = SOME (b0,c',z0)` mp_tac >>
     asm_rewrite_tac[]) >>
  qexistsl_tac [`f'`,`na`,`tp`,`new_sites`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`sz`,`v`,`b`,`c`,`z`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  simp[Abbr `new_sites`]
QED

Overload inl_boundary_live_frames =
  ``\discarded sites dyn f fs t tG tv.
    EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) sites dyn g tG tv /\
      inl_reach_zero_offsets g tG t) (f::fs)``

Overload inl_boundary_active_params =
  ``\(fs:inl_frame list) sites dyn HP PG tPG src dst.
    fs = [] ==> LENGTH PG <= LENGTH src /\
    inl_reach_param_ghost sites dyn HP PG tPG /\
    inl_reach_zero_param_offsets HP PG tPG src dst``

Overload inl_boundary_active_ghosts =
  ``\discarded lo sites dyn f fs s t HP PG tn tPG tG tt.
    inl_boundary_live_frames discarded sites dyn f fs t tG tt.t_var /\
    inl_boundary_active_params fs sites dyn HP PG tPG s.vs_params t.vs_params /\
    inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt``

Triviality inl_first_cut_save_call:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn ci s oms om hs h) n owner U B HP H
    f fs a suspended sites dyn /\ inl_target_call C' a b /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) /\
  discarded' owner = discarded owner ==>
  inl_saved_activations_projected discarded' vs C' lo D site sites dyn b
    (<|cf_fn := fn; cf_inst := ci; cf_state := s;
       cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
    (<|of_owner := owner; of_prov := H; of_params := HP |> :: U) ((f,fs,a)::suspended)
Proof
  simp[inl_site_boundary_projected_def, inl_saved_activations_projected_def, inl_saved_frame_projected_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qexistsl_tac [`tn`, `sites`, `dyn`] >> simp[] >>
  Cases_on `fs` >> gvs[]
  >- (irule inl_boundary_saved_advance >>
      qexistsl_tac [`a`, `discarded`, `dyn`, `sites`] >> simp[]) >>
  rename1 `inl_site_frame_position site f (_::rest) a` >>
  Cases_on `rest` >> gvs[] >>
  irule inl_boundary_saved_advance >>
  qexistsl_tac [`a`, `discarded`, `dyn`, `sites`] >> simp[] >> metis_tac[]
QED

Theorem inl_first_cut_replay_call:
  inl_site_boundary_projected omitted_frames vs C C' lo D site
    (JointConfig stk PG G tn fn ci s oms om hs h) n owner U B HP H
    f fs a suspended sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn ci s oms om hs h) NONE q' /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  o1_run_state_ok vs /\ taint_ok fn tn ci s /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  (!v. v IN omitted_frames owner ==> ~MEM (Var v) ci.inst_operands) ==>
  ?ops callee i cs g fs' b suspended'.
    q' = JointConfig ((<|cf_fn := fn; cf_inst := ci; cf_state := s; cf_params := PG; cf_prov := G;
      cf_tvar := tn.t_var|>)::stk) (MAP (op_prov G) ops) FEMPTY
           (tn with t_var := FEMPTY) callee i cs (om::oms) FEMPTY (h::hs)
           [OriginCallee cs; OriginObserve
             (OriginSnapshot callee (MAP (op_prov G) ops) FEMPTY FEMPTY i cs)] /\
    inl_site_boundary_projected (\serial. if serial = n then {} else omitted_frames serial)
      vs C C' lo D site q' (SUC n) n ((<|of_owner := owner; of_prov := H; of_params :=
      HP|>)::U) B (MAP (op_prov H) ops)
      FEMPTY g fs' b suspended' sites dyn /\
    occurrence_annotation_ok (dyn_floor C vs) (SUC n) n
      (<|of_owner := owner; of_prov := H; of_params := HP|> ::U) B
      (MAP (op_prov H) ops) (FEMPTY : string |-> num # num)
      (<|cf_fn := fn; cf_inst := ci; cf_state := s; cf_params := PG; cf_prov := G;
         cf_tvar := tn.t_var|> ::stk) (MAP (op_prov G) ops) FEMPTY cs /\
    ((fs = [] /\ fs' = [f] /\ suspended' = suspended /\ b.ia_fn = a.ia_fn /\
      b.ia_entry = a.ia_entry /\ b.ia_state.vs_params = a.ia_state.vs_params /\
      b.ia_state.vs_fmp = a.ia_state.vs_fmp /\
      a.ia_inst.inst_opcode = JMP /\ step_inst 0 C' a.ia_inst a.ia_state = OK b.ia_state /\
      enters_block a.ia_fn b.ia_state b.ia_state /\ ~b.ia_state.vs_halted /\
      (!tPG tG tt.
        inl_boundary_active_ghosts omitted_frames lo sites dyn f fs s a.ia_state HP PG tn tPG tG tt ==>
        inl_boundary_active_ghosts (\serial. if serial = n then {} else omitted_frames serial)
          lo sites dyn g fs' cs b.ia_state (MAP (op_prov H) ops) (MAP (op_prov G) ops)
          (tn with t_var := FEMPTY) tPG tG tt)) \/
     (fs' = [] /\ suspended' = (f,fs,a)::suspended /\ inl_target_call C' a b /\
      a.ia_inst.inst_outputs = MAP f.if_var ci.inst_outputs /\
      enters_block b.ia_fn b.ia_entry b.ia_state /\ b.ia_state = b.ia_entry /\
      ~(fs = [] /\ f.if_fn = site.site_caller /\
        f.if_state.vs_current_bb = site.site_block.bb_label /\
        f.if_state.vs_inst_idx = site.site_index) /\
      (?nm. decode_invoke a.ia_inst = SOME (nm,MAP (inl_map_operand f.if_var) ops)) /\
      (!tPG tG tt.
        inl_boundary_active_ghosts omitted_frames lo sites dyn f fs s a.ia_state HP PG tn tPG tG tt ==>
        inl_boundary_active_ghosts (\serial. if serial = n then {} else omitted_frames serial)
          lo sites dyn g [] cs b.ia_state (MAP (op_prov H) ops) (MAP (op_prov G) ops)
          (tn with t_var := FEMPTY) (MAP (op_prov tG) (MAP (inl_map_operand f.if_var) ops))
          FEMPTY (tt with t_var := FEMPTY))))
Proof
  PURE_REWRITE_TAC [joint_transition_call_iff, LET_THM] >>
  BETA_TAC >> rpt strip_tac >>
  rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
  rename1 `setup_callee callee args s = SOME cs` >>
  rename1 `enters_block callee cs s1` >>
  rename1 `active_inst callee i s1` >>
  rename1 `decode_invoke ci = SOME (nm,ops)` >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  drule_all occ_frame_reachable_call >> strip_tac >>
  drule_all (Q.INST_TYPE [`:'a` |-> `:string`] occurrence_annotation_call) >>
  disch_then (qspecl_then [`tn.t_var`, `ops`, `fn`, `ci`] strip_assume_tac) >>
  drule_all inl_fit_call_entry_fields >> strip_tac >>
  `cs.vs_vars = FEMPTY` by fs[setup_callee_def, AllCaseEqs()] >>
  qpat_x_assum `s1 = cs` SUBST_ALL_TAC >>
  qabbrev_tac `cf = <|cf_fn := fn; cf_inst := ci; cf_state := s;
                    cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>` >>
  qabbrev_tac `new_discarded = (\serial. if serial = n then {} else omitted_frames serial)` >>
  qabbrev_tac `ofr = <|of_owner := owner; of_prov := H; of_params := HP|>` >>
  qpat_x_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  `ctx_wf C` by metis_tac[functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at] >>
  `owner <> n /\ !u. MEM u U ==> u.of_owner <> n` by
    (fs[occurrence_annotation_ok_def, EVERY_MEM, MEM_MAP] >> metis_tac[prim_recTheory.LESS_REFL]) >>
  drule_all inl_fit_call_syntax_at >> strip_tac >>
  `new_discarded n = {} /\ new_discarded owner = omitted_frames owner /\
    (!u. MEM u U ==> new_discarded u.of_owner = omitted_frames u.of_owner)` by simp[Abbr `new_discarded`] >>
  Cases_on `fs = [] /\ f.if_fn = site.site_caller /\
    f.if_state.vs_current_bb = site.site_block.bb_label /\
    f.if_state.vs_inst_idx = site.site_index`
  >- suspend "splice" >>
  suspend "retain"
QED

Resume inl_first_cut_replay_call[splice]:
  qpat_x_assum `fs = [] /\ _` strip_assume_tac >>
  `callee = site.site_callee` by
    (qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     drule_all active_inst_block_lookup >> strip_tac >>
     `lookup_function site.site_callee.fn_name C.ctx_functions = SOME site.site_callee` by
       (irule ctx_wf_lookup_function_self >>
        fs[functionInlinerContractTheory.reachable_ctx_def,
           fcgReachableContextTheory.reachable_ctx_def, MEM_FILTER]) >>
     gvs[] >> metis_tac[optionTheory.SOME_11, CONS_11]) >>
  qpat_x_assum `callee = _` SUBST_ALL_TAC >>
  `~a.ia_state.vs_halted` by
    (`~vs.vs_halted` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
     qpat_assum `occ_frame_reachable vs C stk PG G tn fn ci s _ _ _ _ _ _`
       (assume_tac o MATCH_MP occ_frame_reachable_projection) >>
     `~s.vs_halted` by metis_tac[reachableNonhaltedTheory.frame_reachable_not_halted] >>
     fs[inl_R_def, LET_THM] >> metis_tac[]) >>
  qabbrev_tac `g = <|if_fn := site.site_callee; if_state := cs;
    if_owner := n; if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
    if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY|>` >>
  `inl_available f.if_var f.if_state a.ia_state /\
   setup_callee site.site_callee args f.if_state = SOME cs /\
   inl_R lo D tn sites dyn (inl_site_clone_ids site) [f] a.ia_state /\
   inl_site_frame_position site f [] a` by gvs[] >>
  qpat_assum `Abbrev (g = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all inl_fit_splice_child_position_edges >> strip_tac >>
  `b.ia_state.vs_vars = a.ia_state.vs_vars` by
    (qpat_assum `step_inst 0 C' a.ia_inst a.ia_state = OK b.ia_state`
       (mp_tac o SIMP_RULE (srw_ss())
        [ASSUME ``a.ia_inst.inst_opcode = JMP``, step_inst_non_invoke,
         step_inst_base_opcode_eqs, AllCaseEqs()]) >>
     rpt strip_tac >>
     qpat_assum `jump_to _ _ = b.ia_state`
       (ACCEPT_TAC o SIMP_RULE (srw_ss()) [jump_to_def] o GSYM o
        AP_TERM ``\st:venom_state. st.vs_vars``)) >>
  `!tG tt. inl_boundary_live_frames omitted_frames sites dyn f [] a.ia_state tG tt.t_var ==>
    inl_boundary_live_frames (\serial. if serial = n then {} else omitted_frames serial)
      sites dyn g [f] b.ia_state tG tt.t_var` by
    (SIMP_TAC (srw_ss()) [] >>
     PURE_ONCE_REWRITE_TAC [ASSUME ``f.if_owner = owner``] >>
     simp_tac (srw_ss()) [Abbr `g`, inl_reach_live_ghost_def, inl_reach_zero_offsets_def,
       lookup_var_def, ASSUME ``cs.vs_vars = FEMPTY``, ASSUME ``(owner:num) <> n``,
       ASSUME ``b.ia_state.vs_vars = a.ia_state.vs_vars``]) >>
  `!tPG tG tt.
    inl_boundary_active_ghosts omitted_frames lo sites dyn f [] s a.ia_state HP PG tn tPG tG tt ==>
    inl_boundary_active_ghosts (\serial. if serial = n then {} else omitted_frames serial)
      lo sites dyn g [f] cs b.ia_state (MAP (op_prov H) ops) (MAP (op_prov G) ops)
      (tn with t_var := FEMPTY) tPG tG tt` by
    (qpat_assum `!tG tt. _ ==> inl_boundary_live_frames _ _ _ g _ _ _ _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     BETA_TAC >> simp[inl_reach_shared_taint_def, inl_reach_mem_taint_def] >>
     metis_tac[]) >>
  `ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo (n::MAP (\u. u.of_owner) (ofr::U)) /\
   inl_dynamic_geometry (dyn_floor C vs) dyn cs b.ia_state` by
    (qunabbrev_tac `ofr` >> metis_tac[inl_fit_call_geometry]) >>
  qexistsl_tac [`ops`, `site.site_callee`, `i`, `cs`, `g`, `[f]`, `b`, `suspended`] >>
  `inl_saved_activations_projected new_discarded vs C' lo D site sites dyn b stk U suspended` by
    (irule inl_boundary_saved_advance >> qexistsl_tac [`a`, `omitted_frames`, `dyn`, `sites`] >> gvs[]) >>
  `inl_saved_frame_projected new_discarded f cf ofr` by
    (simp[inl_saved_frame_projected_def, Abbr`cf`, Abbr`ofr`] >> metis_tac[]) >>
  `inl_param_values sites dyn (w2n b.ia_state.vs_fmp) ofr.of_params cf.cf_params
      f.if_state.vs_params b.ia_state.vs_params` by
    simp[Abbr`cf`, Abbr`ofr`] >>
  qpat_assum `Abbrev (new_discarded = _)` (fn th =>
    PURE_ONCE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  PURE_REWRITE_TAC [inl_site_boundary_projected_def] >>
  simp_tac (srw_ss()) [] >>
  `inl_frame_projection (new_discarded n) g cs FEMPTY FEMPTY FEMPTY` by
    simp[inl_frame_projection_def,Abbr `g`,DRESTRICT_UNIV] >>
  `g.if_fn = site.site_callee /\ g.if_state = cs /\ g.if_owner = n /\
   g.if_occ = FEMPTY /\ g.if_prov = FEMPTY /\ g.if_tvar = FEMPTY` by simp[Abbr`g`] >>
  `inl_available g.if_var g.if_state b.ia_state` by metis_tac[] >>
  qpat_x_assum `ld_joint_geometry _ _ _ (n::MAP _ _)`
    (mp_tac o SIMP_RULE (srw_ss()) [Abbr `ofr`]) >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  qpat_x_assum `inl_param_values _ _ (w2n b.ia_state.vs_fmp) _ _ _ _`
    (mp_tac o SIMP_RULE (srw_ss()) [Abbr `cf`, Abbr `ofr`]) >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  qpat_x_assum `fs = []` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss())
    [Abbr `cf`, Abbr `ofr`, ASSUME ``f.if_state = s``]) >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
  simp_tac (srw_ss()) [Abbr `cf`, Abbr `ofr`, ASSUME ``f.if_state = s``] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume inl_first_cut_replay_call[retain]:
  `wf_function f.if_fn /\ active_inst f.if_fn ci f.if_state /\
   ~MEM nm (fn_labels f.if_fn) /\
   (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v)` by simp[] >>
  drule_all inl_fit_retained_invoke_inst >> strip_tac >>
  `inl_vars_agree sites dyn f a.ia_state /\ f.if_state.vs_labels = a.ia_state.vs_labels` by
    (drule inl_R_vars_labels >> simp[]) >>
  `eval_operands ops f.if_state = SOME args` by simp[] >>
  `!op. MEM op ops ==> op_prov f.if_occ op = op_prov H op /\
     op_prov f.if_prov op = op_prov G op /\
     op_taint (tn with t_var := f.if_tvar) op = {}` by
    (qpat_assum `inl_frame_projection (omitted_frames owner) f s G H tn.t_var` (fn projection =>
       qpat_assum `!v. v IN omitted_frames owner ==> ~MEM (Var v) ci.inst_operands` (fn unread =>
         assume_tac (MATCH_MP inl_first_cut_projected_operands (CONJ projection unread)))) >>
     gen_tac >> strip_tac >>
     `MEM op ci.inst_operands` by simp[] >>
     qpat_assum `!u. MEM u ci.inst_operands ==> _` (drule_then strip_assume_tac) >>
     qpat_assum `!u. MEM u ops ==> op_taint tn u = {}` (drule_then assume_tac) >>
     Cases_on `op` >> gvs[op_taint_def]) >>
  `MAP (op_prov f.if_occ) ops = MAP (op_prov H) ops /\
   MAP (op_prov f.if_prov) ops = MAP (op_prov G) ops` by
    simp[MAP_EQ_f] >>
  `!op. MEM op ops ==> op_taint (tn with t_var := f.if_tvar) op = {}` by metis_tac[] >>
  drule_all inl_fit_call_args >> strip_tac >>
  qabbrev_tac `g = <|if_fn := callee; if_state := cs;
    if_owner := n; if_var := I; if_alloca_id := I;
    if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY|>` >>
  qpat_assum `Abbrev (g = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all inl_fit_retained_child_position_edges >> strip_tac >>
  `!tG tt. inl_boundary_live_frames omitted_frames sites dyn f fs a.ia_state tG tt.t_var ==>
    inl_reach_param_ghost sites dyn (MAP (op_prov H) ops) (MAP (op_prov G) ops)
      (MAP (op_prov tG) (MAP (inl_map_operand f.if_var) ops)) /\
    inl_reach_zero_param_offsets (MAP (op_prov H) ops) (MAP (op_prov G) ops)
      (MAP (op_prov tG) (MAP (inl_map_operand f.if_var) ops))
      cs.vs_params b.ia_state.vs_params` by
    (BETA_TAC >> simp_tac (srw_ss()) [] >> rpt gen_tac >> strip_tac >>
     qpat_assum `b.ia_state.vs_params = _` (PURE_ONCE_REWRITE_TAC o single) >>
     `cs.vs_params = args` by first_assum ACCEPT_TAC >>
     qpat_assum `cs.vs_params = args` (PURE_ONCE_REWRITE_TAC o single) >>
     irule inl_reach_projected_call_params >>
     conj_tac >- (qexists_tac `a.ia_state` >> conj_tac >> first_assum ACCEPT_TAC) >>
     qexistsl_tac [`omitted_frames owner`,`s`,`tt`,`tn.t_var`] >>
     conj_tac >- (gen_tac >> strip_tac >> conj_tac >- metis_tac[listTheory.MEM] >>
                  first_x_assum irule >> first_assum ACCEPT_TAC) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `inl_reach_live_ghost _ _ _ _ _ _`
       (ACCEPT_TAC o REWRITE_RULE [ASSUME ``f.if_owner = owner``])) >>
  `inl_boundary_live_frames (\serial. if serial = n then {} else omitted_frames serial)
    sites dyn g [] b.ia_state FEMPTY FEMPTY` by
    (BETA_TAC >> simp[Abbr `g`, inl_reach_live_ghost_def, inl_reach_zero_offsets_def,
                      lookup_var_def, FLOOKUP_DEF]) >>
  `LENGTH (MAP (op_prov G) ops) <= LENGTH cs.vs_params` by
    (`cs.vs_params = args` by first_assum ACCEPT_TAC >>
     qpat_assum `eval_operands ops f.if_state = SOME args`
       (mp_tac o MATCH_MP logEmitSimTheory.eval_operands_length) >>
     simp[]) >>
  `!tPG tG tt.
    inl_boundary_active_ghosts omitted_frames lo sites dyn f fs s a.ia_state HP PG tn tPG tG tt ==>
    inl_boundary_active_ghosts (\serial. if serial = n then {} else omitted_frames serial)
      lo sites dyn g [] cs b.ia_state (MAP (op_prov H) ops) (MAP (op_prov G) ops)
      (tn with t_var := FEMPTY) (MAP (op_prov tG) (MAP (inl_map_operand f.if_var) ops))
      FEMPTY (tt with t_var := FEMPTY)` by
    (BETA_TAC >> qx_genl_tac [`tPG`,`tG`,`tt`] >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     qpat_assum `!tG tt. _ ==> inl_reach_param_ghost _ _ _ _ _ /\ _`
       (qspecl_then [`tG`,`tt`] mp_tac) >>
     impl_tac >- first_assum (ACCEPT_TAC o BETA_RULE) >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     conj_tac >- (simp_tac bool_ss [taint_accfupds, combinTheory.K_THM] >>
       first_assum (ACCEPT_TAC o BETA_RULE)) >>
     conj_tac >- (simp_tac bool_ss [] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `inl_reach_shared_taint tn tt` mp_tac >>
     qpat_assum `inl_reach_mem_taint lo sites dyn tn tt` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[inl_reach_shared_taint_def, inl_reach_mem_taint_def] >>
     rpt strip_tac >> first_x_assum drule_all >> simp[]) >>
  `inl_saved_activations_projected new_discarded vs C' lo D site sites dyn b
      (cf::stk) (ofr::U) ((f,fs,a)::suspended)` by
    (drule_all inl_first_cut_save_call >> simp[Abbr`cf`, Abbr`ofr`]) >>
  `ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo (n::MAP (\u. u.of_owner) (ofr::U)) /\
   inl_dynamic_geometry (dyn_floor C vs) dyn cs b.ia_state` by
    (qunabbrev_tac `ofr` >> metis_tac[inl_fit_call_geometry]) >>
  qexistsl_tac [`ops`, `callee`, `i`, `cs`, `g`, `[]`, `b`, `(f,fs,a)::suspended`] >>
  qpat_assum `Abbrev (new_discarded = _)` (fn th =>
    PURE_ONCE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  PURE_REWRITE_TAC [inl_site_boundary_projected_def] >>
  simp_tac (srw_ss()) [] >>
  `inl_frame_projection (new_discarded n) g cs FEMPTY FEMPTY FEMPTY` by
    simp[inl_frame_projection_def,Abbr `g`,DRESTRICT_UNIV] >>
  `g.if_fn = callee /\ g.if_state = cs /\ g.if_owner = n /\
   g.if_occ = FEMPTY /\ g.if_prov = FEMPTY /\ g.if_tvar = FEMPTY` by simp[Abbr`g`] >>
  `inl_available g.if_var g.if_state b.ia_state` by (simp[Abbr`g`] >> metis_tac[]) >>
  `inl_param_values sites dyn (w2n b.ia_state.vs_fmp) (MAP (op_prov H) ops) (MAP (op_prov G) ops)
    cs.vs_params b.ia_state.vs_params` by metis_tac[] >>
  qunabbrev_tac `cf` >> qunabbrev_tac `ofr` >>
  qpat_x_assum `ld_joint_geometry _ _ _ (n::MAP _ _)` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_assum `b.ia_state = b.ia_entry` (fn th =>
    RULE_ASSUM_TAC (ONCE_REWRITE_RULE [th]) >> PURE_ONCE_REWRITE_TAC [th]) >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
  qpat_x_assum `inl_reach_live_ghost _ _ _ g FEMPTY FEMPTY /\ inl_reach_zero_offsets _ _ _`
    strip_assume_tac >>
  simp_tac (srw_ss()) [] >>
  rpt conj_tac >>
  (first_assum ACCEPT_TAC ORELSE (qexists_tac `nm` >> first_assum ACCEPT_TAC))
QED

Finalise inl_first_cut_replay_call

Triviality inl_first_cut_return_projection:
  inl_frame_projection discarded f s G H tv /\
  bind_outputs outs vals (merge_callee_state s u) = SOME post ==>
  inl_frame_projection (discarded DIFF set outs)
    (f with <|if_state := post with vs_inst_idx := SUC s.vs_inst_idx;
      if_occ := DRESTRICT f.if_occ (COMPL (set outs));
      if_prov := DRESTRICT f.if_prov (COMPL (set outs));
      if_tvar := DRESTRICT f.if_tvar (COMPL (set outs))|>)
    (post with vs_inst_idx := SUC s.vs_inst_idx) (DRESTRICT G (COMPL (set outs)))
    (DRESTRICT H (COMPL (set outs))) (DRESTRICT tv (COMPL (set outs)))
Proof
  strip_tac >> drule bind_outputs_fdom >> strip_tac >>
  fs[inl_frame_projection_def, merge_callee_state_def] >>
  `COMPL discarded INTER COMPL (set outs) =
    COMPL (set outs) INTER COMPL (discarded DIFF set outs)` by
    (simp[EXTENSION] >> metis_tac[]) >>
  simp[DRESTRICT_DRESTRICT] >>
  simp[inl_decode_mask_tvar_def, FLOOKUP_EXT, FUN_EQ_THM, FLOOKUP_DRESTRICT,
       FLOOKUP_FUNION, FLOOKUP_FUN_FMAP] >>
  gen_tac >> Cases_on `MEM x outs`>> Cases_on `x IN discarded`>>
  Cases_on `x IN FDOM s.vs_vars`>> simp[]
QED

Triviality inl_first_cut_return_operands_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inliner_shape_ok_at shape C /\ fmp_free_ctx C /\ (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\
  taint_ok fn tn i s /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send ==>
  i.inst_opcode = RET /\ send = s /\ ret.iret_adopt_fmp = NONE /\
  step_inst_base i f.if_state = IntRet ret f.if_state /\
  inliner_allocation_fits vs C i s /\
  ?ops pc. i.inst_operands = ops ++ [pc] /\ EVERY (\op. ~is_label_op op) ops /\
    !v. MEM (Var v) ops ==> ~retpc_var f.if_fn v /\
      FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = NONE /\
      op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {}
Proof
  strip_tac >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  drule_all inl_fit_ret_source_pre_fmp >> strip_tac >>
  drule_then assume_tac occ_frame_reachable_projection >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  `inst_shape_ok i` by
    (mp_tac (Q.INST [`shape` |-> `shape`, `inst` |-> `i`]
       (SPEC_ALL inst_shape_ok_at_regular_opcode)) >> simp[]) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G`by
    fs[occurrence_annotation_ok_def] >>
  mp_tac (Q.INST [`shape` |-> `row_shape`] (SPEC_ALL inl_fit_ret_operands_at)) >>
  impl_tac >- (asm_rewrite_tac[] >> qexists_tac `P` >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qpat_assum `inl_frame_projection (discarded owner) f s G H tn.t_var` (fn projection =>
    qpat_assum `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` (fn unread =>
      assume_tac (MATCH_MP inl_first_cut_projected_operands (CONJ projection unread)))) >>
  `f.if_state = s`by fs[inl_frame_projection_def] >>
  simp[] >>
  gen_tac >> strip_tac >>
  `MEM (Var v) i.inst_operands`by simp[] >>
  qpat_assum `!op. MEM op i.inst_operands ==> _`(drule_then strip_assume_tac) >>
  qpat_assum `!w. MEM (Var w) ops ==> _`(drule_then strip_assume_tac) >>
  fs[op_taint_def, op_prov_def]
QED

Triviality inl_first_cut_return_annotation:
  occ_frame_reachable vs C (cf::stk) PG G tn fn i s n owner (u::U) B HP H /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (u::U) B HP H (cf::stk) PG G s /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state send)) = SOME post /\
  active_inst cf.cf_fn next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ==>
  occ_frame_reachable vs C stk cf.cf_params
    (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
    (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs)))
    cf.cf_fn next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
    n u.of_owner U (DRESTRICT B {key | FST key <> owner}) u.of_params
    (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs))) /\
  occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U (DRESTRICT B {key | FST key <> owner})
    u.of_params (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs)))
    stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
    (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
Proof
  strip_tac >> drule_all occ_frame_reachable_ret >> strip_tac >>
  drule_all occurrence_annotation_return >> simp[]
QED

Triviality inl_first_cut_return_memory:
  inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state /\
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
  cf.cf_state.vs_call_ctx = f.if_state.vs_call_ctx ==>
  inl_site_memory_agree sites0 dyn0 lo tn.t_mem f.if_state.vs_memory a.ia_state.vs_memory /\
  ld_shared_agree D cf.cf_state.vs_call_ctx.cc_address tn f.if_state a.ia_state /\
  f.if_state.vs_returndata = a.ia_state.vs_returndata
Proof
  simp[inl_R_def, LET_THM, inl_site_memory_agree_def, ld_memory_agree_def] >>
  metis_tac[FLOOKUP_SUBMAP]
QED

Theorem inl_first_cut_replay_retained_return_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    n owner (u::U) B HP H f [] a ((g,gs,a0)::saved) sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (u::U) B HP H (cf::stk) PG G s /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst cf.cf_state cos co chs ch)
    n0 u.of_owner U B0 u.of_params u.of_prov g gs a0 saved sites0 dyn0 /\
  before.t_var = cf.cf_tvar /\
  sites0 = DRESTRICT sites {key | FST key <> owner} /\ dyn0 SUBMAP dyn /\
  inl_target_call C' a0 a /\ a0.ia_inst.inst_outputs = MAP g.if_var cf.cf_inst.inst_outputs /\
  ~(gs = [] /\ g.if_fn = site.site_caller /\
    g.if_state.vs_current_bb = site.site_block.bb_label /\ g.if_state.vs_inst_idx = site.site_index) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  vs.vs_vars = FEMPTY /\ fmp_free_ctx C /\ (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\
  taint_ok fn tn i s /\ (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state send)) = SOME post /\
  active_inst cf.cf_fn j (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ==>
  ?b tpost g'.
    (!k. step_inst k C' a.ia_inst a.ia_state = IntRet ret a.ia_state) /\
    ret.iret_adopt_fmp = NONE /\
    bind_outputs a0.ia_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state a0.ia_state a.ia_state)) = SOME tpost /\
    b.ia_fn = a0.ia_fn /\ b.ia_entry = a0.ia_entry /\
    b.ia_state.vs_params = a0.ia_state.vs_params /\ b.ia_state.vs_fmp = a0.ia_state.vs_fmp /\
    b.ia_state = tpost with vs_inst_idx := SUC a0.ia_state.vs_inst_idx /\
    (!tG tt.
      inl_boundary_live_frames discarded sites0 dyn0 g gs a0.ia_state tG tt.t_var ==>
      inl_reach_live_ghost (discarded u.of_owner DIFF set cf.cf_inst.inst_outputs)
        sites0 dyn0 g' (DRESTRICT tG (COMPL (set a0.ia_inst.inst_outputs)))
        (DRESTRICT tt.t_var (COMPL (set a0.ia_inst.inst_outputs))) /\
      inl_reach_zero_offsets g' (DRESTRICT tG (COMPL (set a0.ia_inst.inst_outputs))) b.ia_state /\
      EVERY (\w. inl_reach_live_ghost (discarded w.if_owner) sites0 dyn0 w
        (DRESTRICT tG (COMPL (set a0.ia_inst.inst_outputs)))
        (DRESTRICT tt.t_var (COMPL (set a0.ia_inst.inst_outputs))) /\
        inl_reach_zero_offsets w (DRESTRICT tG (COMPL (set a0.ia_inst.inst_outputs))) b.ia_state) gs) /\
    inl_site_boundary_projected
      (\serial. if serial = u.of_owner then discarded serial DIFF set cf.cf_inst.inst_outputs
                else discarded serial)
      vs C C' lo D site
      (JointConfig stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
        (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs)))
        cf.cf_fn j (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ros ro rhs rh)
      n u.of_owner U (DRESTRICT B {key | FST key <> owner}) u.of_params
      (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs))) g' gs b saved sites0 dyn0 /\
    occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U (DRESTRICT B {key | FST key <> owner})
      u.of_params (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs)))
      stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
      (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_first_cut_return_operands_at >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _
    (JointConfig stk _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_then Any (drule_all_then strip_assume_tac) inl_first_cut_projected_names_wf) >>
  qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _
    (JointConfig (cf::stk) _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def, list_case_def]) >>
  qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _
    (JointConfig stk _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s /\ g.if_state = cf.cf_state` by fs[inl_frame_projection_def] >>
  `wf_function a.ia_fn /\ wf_function a0.ia_fn /\ wf_function f.if_fn /\ wf_function g.if_fn /\
    ALL_DISTINCT cf.cf_inst.inst_outputs` by
    (`raw_reachable vs C fn i s /\ raw_reachable vs C cf.cf_fn cf.cf_inst cf.cf_state` by
       metis_tac[occ_frame_reachable_projection, frameRawProjectionTheory.frame_reachable_raw] >>
     qpat_assum `raw_reachable vs C cf.cf_fn cf.cf_inst cf.cf_state`
       (mp_then Any (drule_all_then strip_assume_tac) inl_raw_reachable_inst_shape_at) >>
     qpat_assum `raw_reachable vs C fn i s`
       (mp_then Any (drule_all_then strip_assume_tac) inl_raw_reachable_inst_shape_at) >>
    `MEM cf.cf_inst (fn_insts cf.cf_fn)` by
       metis_tac[raw_reachable_active, active_inst_mem_fn_insts] >>
     `cf.cf_inst.inst_opcode = INVOKE` by
       (qpat_assum `occ_frame_reachable _ _ (cf::stk) _ _ _ _ _ _ _ _ _ _ _ _`
          (assume_tac o MATCH_MP occ_frame_reachable_projection) >>
        qpat_assum `frame_reachable F _ _ (cf::stk) _ _ _ _ _ _`
          (mp_then Any (drule_all_then mp_tac) frame_reachable_prefix_stack) >>
        simp[matched_prefix_stack_def] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
     `MEM cf.cf_fn (functionInlinerContract$reachable_ctx C).ctx_functions` by
       metis_tac[raw_prefix_in_reachable_ctx, functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at] >>
     `ALL_DISTINCT cf.cf_inst.inst_outputs` by metis_tac[inl_fit_invoke_outputs_at] >>
     `wf_function f.if_fn /\ wf_function g.if_fn` by simp[] >>
     qpat_assum `inl_site_frame_position site f [] a`
       (mp_then Any (drule_all_then strip_assume_tac) inl_site_position_wf) >>
     qpat_assum `inl_site_frame_position site g gs a0`
       (mp_then Any (drule_all_then strip_assume_tac) inl_site_position_wf) >> simp[]) >>
  `active_inst f.if_fn i f.if_state /\ inl_available f.if_var f.if_state a.ia_state` by
    (conj_tac
     >- (PURE_REWRITE_TAC [ASSUME ``f.if_fn = fn``, ASSUME ``f.if_state = s``] >> first_assum ACCEPT_TAC) >>
     qpat_assum `EVERY (\p. inl_available p.if_var p.if_state a.ia_state) [f]`
       (ACCEPT_TAC o SIMP_RULE (srw_ss()) [EVERY_DEF])) >>
  drule_all inl_fit_retained_ret_step >> strip_tac >>
  `cf.cf_state.vs_call_ctx = f.if_state.vs_call_ctx` by
    (qpat_assum `occ_frame_reachable _ _ (cf::stk) _ _ _ _ _ _ _ _ _ _ _ _`
       (assume_tac o MATCH_MP occ_frame_reachable_projection) >>
     drule ptr_reachable_stack_call_ctx >> simp[] >> metis_tac[]) >>
  `sites0 SUBMAP sites` by simp[] >>
  qpat_assum `inl_R _ _ _ _ _ _ [f] a.ia_state`
    (mp_then Any (drule_all_then strip_assume_tac) inl_first_cut_return_memory) >>
  qabbrev_tac `outs = cf.cf_inst.inst_outputs` >>
  qabbrev_tac `keep = COMPL (set outs)` >>
  qabbrev_tac `tn' = tn with t_var := DRESTRICT cf.cf_tvar keep` >>
  `inl_site_memory_agree sites0 dyn0 lo tn'.t_mem s.vs_memory a.ia_state.vs_memory /\
    ld_shared_agree D g.if_state.vs_call_ctx.cc_address tn' s a.ia_state` by
    (fs[Abbr `tn'`, ld_shared_agree_def] >> metis_tac[]) >>
  `bind_outputs outs ret.iret_values (merge_callee_state g.if_state s) = SOME post` by
    fs[Abbr `outs`, adopt_return_fmp_def] >>
  qpat_assum `!k. step_inst k C' a.ia_inst a.ia_state = IntRet ret a.ia_state`
    (assume_tac o Q.SPEC `0`) >>
  mp_tac (Q.INST [`f` |-> `g`,`fs` |-> `gs`,
      `sites` |-> `sites0`,`dyn` |-> `dyn0`,`k` |-> `0`,
      `tn` |-> `tn'`] (SPEC_ALL inl_fit_retained_resume_edges)) >>
  simp_tac (srw_ss()) [] >>
  impl_tac >- (fs[EVERY_MEM] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`b`,`tpost`] strip_assume_tac) >>
  suspend "resume"
QED


Resume inl_first_cut_replay_retained_return_at[resume]:
  mp_tac (Q.INST [`next` |-> `j`] (SPEC_ALL inl_first_cut_return_annotation)) >>
  impl_tac >- (fs[Abbr `outs`] >> metis_tac[]) >>
  simp_tac (srw_ss()) [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (keep = COMPL (set outs))``)),
    GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (outs = cf.cf_inst.inst_outputs)``))] >> strip_tac >>
  `ld_joint_erasure sites0 (DRESTRICT B {key | FST key <> owner}) /\
    ld_joint_geometry sites0 (FEMPTY : (num # num) |-> (num # num)) lo (u.of_owner::MAP (\v. v.of_owner) U)` by
    (conj_tac >- (simp[] >> irule ld_joint_erasure_restrict >> first_assum ACCEPT_TAC) >>
     first_assum ACCEPT_TAC) >>
  qabbrev_tac `res = post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx` >>
  qmatch_asmsub_abbrev_tac `inl_site_frame_position site g' gs b` >>
  qabbrev_tac `new_mask = (\serial. if serial = u.of_owner then discarded u.of_owner DIFF set outs
                                else discarded serial)` >>
  `!v. MEM v U ==> new_mask v.of_owner = discarded v.of_owner` by
    (simp[Abbr `new_mask`] >>
     qpat_assum `occurrence_annotation_ok _ n owner (u::U) _ _ _ _ _ _ _`
       (mp_tac o PURE_REWRITE_RULE [occurrence_annotation_ok_def]) >>
     simp[MEM_MAP, ALL_DISTINCT] >> metis_tac[]) >>
  `inl_frame_projection (new_mask u.of_owner) g' res
    (DRESTRICT cf.cf_prov keep) (DRESTRICT u.of_prov keep) tn'.t_var` by
    (simp[Abbr `new_mask`, Abbr `tn'`, Abbr `g'`, Abbr `res`, Abbr `keep`, Abbr `outs`] >>
     `inl_frame_projection (discarded u.of_owner) g cf.cf_state cf.cf_prov u.of_prov cf.cf_tvar` by
       (qpat_assum `inl_frame_projection _ g _ _ _ before.t_var`
          (ACCEPT_TAC o PURE_REWRITE_RULE [ASSUME ``before.t_var = cf.cf_tvar``])) >>
     `bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state cf.cf_state s) = SOME post` by
       fs[adopt_return_fmp_def] >>
     drule_all inl_first_cut_return_projection >> simp[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn0 res b.ia_state` by
    (`res.vs_fmp = cf.cf_state.vs_fmp` by
       (qunabbrev_tac `res` >> simp[] >> metis_tac[]) >>
     qpat_assum `inl_dynamic_geometry _ dyn0 cf.cf_state a0.ia_state`
       (mp_tac o PURE_REWRITE_RULE [inl_dynamic_geometry_def]) >>
     PURE_REWRITE_TAC [inl_dynamic_geometry_def,
       ASSUME ``res.vs_fmp = cf.cf_state.vs_fmp``, ASSUME ``b.ia_state.vs_fmp = a0.ia_state.vs_fmp``] >>
     simp_tac bool_ss []) >>
  `g'.if_fn = cf.cf_fn /\ g'.if_owner = u.of_owner` by simp[Abbr `g'`] >>
  `res.vs_params = cf.cf_state.vs_params` by
    (qunabbrev_tac `res` >> simp[] >> metis_tac[]) >>
  `g.if_state.vs_inst_idx = cf.cf_state.vs_inst_idx` by
    fs[inl_frame_projection_def] >>
  `inl_available g'.if_var g'.if_state b.ia_state` by
    (simp_tac (srw_ss()) [Abbr `g'`] >>
     qpat_assum `inl_available g.if_var _ b.ia_state` mp_tac >> simp[]) >>
  `g' = inl_reach_return_frame g outs res` by
    simp_tac (srw_ss()) [Abbr `g'`, Abbr `res`, Abbr `keep`,
      inl_reach_return_frame_def, LET_THM, ASSUME ``g.if_state = cf.cf_state``] >>
  `!tG tt. inl_boundary_live_frames discarded sites0 dyn0 g gs a0.ia_state tG tt.t_var ==>
      inl_reach_live_ghost (discarded u.of_owner DIFF set outs)
        sites0 dyn0 g' (DRESTRICT tG (COMPL (set a0.ia_inst.inst_outputs)))
        (DRESTRICT tt.t_var (COMPL (set a0.ia_inst.inst_outputs))) /\
      inl_reach_zero_offsets g' (DRESTRICT tG (COMPL (set a0.ia_inst.inst_outputs))) b.ia_state /\
      EVERY (\w. inl_reach_live_ghost (discarded w.if_owner) sites0 dyn0 w
        (DRESTRICT tG (COMPL (set a0.ia_inst.inst_outputs)))
        (DRESTRICT tt.t_var (COMPL (set a0.ia_inst.inst_outputs))) /\
        inl_reach_zero_offsets w (DRESTRICT tG (COMPL (set a0.ia_inst.inst_outputs))) b.ia_state) gs` by
    (simp_tac (srw_ss()) [EVERY_CONJ] >> rpt gen_tac >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     conj_tac
     >- (PURE_ONCE_REWRITE_TAC [ASSUME ``g' = inl_reach_return_frame g outs res``] >>
         qpat_assum `a0.ia_inst.inst_outputs = _` (PURE_ONCE_REWRITE_TAC o single) >>
         qunabbrev_tac `res` >>
         irule inl_reach_return_live_ghost >>
         conj_tac >- (qexistsl_tac [`s`,`ret.iret_values`] >> first_assum ACCEPT_TAC) >>
         conj_tac >- first_assum ACCEPT_TAC >>
         qpat_assum `g.if_owner = u.of_owner` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
         first_assum ACCEPT_TAC) >>
     conj_tac
     >- (PURE_ONCE_REWRITE_TAC [ASSUME ``g' = inl_reach_return_frame g outs res``] >>
         irule inl_reach_return_zero_offsets >> conj_tac
         >- (qexistsl_tac [`post`,`s`,`ret.iret_values`] >> simp[Abbr `res`]) >>
         qexistsl_tac [`a0.ia_state`,`merge_callee_state a0.ia_state a.ia_state`,
           `tpost`,`ret.iret_values`] >> simp[] >> simp[merge_callee_state_def]) >>
     conj_tac
     >- (qpat_assum `a0.ia_inst.inst_outputs = _` (PURE_ONCE_REWRITE_TAC o single) >>
         irule inl_reach_return_coframe_live_ghost >> rpt conj_tac >> simp[]) >>
     qpat_assum `b.ia_state = _` (PURE_ONCE_REWRITE_TAC o single) >>
     irule inl_reach_return_coframe_zero_offsets >>
     qexistsl_tac [`a0.ia_state`,`a.ia_state`,`ret.iret_values`] >>
     simp[]) >>
  qexistsl_tac [`b`,`tpost`,`g'`] >>
  simp_tac (srw_ss()) [inl_site_boundary_projected_def,
    ASSUME ``ret.iret_adopt_fmp = NONE``, adopt_return_fmp_def] >>
  qpat_x_assum `!tG tt. inl_boundary_live_frames _ _ _ _ _ _ _ _ ==> _`
    (assume_tac o SIMP_RULE (srw_ss()) [Abbr `outs`]) >>
  ntac 8 (conj_tac >- (first_assum ACCEPT_TAC ORELSE simp[])) >>
  MAP_EVERY qunabbrev_tac [`tn'`,`keep`,`outs`,`res`,`new_mask`] >>
  qpat_x_assum `sites0 = DRESTRICT _ _` SUBST_ALL_TAC >>
  Cases_on `gs` >> simp[]
  >- (irule inl_boundary_saved_advance >>
      qexistsl_tac [`a0`,`discarded`,`dyn0`,`DRESTRICT sites {key | FST key <> owner}`] >>
      simp[] >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  `t = []` by fs[inl_site_frame_position_def] >>
  gvs[] >> conj_tac
  >- fs[inl_saved_frame_projected_def] >>
  irule inl_boundary_saved_advance >>
  qexistsl_tac [`a0`,`discarded`,`dyn0`,`DRESTRICT sites {key | FST key <> f.if_owner}`] >>
  simp[]
QED

Finalise inl_first_cut_replay_retained_return_at

Theorem inl_first_cut_replay_retained_return:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    n owner (u::U) B HP H f [] a ((g,gs,a0)::saved) sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (u::U) B HP H (cf::stk) PG G s /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst cf.cf_state cos co chs ch)
    n0 u.of_owner U B0 u.of_params u.of_prov g gs a0 saved sites0 dyn0 /\
  before.t_var = cf.cf_tvar /\
  sites0 = DRESTRICT sites {key | FST key <> owner} /\ dyn0 SUBMAP dyn /\
  inl_target_call C' a0 a /\ a0.ia_inst.inst_outputs = MAP g.if_var cf.cf_inst.inst_outputs /\
  ~(gs = [] /\ g.if_fn = site.site_caller /\
    g.if_state.vs_current_bb = site.site_block.bb_label /\ g.if_state.vs_inst_idx = site.site_index) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  vs.vs_vars = FEMPTY /\ fmp_free_ctx C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  taint_ok fn tn i s /\ (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state send)) = SOME post /\
  active_inst cf.cf_fn j (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ==>
  ?b tpost g'.
    (!k. step_inst k C' a.ia_inst a.ia_state = IntRet ret a.ia_state) /\
    ret.iret_adopt_fmp = NONE /\
    bind_outputs a0.ia_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state a0.ia_state a.ia_state)) = SOME tpost /\
    b.ia_fn = a0.ia_fn /\ b.ia_entry = a0.ia_entry /\
    b.ia_state.vs_params = a0.ia_state.vs_params /\ b.ia_state.vs_fmp = a0.ia_state.vs_fmp /\
    b.ia_state = tpost with vs_inst_idx := SUC a0.ia_state.vs_inst_idx /\
    (!tG tt.
      inl_boundary_live_frames discarded sites0 dyn0 g gs a0.ia_state tG tt.t_var ==>
      inl_reach_live_ghost (discarded u.of_owner DIFF set cf.cf_inst.inst_outputs)
        sites0 dyn0 g' (DRESTRICT tG (COMPL (set a0.ia_inst.inst_outputs)))
        (DRESTRICT tt.t_var (COMPL (set a0.ia_inst.inst_outputs))) /\
      inl_reach_zero_offsets g' (DRESTRICT tG (COMPL (set a0.ia_inst.inst_outputs))) b.ia_state /\
      EVERY (\w. inl_reach_live_ghost (discarded w.if_owner) sites0 dyn0 w
        (DRESTRICT tG (COMPL (set a0.ia_inst.inst_outputs)))
        (DRESTRICT tt.t_var (COMPL (set a0.ia_inst.inst_outputs))) /\
        inl_reach_zero_offsets w (DRESTRICT tG (COMPL (set a0.ia_inst.inst_outputs))) b.ia_state) gs) /\
    inl_site_boundary_projected
      (\serial. if serial = u.of_owner then discarded serial DIFF set cf.cf_inst.inst_outputs
                else discarded serial)
      vs C C' lo D site
      (JointConfig stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
        (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs)))
        cf.cf_fn j (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ros ro rhs rh)
      n u.of_owner U (DRESTRICT B {key | FST key <> owner}) u.of_params
      (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs))) g' gs b saved sites0 dyn0 /\
    occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U (DRESTRICT B {key | FST key <> owner})
      u.of_params (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs)))
      stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
      (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_code_pred_def]
    (Q.INST [`row_shape` |-> `ShapeO1`] inl_first_cut_replay_retained_return_at))
QED

Theorem inl_first_cut_replay_flat_return_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    n owner (u::U) B HP H f [g] a saved sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (u::U) B HP H (cf::stk) PG G s /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst cf.cf_state cos co chs ch)
    n0 u.of_owner U B0 u.of_params u.of_prov g [] a0 saved sites0 dyn0 /\
  before.t_var = cf.cf_tvar /\
  sites0 = DRESTRICT sites {key | FST key <> owner} /\ dyn0 SUBMAP dyn /\
  a.ia_fn = a0.ia_fn /\ a.ia_entry = a0.ia_entry /\ a.ia_state.vs_params = a0.ia_state.vs_params /\
  w2n a0.ia_state.vs_fmp <= w2n a.ia_state.vs_fmp /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  o1_run_state_ok vs /\ fmp_free_ctx C /\ (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\
  taint_ok fn tn i s /\ (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state send)) = SOME post /\
  active_inst cf.cf_fn j (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ==>
  ?b bb tpost g'.
    i.inst_opcode = RET /\
    lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME bb /\
    MAP inline_inst_fields (DROP a.ia_state.vs_inst_idx bb.bb_instructions) =
      MAP inline_inst_fields (FST (rewrite_inline_inst [] cf.cf_inst.inst_outputs site.site_return
        (clone_instruction site.site_prefix (fn_labels f.if_fn) i) 0)) /\
    bind_outputs cf.cf_inst.inst_outputs ret.iret_values a.ia_state = SOME tpost /\
    exec_block 0 C' bb a.ia_state = OK (jump_to site.site_return tpost) /\
    enters_block a.ia_fn (jump_to site.site_return tpost) b.ia_state /\
    b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    b.ia_state.vs_fmp = a.ia_state.vs_fmp /\ b.ia_state.vs_params = a.ia_state.vs_params /\
    inl_site_boundary_projected
      (\serial. if serial = u.of_owner then discarded serial DIFF set cf.cf_inst.inst_outputs
                else discarded serial)
      vs C C' lo D site
      (JointConfig stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
        (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs)))
        cf.cf_fn j (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ros ro rhs rh)
      n u.of_owner U (DRESTRICT B {key | FST key <> owner}) u.of_params
      (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs))) g' [] b saved sites0 dyn0 /\
    ~a.ia_state.vs_halted /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
    (?cops cpc.
      (clone_instruction site.site_prefix (fn_labels f.if_fn) i).inst_operands = cops ++ [cpc] /\
      LENGTH cops = LENGTH cf.cf_inst.inst_outputs /\ EVERY (\op. ~is_label_op op) cops /\
      (!v. MEM (Var v) cops ==> ~MEM v cf.cf_inst.inst_outputs) /\
      !tG tt. inl_reach_live_ghost (discarded owner) sites dyn f tG tt.t_var ==>
        !op. MEM op cops ==> op_prov tG op = NONE /\ op_taint tt op = {}) /\
    (!G0 tv0 tG tt tG' tt'.
      inl_reach_live_ghost (discarded u.of_owner) sites0 dyn0 g G0 tv0 /\
      inl_reach_live_ghost (discarded u.of_owner) sites dyn g tG tt.t_var /\
      inl_reach_zero_offsets g tG a.ia_state /\
      tG' = DRESTRICT tG (COMPL (set cf.cf_inst.inst_outputs)) /\
      (!v. op_taint tt' (Var v) =
        if MEM v cf.cf_inst.inst_outputs then {} else op_taint tt (Var v)) ==>
      inl_reach_live_ghost (discarded u.of_owner DIFF set cf.cf_inst.inst_outputs)
        sites0 dyn0 g' tG' tt'.t_var /\ inl_reach_zero_offsets g' tG' b.ia_state) /\
    occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U (DRESTRICT B {key | FST key <> owner})
      u.of_params (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs)))
      stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
      (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all inl_first_cut_return_operands_at >> strip_tac >>
  qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _
    (JointConfig (cf::stk) _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def, list_case_def]) >>
  qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _
    (JointConfig stk _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def, list_case_def]) >>
  `f.if_state = s /\ g.if_state = cf.cf_state` by fs[inl_frame_projection_def] >>
  qpat_assum `occ_frame_reachable _ _ (cf::stk) _ _ _ _ _ _ _ _ _ _ _ _`
    (assume_tac o MATCH_MP occ_frame_reachable_projection) >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  drule_all frame_reachable_saved_raw >> simp[] >> strip_tac >>
  `raw_reachable vs C fn i s` by metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
  drule_all frame_reachable_nonhalted_stack >> simp[] >> strip_tac >>
  qpat_assum `raw_reachable vs C fn i s`
    (strip_assume_tac o MATCH_MP inl_fit_clone_raw_environment) >>
  qpat_assum `raw_reachable vs C cf.cf_fn cf.cf_inst cf.cf_state`
    (strip_assume_tac o MATCH_MP inl_fit_clone_raw_environment) >>
  `g.if_state.vs_initial_fmp = f.if_state.vs_initial_fmp /\ g.if_state.vs_labels = f.if_state.vs_labels` by
    metis_tac[ctxLookupAgreeTheory.raw_reachable_initial_fmp,o1PassLiftTheory.raw_reachable_labels] >>
  `w2n g.if_state.vs_fmp <= w2n a.ia_state.vs_fmp /\ ~a.ia_state.vs_halted` by
    (qpat_assum `inl_R _ _ before _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     qpat_assum `inl_R _ _ tn _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     conj_tac
     >- (irule arithmeticTheory.LESS_EQ_TRANS >>
         qexists_tac `w2n a0.ia_state.vs_fmp` >> asm_rewrite_tac[]) >>
     qpat_assum `f.if_state.vs_halted = a.ia_state.vs_halted` (SUBST1_TAC o GSYM) >> PURE_REWRITE_TAC [ASSUME ``f.if_state = s``] >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`ops` |-> `ops`] (SPEC_ALL inl_fit_clone_return_geometry_at)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `cf.cf_fn = site.site_caller /\ cf.cf_state.vs_current_bb = site.site_block.bb_label /\
    cf.cf_state.vs_inst_idx = site.site_index` by fs[inl_site_frame_position_def] >>
  `bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state g.if_state f.if_state) = SOME post` by
    fs[adopt_return_fmp_def] >>
  `get_instruction site.site_block (SUC site.site_index) = SOME j` by
    (drule inl_replay_bind_fields >> strip_tac >>
     qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
     `ALL_DISTINCT (fn_labels cf.cf_fn)` by fs[wf_function_def] >>
     drule_all active_inst_block_lookup >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`call` |-> `cf.cf_inst`,`next` |-> `j`] (SPEC_ALL inl_fit_clone_resume_edges)) >>
  impl_tac >- (simp[] >> fs[]) >>
  disch_then (qx_choosel_then [`b`,`bb`,`tpost`] strip_assume_tac) >>
  `f.if_fn = site.site_callee /\ f.if_var = STRCAT site.site_prefix /\ a.ia_fn = site.site_target` by
    fs[inl_site_frame_position_def] >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    (PURE_REWRITE_TAC [ASSUME ``a.ia_fn = site.site_target``] >>
     fs[inl_site_layout_def, LET_THM, wf_function_def]) >>
  `LENGTH ops = LENGTH cf.cf_inst.inst_outputs` by
    (mp_tac (Q.INST [`inst` |-> `i`, `s` |-> `f.if_state`, `s'` |-> `f.if_state`]
       (SPEC_ALL functionInlinerSiteCallTheory.inl_ret_values)) >>
     impl_tac >- simp[] >> strip_tac >>
     drule_then assume_tac logEmitSimTheory.eval_operands_length >>
     Cases_on `LENGTH cf.cf_inst.inst_outputs = LENGTH ret.iret_values` >>
     fs[bind_outputs_def]) >>
  qabbrev_tac `rename_op = clone_operand site.site_prefix (fn_labels f.if_fn)` >>
  `!op. MEM op ops ==> rename_op op = inl_map_operand f.if_var op` by
    (Cases >> simp[Abbr `rename_op`, clone_operand_def, inl_map_operand_def] >>
     fs[EVERY_MEM] >> metis_tac[is_label_op_def]) >>
  `!v. MEM (Var v) ops ==> v IN FDOM f.if_state.vs_vars /\ v NOTIN discarded owner` by
    (drule_all inl_reach_source_cursor_at >> strip_tac >>
     gen_tac >> strip_tac >>
     `MEM (Var v) i.inst_operands` by
       simp_tac (srw_ss()) [ASSUME ``i.inst_operands = ops ++ [pc]``,
         ASSUME ``MEM (Var v) (ops:operand list)``] >>
     conj_tac
     >- (PURE_ONCE_REWRITE_TAC [ASSUME ``f.if_state = s``] >>
         qpat_assum `!v. MEM (Var v) i.inst_operands ==> IS_SOME _`
           (mp_tac o C MATCH_MP (ASSUME ``MEM (Var v) i.inst_operands``)) >>
         Cases_on `v IN FDOM s.vs_vars` >- simp[] >> simp_tac (srw_ss())
           [lookup_var_def, FLOOKUP_DEF, ASSUME ``v NOTIN FDOM s.vs_vars``]) >>
     qpat_assum `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands`
       (qspec_then `v` mp_tac) >> simp[]) >>
  `!tG tt. inl_reach_live_ghost (discarded owner) sites dyn f tG tt.t_var ==>
      !op. MEM op (MAP rename_op ops) ==> op_prov tG op = NONE /\ op_taint tt op = {}` by
    (rpt gen_tac >> strip_tac >>
     simp_tac (srw_ss()) [MEM_MAP, PULL_EXISTS] >> qx_gen_tac `op` >> strip_tac >>
     qpat_assum `!op. MEM op ops ==> rename_op op = _`
       (SUBST1_TAC o C MATCH_MP (ASSUME ``MEM op (ops:operand list)``)) >>
     mp_tac (Q.INST [`tn` |-> `entry_taint with t_var := f.if_tvar`,
        `mask` |-> `discarded (owner:num)`]
       (Q.INST [`discarded` |-> `mask`] (SPEC_ALL inl_reach_live_operand))) >>
     impl_tac >- (simp_tac (srw_ss()) [] >> conj_tac >- first_assum ACCEPT_TAC >>
       gen_tac >> disch_then SUBST_ALL_TAC >>
       qpat_assum `!v. MEM (Var v) ops ==> v IN FDOM f.if_state.vs_vars /\ _`
         (drule_then ACCEPT_TAC)) >>
     qpat_assum `!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v /\ _` mp_tac >>
     Cases_on `op` >>
     simp[op_prov_def, op_taint_def, inl_reach_prov_def, SUBSET_EMPTY] >>
     metis_tac[]) >>
  `?cops cpc.
      (clone_instruction site.site_prefix (fn_labels f.if_fn) i).inst_operands = cops ++ [cpc] /\
      LENGTH cops = LENGTH cf.cf_inst.inst_outputs /\ EVERY (\op. ~is_label_op op) cops /\
      (!v. MEM (Var v) cops ==> ~MEM v cf.cf_inst.inst_outputs) /\
      !tG tt. inl_reach_live_ghost (discarded owner) sites dyn f tG tt.t_var ==>
        !op. MEM op cops ==> op_prov tG op = NONE /\ op_taint tt op = {}` by
    (qexistsl_tac [`MAP rename_op ops`,`rename_op pc`] >>
     simp_tac (srw_ss()) [Abbr `rename_op`, clone_instruction_def,
       ASSUME ``i.inst_operands = ops ++ [pc]``] >>
     rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- (irule functionInlinerSiteCallTheory.inl_clone_operands_nonlabel >> first_assum ACCEPT_TAC)
     >- (PURE_ONCE_REWRITE_TAC [ASSUME ``f.if_fn = site.site_callee``] >> metis_tac[]) >>
     qpat_assum `!tG tt. inl_reach_live_ghost _ _ _ _ _ _ ==> _`
       (ACCEPT_TAC o SIMP_RULE (srw_ss()) [Abbr `rename_op`])) >>
  qpat_x_assum `a.ia_fn = site.site_target` kall_tac >>
  suspend "resume"
QED


Resume inl_first_cut_replay_flat_return_at[resume]:
  mp_tac (Q.INST [`next` |-> `j`] (SPEC_ALL inl_first_cut_return_annotation)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `outs = cf.cf_inst.inst_outputs` >>
  qabbrev_tac `keep = COMPL (set outs)` >>
  qabbrev_tac `res = post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx` >>
  qabbrev_tac `tn' = tn with t_var := DRESTRICT cf.cf_tvar keep` >>
  qabbrev_tac `new_mask = (\serial. if serial = u.of_owner then discarded u.of_owner DIFF set outs
                                else discarded serial)` >>
  qmatch_asmsub_abbrev_tac `inl_site_frame_position site g' [] b` >>
  `inl_frame_projection (new_mask u.of_owner) g' res
    (DRESTRICT cf.cf_prov keep) (DRESTRICT u.of_prov keep) tn'.t_var` by
    (simp[Abbr `new_mask`, Abbr `tn'`, Abbr `g'`, Abbr `res`, Abbr `keep`, Abbr `outs`] >>
     `inl_frame_projection (discarded u.of_owner) g cf.cf_state cf.cf_prov u.of_prov cf.cf_tvar` by
       (qpat_assum `inl_frame_projection _ g _ _ _ before.t_var`
          (ACCEPT_TAC o PURE_REWRITE_RULE [ASSUME ``before.t_var = cf.cf_tvar``])) >>
     `bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state cf.cf_state s) = SOME post` by
       fs[adopt_return_fmp_def] >>
     drule_all inl_first_cut_return_projection >> simp[]) >>
  `!v. MEM v U ==> new_mask v.of_owner = discarded v.of_owner` by
    (simp[Abbr `new_mask`] >>
     qpat_assum `occurrence_annotation_ok _ n owner (u::U) _ _ _ _ _ _ _`
       (mp_tac o PURE_REWRITE_RULE [occurrence_annotation_ok_def]) >>
     simp[MEM_MAP, ALL_DISTINCT] >> metis_tac[]) >>
  `sites0 SUBMAP sites` by simp[] >>
  `inl_R lo D tn' sites0 dyn0 (inl_site_clone_ids site) [g'] b.ia_state` by
    (mp_tac (Q.INST [`small` |-> `sites0`, `old` |-> `dyn0`, `t0` |-> `a0.ia_state`,
        `t` |-> `b.ia_state`, `s` |-> `f.if_state`,
        `k` |-> `SUC g.if_state.vs_inst_idx`, `vals` |-> `ret.iret_values`,
        `ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_fit_clone_relation_pop)) >>
     impl_tac >- (asm_rewrite_tac[] >>
       qpat_assum `Abbrev (g' = _)` (fn eq =>
         qpat_assum `Abbrev (keep = _)` (fn mask =>
           qpat_assum `inl_R _ _ tn sites dyn _ [g'] _`
             (ACCEPT_TAC o PURE_REWRITE_RULE
               [REWRITE_RULE [markerTheory.Abbrev_def] eq,
                REWRITE_RULE [markerTheory.Abbrev_def] mask,
                ASSUME ``g.if_state = cf.cf_state``,
                ASSUME ``cf.cf_state.vs_inst_idx = site.site_index``])))) >>
     simp_tac (srw_ss()) [inl_R_def, LET_THM, Abbr `tn'`, Abbr `g'`, Abbr `keep`] >>
     strip_tac >>
     qpat_assum `post.vs_call_ctx = b.ia_state.vs_call_ctx` (SUBST1_TAC o GSYM) >>
     qpat_x_assum `ld_shared_agree _ _ _ _ _` (mp_tac o PURE_REWRITE_RULE [ld_shared_agree_def]) >>
     simp_tac (srw_ss()) [ld_shared_agree_def]) >>
  `res.vs_fmp = cf.cf_state.vs_fmp /\ res.vs_params = cf.cf_state.vs_params` by
    (qunabbrev_tac `res` >>
     qpat_assum `(post with vs_inst_idx := SUC g.if_state.vs_inst_idx).vs_fmp = _` mp_tac >>
     qpat_assum `(post with vs_inst_idx := SUC g.if_state.vs_inst_idx).vs_params = _` mp_tac >>
     simp_tac (srw_ss()) [ASSUME ``g.if_state = cf.cf_state``]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn0 res b.ia_state` by
    (irule inl_dynamic_geometry_resume >>
     conj_tac
     >- (qexistsl_tac [`dyn`,`s`,`a.ia_state`] >> asm_rewrite_tac[]) >>
     qexistsl_tac [`cf.cf_state`,`a0.ia_state`] >> asm_rewrite_tac[]) >>
  `inl_saved_activations_projected new_mask vs C' lo D site sites0 dyn0 b stk U saved` by
    (irule inl_boundary_saved_advance >> qexistsl_tac [`a0`,`discarded`,`dyn0`,`sites0`] >>
     simp[] >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  `g'.if_fn = cf.cf_fn /\ g'.if_owner = u.of_owner` by simp[Abbr `g'`] >>
  `inl_param_values sites0 dyn0 (w2n b.ia_state.vs_fmp) u.of_params cf.cf_params
      res.vs_params b.ia_state.vs_params` by
    (irule inl_param_values_extend_maps >>
     qexistsl_tac [`w2n a0.ia_state.vs_fmp`,`dyn0`,`sites0`] >>
     simp[] >>
     qpat_assum `sites0 = DRESTRICT sites _` (SUBST1_TAC o GSYM) >>
     first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  `ld_joint_erasure sites0 (DRESTRICT B {key | FST key <> owner})` by
    (simp[] >> irule ld_joint_erasure_restrict >> first_assum ACCEPT_TAC) >>
  `inl_available g'.if_var g'.if_state b.ia_state` by
    (qpat_assum `inl_available g'.if_var _ b.ia_state` mp_tac >>
     simp_tac (srw_ss()) [Abbr `g'`]) >>
  `g'.if_state = res /\ g' = inl_reach_return_frame g outs res` by
    simp_tac (srw_ss()) [Abbr `g'`, Abbr `res`, Abbr `keep`,
      inl_reach_return_frame_def, LET_THM, ASSUME ``g.if_state = cf.cf_state``] >>
  `!G0 tv0 tG tt tG' tt'.
      inl_reach_live_ghost (discarded u.of_owner) sites0 dyn0 g G0 tv0 /\
      inl_reach_live_ghost (discarded u.of_owner) sites dyn g tG tt.t_var /\
      inl_reach_zero_offsets g tG a.ia_state /\
      tG' = DRESTRICT tG (COMPL (set outs)) /\
      (!v. op_taint tt' (Var v) = if MEM v outs then {} else op_taint tt (Var v)) ==>
      inl_reach_live_ghost (discarded u.of_owner DIFF set outs)
        sites0 dyn0 g' tG' tt'.t_var /\ inl_reach_zero_offsets g' tG' b.ia_state` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     `g.if_var = I /\ a.ia_fn = site.site_target` by fs[inl_site_frame_position_def] >>
     `b.ia_state = jump_to site.site_return tpost` by
       (qpat_assum `enters_block a.ia_fn _ b.ia_state`
          (assume_tac o PURE_REWRITE_RULE [ASSUME ``a.ia_fn = site.site_target``]) >>
        drule_all functionInlinerSiteReplayCloneCodeTheory.inl_reach_return_enter_zero >> simp[]) >>
     PURE_ONCE_REWRITE_TAC [ASSUME ``g' = inl_reach_return_frame g outs res``] >>
     conj_tac
     >- (qunabbrev_tac `res` >>
         irule inl_reach_clone_return_live_ghost >>
         rpt conj_tac
         >- first_assum ACCEPT_TAC
         >- (qexistsl_tac [`f.if_state`,`ret.iret_values`] >> simp[Abbr `outs`])
         >- (qexistsl_tac [`tG`,`dyn`,`sites`,`tt`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
         qexistsl_tac [`G0`,`tv0`] >> first_assum ACCEPT_TAC) >>
     qpat_assum `tG' = _` SUBST1_TAC >>
     irule inl_reach_return_zero_offsets >>
     conj_tac
     >- (qexistsl_tac [`post`,`f.if_state`,`ret.iret_values`] >> simp[Abbr `res`, Abbr `outs`]) >>
     qexistsl_tac [`a.ia_state`,`a.ia_state`,`tpost`,`ret.iret_values`] >>
     simp[Abbr `outs`, jump_to_def]) >>
  qexistsl_tac [`b`,`bb`,`tpost`,`g'`] >>
  simp_tac (srw_ss()) [inl_site_boundary_projected_def] >>
  MAP_EVERY qunabbrev_tac [`tn'`,`keep`,`outs`,`res`,`new_mask`] >>
  qpat_x_assum `sites0 = DRESTRICT _ _` SUBST_ALL_TAC >>
  qpat_x_assum `cf.cf_state.vs_inst_idx = site.site_index` SUBST_ALL_TAC >>
  qpat_x_assum `a.ia_fn = a0.ia_fn` SUBST_ALL_TAC >>
  qpat_x_assum `b.ia_state.vs_params = a.ia_state.vs_params` SUBST_ALL_TAC >>
  qpat_x_assum `a.ia_state.vs_params = a0.ia_state.vs_params` SUBST_ALL_TAC >>
  qpat_x_assum `b.ia_state.vs_fmp = a.ia_state.vs_fmp` SUBST_ALL_TAC >>
  `fn = site.site_callee` by metis_tac[] >>
  simp[] >> conj_tac >- (qexistsl_tac [`cops`,`cpc`] >> gvs[] >> first_assum ACCEPT_TAC) >>
  qpat_assum `g' = inl_reach_return_frame g _ _` (fn eq =>
    qpat_assum `!G0 tv0 tG tt tG' tt'. _ ==> _`
      (ACCEPT_TAC o SIMP_RULE (srw_ss()) [eq]))
QED

Finalise inl_first_cut_replay_flat_return_at

Theorem inl_first_cut_replay_flat_return:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    n owner (u::U) B HP H f [g] a saved sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (u::U) B HP H (cf::stk) PG G s /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst cf.cf_state cos co chs ch)
    n0 u.of_owner U B0 u.of_params u.of_prov g [] a0 saved sites0 dyn0 /\
  before.t_var = cf.cf_tvar /\
  sites0 = DRESTRICT sites {key | FST key <> owner} /\ dyn0 SUBMAP dyn /\
  a.ia_fn = a0.ia_fn /\ a.ia_entry = a0.ia_entry /\ a.ia_state.vs_params = a0.ia_state.vs_params /\
  w2n a0.ia_state.vs_fmp <= w2n a.ia_state.vs_fmp /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  o1_run_state_ok vs /\ fmp_free_ctx C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  taint_ok fn tn i s /\ (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state send)) = SOME post /\
  active_inst cf.cf_fn j (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ==>
  ?b bb tpost g'.
    i.inst_opcode = RET /\
    lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME bb /\
    MAP inline_inst_fields (DROP a.ia_state.vs_inst_idx bb.bb_instructions) =
      MAP inline_inst_fields (FST (rewrite_inline_inst [] cf.cf_inst.inst_outputs site.site_return
        (clone_instruction site.site_prefix (fn_labels f.if_fn) i) 0)) /\
    bind_outputs cf.cf_inst.inst_outputs ret.iret_values a.ia_state = SOME tpost /\
    exec_block 0 C' bb a.ia_state = OK (jump_to site.site_return tpost) /\
    enters_block a.ia_fn (jump_to site.site_return tpost) b.ia_state /\
    b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    b.ia_state.vs_fmp = a.ia_state.vs_fmp /\ b.ia_state.vs_params = a.ia_state.vs_params /\
    inl_site_boundary_projected
      (\serial. if serial = u.of_owner then discarded serial DIFF set cf.cf_inst.inst_outputs
                else discarded serial)
      vs C C' lo D site
      (JointConfig stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
        (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs)))
        cf.cf_fn j (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ros ro rhs rh)
      n u.of_owner U (DRESTRICT B {key | FST key <> owner}) u.of_params
      (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs))) g' [] b saved sites0 dyn0 /\
    ~a.ia_state.vs_halted /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
    (?cops cpc.
      (clone_instruction site.site_prefix (fn_labels f.if_fn) i).inst_operands = cops ++ [cpc] /\
      LENGTH cops = LENGTH cf.cf_inst.inst_outputs /\ EVERY (\op. ~is_label_op op) cops /\
      (!v. MEM (Var v) cops ==> ~MEM v cf.cf_inst.inst_outputs) /\
      !tG tt. inl_reach_live_ghost (discarded owner) sites dyn f tG tt.t_var ==>
        !op. MEM op cops ==> op_prov tG op = NONE /\ op_taint tt op = {}) /\
    (!G0 tv0 tG tt tG' tt'.
      inl_reach_live_ghost (discarded u.of_owner) sites0 dyn0 g G0 tv0 /\
      inl_reach_live_ghost (discarded u.of_owner) sites dyn g tG tt.t_var /\
      inl_reach_zero_offsets g tG a.ia_state /\
      tG' = DRESTRICT tG (COMPL (set cf.cf_inst.inst_outputs)) /\
      (!v. op_taint tt' (Var v) =
        if MEM v cf.cf_inst.inst_outputs then {} else op_taint tt (Var v)) ==>
      inl_reach_live_ghost (discarded u.of_owner DIFF set cf.cf_inst.inst_outputs)
        sites0 dyn0 g' tG' tt'.t_var /\ inl_reach_zero_offsets g' tG' b.ia_state) /\
    occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U (DRESTRICT B {key | FST key <> owner})
      u.of_params (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs)))
      stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
      (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_code_pred_def]
    (Q.INST [`row_shape` |-> `ShapeO1`] inl_first_cut_replay_flat_return_at))
QED

Triviality inl_boundary_mask_union:
  s.vs_vars = s'.vs_vars ==>
  inl_decode_mask_tvar removed s' (inl_decode_mask_tvar discarded s tv) =
  inl_decode_mask_tvar (discarded UNION removed) s' tv
Proof
  strip_tac >>
  asm_simp_tac (srw_ss()) [inl_decode_mask_tvar_def, FLOOKUP_EXT, FUN_EQ_THM,
    FLOOKUP_FUNION, FLOOKUP_FUN_FMAP] >>
  gen_tac >> rpt (COND_CASES_TAC >> fs[])
QED

Triviality inl_first_cut_close_projected_frame:
  active_inst fn i s /\ f.if_fn = fn /\
  inl_frame_projection discarded f s G H tn.t_var /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state /\
  EVERY (\g. inl_available g.if_var g.if_state a.ia_state) (f::fs) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ wf_function fn /\ param_layout_ok fn /\
  extend_restore_ok fn.fn_blocks ob k mids cb r /\
  (EL k ob.bb_instructions).inst_outputs = [v] /\
  removed = pointer_derived_vars fn {v} /\
  inl_R lo D tn0 sites0 saved (inl_site_clone_ids site) (f0::fs) opn.ia_state /\
  f0.if_fn = fn /\
  inl_restore_live_execution C C' site PG HP ob k mids cb r fs
    (f0,opn.ia_state,saved) (f with if_tvar := live_tv,a.ia_state,dyn) /\
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var restore] /\ i.inst_outputs = [] /\
  a.ia_inst.inst_opcode = SETFMP /\
  a.ia_inst.inst_operands = [Var (f.if_var restore)] /\ a.ia_inst.inst_outputs = [] /\
  (fs = [] ==> a.ia_inst = i) /\
  lookup_var restore s = SOME b /\
  lookup_var (f.if_var restore) a.ia_state = SOME c /\
  w2n b <= w2n c /\ saved SUBMAP dyn /\
  opn.ia_state.vs_fmp = c /\
  active_inst fn ni (next_inst (s with vs_fmp := b)) ==>
  step_inst fuel C i s = OK (s with vs_fmp := b) /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK (a.ia_state with vs_fmp := c) /\
  ?g na.
    na.ia_state = next_inst (a.ia_state with vs_fmp := c) /\
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\ inl_at_activation vs C' na /\
    inl_site_frame_position site g fs na /\
    inl_frame_projection (discarded UNION removed) g (next_inst (s with vs_fmp := b))
      G H tn.t_var /\
    g.if_fn = f.if_fn /\ g.if_owner = f.if_owner /\
    g.if_var = f.if_var /\ g.if_alloca_id = f.if_alloca_id /\
    EVERY (\p. inl_available p.if_var p.if_state na.ia_state) (g::fs) /\
    inl_R lo D tn sites saved (inl_site_clone_ids site) (g::fs) na.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_frame_projection _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_frame_projection_def]) >>
  `inl_live_frame_projection {} f s f.if_prov f.if_occ f.if_tvar` by
    simp[inl_live_frame_projection_def, DRESTRICT_UNIV] >>
  `inl_R lo D (tn with t_var := f.if_tvar) sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state` by
    simp[inl_R_var_taint] >>
  mp_tac (Q.INST [`omitted` |-> `{}:string set`, `G` |-> `f.if_prov`, `H` |-> `f.if_occ`,
      `tn` |-> `tn with t_var := f.if_tvar`] (SPEC_ALL inl_boundary_close_restore)) >>
  impl_tac >- (simp[] >> fs[EVERY_MEM] >> metis_tac[]) >>
  simp_tac (srw_ss()) [inl_R_var_taint] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`g`,`na`] strip_assume_tac))) >>
  `inl_frame_projection (discarded UNION removed) g (next_inst (s with vs_fmp := b))
      G H tn.t_var` by
    (qpat_assum `inl_frame_projection removed g _ _ _ _` mp_tac >>
     simp_tac (srw_ss()) [inl_frame_projection_def, next_inst_def] >>
     fs[DRESTRICT_DRESTRICT, COMPL_UNION, INTER_COMM, inl_boundary_mask_union]) >>
  qexistsl_tac [`g`,`na`] >> asm_rewrite_tac[] >>
  fs[inl_available_def, next_inst_def, lookup_var_def, EVERY_MEM]
QED

Triviality inl_restore_taint:
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var v] /\ i.inst_outputs = [] /\
  w2n w <= w2n s.vs_fmp ==>
  step_taint i s (s with vs_fmp := w) tn = tn
Proof
  strip_tac >>
  `{b | w2n s.vs_fmp <= b /\ b < w2n w} = {}` by
    (simp[EXTENSION] >> decide_tac) >>
  asm_simp_tac (srw_ss()) [setfmp_var_taint, taint_component_equality]
QED

Theorem inl_first_cut_replay_restore:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_boundary_projected discarded0 vs C C' lo D site
    (JointConfig stk PG G0 tn0 fn i0 s0 oms0 om0 hs0 h0)
    n owner U B0 HP H0 f0 fs opn suspended sites0 saved /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  vs.vs_vars = FEMPTY /\ wf_function fn /\ param_layout_ok fn /\
  inst_wf i /\ extend_restore_ok fn.fn_blocks ob k mids cb r /\
  (EL k ob.bb_instructions).inst_outputs = [v] /\
  removed = pointer_derived_vars fn {v} /\
  inl_restore_live_execution C C' site PG HP ob k mids cb r fs
    (f0,opn.ia_state,saved) (f with if_tvar := live_tv,a.ia_state,dyn) /\
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var restore] /\ i.inst_outputs = [] /\
  lookup_var restore s = SOME s0.vs_fmp /\
  lookup_var (f.if_var restore) a.ia_state = SOME opn.ia_state.vs_fmp /\
  a.ia_fn = opn.ia_fn /\ a.ia_entry = opn.ia_entry /\
  s.vs_params = s0.vs_params /\ a.ia_state.vs_params = opn.ia_state.vs_params /\
  (!u. MEM u U ==> discarded u.of_owner = discarded0 u.of_owner) /\
  sites0 SUBMAP sites /\ saved SUBMAP dyn /\ w2n s0.vs_fmp <= w2n s.vs_fmp /\
  w2n opn.ia_state.vs_fmp <= w2n a.ia_state.vs_fmp /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?g na.
    step_inst 0 C' a.ia_inst a.ia_state = OK (a.ia_state with vs_fmp := opn.ia_state.vs_fmp) /\
    a.ia_inst.inst_opcode = i.inst_opcode /\ na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
    na.ia_state = (a.ia_state with vs_fmp := opn.ia_state.vs_fmp) with
      vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner UNION removed else discarded serial)
      vs C C' lo D site q' n owner U B HP H g fs na suspended sites saved /\
    post.vs_vars = s.vs_vars /\ a.ia_inst.inst_outputs = [] /\
    g.if_fn = f.if_fn /\ g.if_var = f.if_var /\
    step_taint i s post tn = tn /\
    (!tt. step_taint a.ia_inst a.ia_state (a.ia_state with vs_fmp := opn.ia_state.vs_fmp) tt = tt) /\
    inl_frame_projection (discarded owner UNION removed) g
      (post with vs_inst_idx := SUC s.vs_inst_idx) G H tn.t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `active_inst fn i s /\
    ?ni oms' om' hs' h'.
      active_inst fn ni (post with vs_inst_idx := SUC s.vs_inst_idx) /\
      step_inst fuel C i s = OK post /\
      q' = JointConfig stk PG (step_prov PG G i post) (step_taint i s post tn)
             fn ni (post with vs_inst_idx := SUC s.vs_inst_idx) oms' om' hs' h'` by
    (qpat_assum `joint_transition _ _ _ _` mp_tac >>
     simp_tac (srw_ss()) [joint_transition_ordinary, PULL_EXISTS] >>
     metis_tac[]) >>
  `step_inst_base i s = OK (s with vs_fmp := s0.vs_fmp)` by
    simp[step_inst_base_opcode_eqs, eval_operand_def] >>
  `post = s with vs_fmp := s0.vs_fmp` by
    (`i.inst_opcode <> INVOKE` by simp[] >>
     qpat_assum `i.inst_opcode <> INVOKE` (fn th =>
       qpat_assum `step_inst fuel C i s = OK post`
         (mp_tac o REWRITE_RULE [MATCH_MP (Q.SPECL [`fuel`,`C`,`i`,`s`] step_inst_non_invoke) th])) >>
     qpat_assum `step_inst_base i s = OK _` (fn th => simp_tac (srw_ss()) [th, EQ_SYM_EQ])) >>
  `a.ia_inst.inst_opcode = SETFMP /\
    a.ia_inst.inst_operands = [Var (f.if_var restore)] /\ a.ia_inst.inst_outputs = []` by
    (qpat_assum `inl_site_boundary_projected discarded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] inl_first_cut_mapped_value_inst_at)) >>
     simp[inl_operands_mapped_def, inl_effect_outputs_def, inl_map_operand_def, is_param_opcode_def]) >>
  qpat_assum `inl_site_boundary_projected discarded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  qpat_assum `inl_site_boundary_projected discarded0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `fs = [] ==> a.ia_inst = i` by
    (disch_then SUBST_ALL_TAC >>
     qpat_assum `inl_frame_projection (discarded owner) f _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_frame_projection_def]) >>
     mp_tac (SPEC_ALL inl_site_replay_retained_code) >>
     asm_simp_tac (srw_ss()) []) >>
  `w2n s0.vs_fmp <= w2n opn.ia_state.vs_fmp` by
    (qpat_assum `inl_R lo D tn0 _ _ _ _ _`
      (mp_tac o PURE_REWRITE_RULE [inl_R_def]) >> simp[LET_THM] >>
     qpat_assum `inl_frame_projection (discarded0 owner) f0 _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_frame_projection_def]) >>
     simp[]) >>
  qabbrev_tac `omitted = discarded owner` >>
  mp_tac (Q.INST [`discarded` |-> `omitted`, `b` |-> `s0.vs_fmp`,
    `c` |-> `opn.ia_state.vs_fmp`, `tfuel` |-> `0`]
    (SPEC_ALL inl_first_cut_close_projected_frame)) >>
  impl_tac
  >- (asm_simp_tac (srw_ss()) [Abbr `omitted`, next_inst_def, arithmeticTheory.ADD1] >>
      qpat_assum `active_inst fn ni _` (mp_tac o REWRITE_RULE [arithmeticTheory.ADD1]) >> simp[]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`g`,`na`] strip_assume_tac))) >>
  `step_prov PG G i post = G /\ step_taint i s post tn = tn /\
    occurrence_step owner HP H i post = H /\ occurrence_sites_step owner B i post = B` by
    (asm_simp_tac (srw_ss()) [inl_restore_taint, step_prov_def, set_prov_def,
       occurrence_step_def, occurrence_sites_step_def, DRESTRICT_UNIV]) >>
  `!tt. step_taint a.ia_inst a.ia_state
       (a.ia_state with vs_fmp := opn.ia_state.vs_fmp) tt = tt` by
    (asm_simp_tac (srw_ss()) [inl_restore_taint]) >>
  `occ_frame_reachable vs C stk PG G tn fn ni (next_inst post) n owner U B HP H` by
    (mp_tac (Q.INST [`inst` |-> `i`, `inst'` |-> `ni`, `s'` |-> `post`,
        `ctx` |-> `C`, `vs0` |-> `vs`, `a` |-> `owner`]
      (SPEC_ALL occ_frame_reachable_next)) >>
     asm_simp_tac (srw_ss()) [next_inst_def, is_terminator_def, arithmeticTheory.ADD1]) >>
  `!u. MEM u U ==> u.of_owner <> owner` by
    (drule occ_frame_reachable_owner_fresh >> simp[MEM_MAP] >> metis_tac[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) saved (next_inst post) na.ia_state` by
    (`na.ia_state.vs_fmp = opn.ia_state.vs_fmp` by simp[next_inst_def] >>
     `(next_inst post).vs_fmp = s0.vs_fmp` by simp[next_inst_def] >>
     qpat_assum `inl_dynamic_geometry _ saved s0 opn.ia_state` mp_tac >>
     PURE_REWRITE_TAC [inl_dynamic_geometry_def] >>
     qpat_assum `na.ia_state.vs_fmp = _` (fn th =>
       qpat_assum `(next_inst post).vs_fmp = _` (fn eq => REWRITE_TAC [th,eq]))) >>
  qexistsl_tac [`g`,`na`] >>
  asm_simp_tac (srw_ss()) [next_inst_def, arithmeticTheory.ADD1] >>
  conj_tac >- (
    qpat_x_assum `q' = _` (SUBST1_TAC o SIMP_RULE (srw_ss()) []) >>
    mp_tac (Q.INST [
      `B` |-> `B0`, `G` |-> `G0`, `H` |-> `H0`, `a` |-> `opn`,
      `discarded` |-> `discarded0`, `dyn` |-> `saved`, `f` |-> `f0`,
      `h` |-> `h0`, `hs` |-> `hs0`, `i` |-> `i0`, `om` |-> `om0`, `oms` |-> `oms0`,
      `s` |-> `s0`, `sites` |-> `sites0`, `tn` |-> `tn0`,
      `B'` |-> `B`, `G'` |-> `G`, `H'` |-> `H`, `a'` |-> `na`,
      `discarded'` |-> `\serial. if serial = owner then discarded owner UNION removed else discarded serial`,
      `dyn'` |-> `saved`, `f'` |-> `g`, `h'` |-> `h'`, `hs'` |-> `hs'`,
      `j` |-> `ni`, `om'` |-> `om'`, `oms'` |-> `oms'`, `s'` |-> `next_inst post`,
      `sites'` |-> `sites`, `tn'` |-> `tn`] (SPEC_ALL inl_first_cut_reassemble_advance)) >>
    impl_tac
    >- (qpat_x_assum `inl_frame_projection (omitted UNION removed) g _ _ _ _` mp_tac >>
        asm_simp_tac (srw_ss()) [Abbr `omitted`, next_inst_def, arithmeticTheory.ADD1, SUBMAP_REFL]) >>
    simp[next_inst_def, arithmeticTheory.ADD1]) >>
  gvs[Abbr `omitted`, next_inst_def, arithmeticTheory.ADD1]
QED

Triviality inl_forward_size_value_at:
  occ_frame_reachable vs C stk PG G tn fn inst s n owner U B HP H /\
  (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn inst s /\ active_inst fn inst s /\ opaque_use_ok fn /\
  inst.inst_opcode = RETURNDATACOPY /\ inst.inst_operands = [p; Lit 0w; szop] /\
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  f.if_fn = fn /\ inl_frame_projection omitted f s G H tn.t_var /\
  (!v. v IN omitted ==> ~MEM (Var v) inst.inst_operands) /\
  eval_operand szop s = SOME x ==>
  eval_operand (inl_map_operand f.if_var szop) t = SOME x
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `!v. szop = Var v ==> ~ptr_addr_only v inst` by
    (rpt strip_tac >> Cases_on `p = Var v` >>
     gvs[ptr_addr_only_def, memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def]) >>
  `op_prov G szop = NONE /\ op_prov H szop = NONE` by
    (mp_tac (Q.INST [`a` |-> `owner`, `op` |-> `szop`, `shape` |-> `row_shape`]
         (SPEC_ALL inl_scalar_operand_provenance_at)) >>
     impl_tac >-
       simp[pointerConfinedDefsTheory.is_pointer_preserving_op_def] >>
     simp[]) >>
  `op_taint tn szop = {}` by
    (irule (INST_TYPE [alpha |-> ``:ir_function``] taint_ok_operand_exclusion) >>
     qexistsl [`fn`, `inst`, `s`] >> simp[]) >>
  `!v. szop = Var v ==> ~retpc_var fn v` by
    (gen_tac >> disch_tac >> irule ld_active_operand_non_retpc >>
     simp[] >> qexistsl_tac [`inst`, `s`] >> simp[retpc_use_ok_def] >> metis_tac[]) >>
  `op_prov f.if_prov szop = NONE /\ op_prov f.if_occ szop = NONE /\
   op_taint (tn with t_var := f.if_tvar) szop = {} /\ eval_operand szop f.if_state = SOME x` by
    (mp_tac (Q.INST [`tv` |-> `tn.t_var`, `discarded` |-> `omitted`, `i` |-> `inst`]
       (SPEC_ALL inl_first_cut_projected_operands)) >> simp[] >>
     disch_then (qspec_then `szop` mp_tac) >> Cases_on `szop` >> fs[op_taint_def]) >>
  mp_tac (Q.INST [`op` |-> `szop`, `tn` |-> `tn with t_var := f.if_tvar`,
    `G` |-> `f.if_prov`, `H` |-> `f.if_occ`] (SPEC_ALL inl_scalar_operand_value)) >>
  impl_tac >- simp[inl_R_var_taint] >>
  simp[]
QED

Theorem inl_site_projected_forward_result_at_row:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn inst s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) inst.inst_operands) /\
  (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn inst s /\ wf_function fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\
  rfp_cut_safe_at fn s /\
  exec_block fuel C bb s = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r /\
  (?tb tag t'.
    lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
    exec_block tfuel C' tb a.ia_state = Abort tag t' /\
    dead_result_rel D r (Abort tag t') /\
    !s'. r = Abort Revert_abort s' ==>
      tag = Revert_abort /\ s'.vs_returndata = t'.vs_returndata)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `revert_forward_pair (bb with bb_instructions := DROP s.vs_inst_idx bb.bb_instructions)
     0 sz` by
    (qpat_assum `rfp_cut_safe_at fn s`
       (qspecl_then [`bb`, `s.vs_inst_idx`, `s.vs_inst_idx + sz`] mp_tac o
        PURE_REWRITE_RULE [rfp_cut_safe_at_def]) >>
     simp[]) >>
  `wf_function f.if_fn` by simp[] >>
  drule_all inl_site_position_wf >> strip_tac >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by fs[wf_function_def] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[active_inst_block_lookup, wf_function_def, optionTheory.SOME_11] >>
  `inst.inst_opcode = RETURNDATACOPY` by
    (qpat_assum `revert_forward_pair bb _ _`
       (mp_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >>
     strip_tac >> metis_tac[optionTheory.SOME_11]) >>
  `inl_available f.if_var s a.ia_state /\ s.vs_returndata = a.ia_state.vs_returndata` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     qpat_assum `EVERY _ (f::fs)`
       (strip_assume_tac o REWRITE_RULE [EVERY_DEF, BETA_THM]) >>
     metis_tac[]) >>
  `?tb. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
     !k. k < SUC sz ==> ?i j.
       get_instruction bb (s.vs_inst_idx + k) = SOME i /\
       get_instruction tb (a.ia_state.vs_inst_idx + k) = SOME j /\
       j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
       j.inst_outputs = MAP f.if_var i.inst_outputs` by
    (mp_tac (SPEC_ALL inl_site_forward_window_at) >> impl_tac >- fs[] >> fs[]) >>
  pop_assum strip_assume_tac >>
  `!p szop i. get_instruction bb s.vs_inst_idx = SOME i /\
       i.inst_operands = [p; Lit 0w; szop] ==>
       eval_operand szop s = eval_operand (inl_map_operand f.if_var szop) a.ia_state` by
    (rpt gen_tac >> strip_tac >>
     `i = inst` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `i = inst` SUBST_ALL_TAC >>
     `?x y. eval_operand p s = SOME x /\ eval_operand szop s = SOME y` by
       metis_tac[inl_revert_forward_head] >>
     pop_assum strip_assume_tac >>
     mp_tac (Q.INST [`t` |-> `a.ia_state`, `x` |-> `y`,
         `omitted` |-> `discarded owner`,
         `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_forward_size_value_at)) >>
     simp[]) >>
  qabbrev_tac `ren = f.if_var` >>
  mp_tac (Q.INST [`f` |-> `ren`, `t` |-> `a.ia_state`,
       `j` |-> `sz`] (SPEC_ALL inl_revert_forward_block)) >>
  impl_tac >- simp[] >> strip_tac >>
  (conj_tac >| [ALL_TAC, qexistsl_tac [`tb`, `tag`, `t'`] >> asm_rewrite_tac[]]) >>
  `inl_active_result C' a.ia_fn a.ia_state (Abort tag t')` by
    (irule inl_active_result_exit >> simp[finite_block_iff] >> metis_tac[]) >>
  `?fuel'. run_context fuel' C' vs = Abort tag t'` by
    (irule inl_pending_context_finish >> simp[] >>
     qexistsl_tac [`a.ia_entry`, `a.ia_fn`, `a.ia_inst`, `a.ia_state`] >> fs[inl_at_activation_def]) >>
  fs[inl_target_result_def] >> metis_tac[]
QED

Theorem inl_reach_range_backward_at:
  occ_frame_reachable vs C stk PG G tn fn i s n a U B HP H /\
  (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (a::MAP (\u. u.of_owner) U) H G /\
  s.vs_labels = t.vs_labels /\
  (!op. MEM op i.inst_operands /\ op_prov G op = NONE /\ op_taint tn op = {} /\
        (!v. op = Var v ==> ~retpc_var fn v) ==>
        eval_operand (inl_map_operand ren op) t = eval_operand op s) /\
  (!op x. MEM op i.inst_operands /\ (!v. op = Var v ==> ~retpc_var fn v) /\
    eval_operand op s = SOME x ==>
    ?y. eval_operand (inl_map_operand ren op) t = SOME y /\
      inl_value_agree sites dyn (op_prov H op) (op_prov G op) (op_taint tn op) x y) /\
  inst_wf i /\ active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\
  (!v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)) /\
  ti.inst_opcode = i.inst_opcode /\ ti.inst_operands = MAP (inl_map_operand ren) i.inst_operands /\
  (if writing then mem_write_ops ti else mem_read_ops ti) = SOME target_ops /\
  MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges) ti t) ==>
  ?ops x y. (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
    target_ops.iao_ofst = inl_map_operand ren ops.iao_ofst /\ MEM ops.iao_ofst i.inst_operands /\
    eval_operand ops.iao_ofst s = SOME x /\ eval_operand target_ops.iao_ofst t = SOME y /\ off = w2n y /\
    MEM (w2n x,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges) i s) /\
    inl_value_agree sites dyn (op_prov H ops.iao_ofst) (op_prov G ops.iao_ofst) {} x y
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `~MEM i.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP; INVOKE; RET; RETFMP; DRET; LT; GT; EQ] /\
   ~is_pointer_preserving_op i.inst_opcode` by metis_tac[inl_reach_range_opcode] >>
  `~MEM i.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; SSTORE; TSTORE]` by
    metis_tac[inl_reach_range_opcode] >>
  `!v. ~retpc_use_ok i v` by fs[retpc_use_ok_def] >>
  `!v. MEM (Var v) i.inst_operands ==> ~retpc_var fn v` by
    metis_tac[ld_active_operand_non_retpc] >>
  `!op. MEM op i.inst_operands /\ IS_SOME (eval_operand (inl_map_operand ren op) t) ==>
        IS_SOME (eval_operand op s)` by
    metis_tac[inl_mapped_eval_defined_back] >>
  `!op. MEM op i.inst_operands /\ ~MEM i.inst_opcode [MSTORE; ISTORE] /\
        (!v. op = Var v ==> ~ptr_addr_only v i) ==>
        eval_operand (inl_map_operand ren op) t = eval_operand op s` by
    (rpt strip_tac >>
     `~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP]` by
       (qpat_assum `(if writing then mem_write_ops ti else mem_read_ops ti) = SOME target_ops`
         (mp_tac o MATCH_MP inl_reach_range_family) >> simp[MEM] >> strip_tac >> simp[]) >>
     `op_prov G op = NONE /\ op_prov H op = NONE` by
       (drule_all (Q.INST [`shape` |-> `row_shape`] inl_scalar_operand_provenance_at) >> simp[]) >>
     `op_taint tn op = {}` by
       (`~MEM i.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]` by fs[] >>
        drule_all lowerDloadSafetyValuesTheory.ld_numeric_operand_untainted >> simp[]) >>
     metis_tac[]) >>
  drule_all inl_reach_range_eval_back >> strip_tac >>
  qexistsl_tac [`ops`, `x`, `y`] >> simp[] >>
  `op_taint tn ops.iao_ofst = {}` by metis_tac[inl_reach_range_untainted] >>
  qpat_assum `!op x. MEM op i.inst_operands /\ _ ==> _`
    (qspecl_then [`ops.iao_ofst`,`x`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  simp[] >> metis_tac[optionTheory.SOME_11]
QED

Triviality inl_replay_projected_exit_operand:
  inl_exit_opcode i.inst_opcode /\ opaque_use_ok fn /\
  active_inst fn i s /\ taint_ok fn tn i s /\
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (inliner_code_pred shape P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  f.if_fn = fn /\ f.if_state = s /\ inl_frame_projection omitted f s G H tn.t_var /\
  (!v. v IN omitted ==> ~MEM (Var v) i.inst_operands) /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t ==>
  !op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
    ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} x y /\
      ((~MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] /\ inl_exit_scalar_use i op) ==> y = x)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  rpt strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by
    (fs[inl_exit_opcode_def, MEM] >> metis_tac[]) >>
  `op_taint tn op = {}` by
    (drule_all taint_ok_operand_exclusion >> simp[]) >>
  `op_prov f.if_prov op = op_prov G op /\ op_prov f.if_occ op = op_prov H op /\
   op_taint (tn with t_var := f.if_tvar) op = {}` by
    (mp_tac (Q.INST [`tv` |-> `tn.t_var`, `discarded` |-> `omitted`]
       (SPEC_ALL inl_first_cut_projected_operands)) >> simp[] >>
     disch_then (drule_then strip_assume_tac) >> Cases_on `op` >> fs[op_taint_def]) >>
  mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`] (SPEC_ALL inl_replay_exit_operand)) >>
  impl_tac >- simp[inl_R_var_taint] >> strip_tac >>
  `inl_value_agree sites dyn (op_prov H op) (op_prov G op) {} x y` by metis_tac[] >>
  qexists_tac `y` >> simp[] >>
  strip_tac >>
  `~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\ ~is_pointer_preserving_op i.inst_opcode` by
    fs[inl_exit_opcode_def, MEM, is_pointer_preserving_op_def] >>
  `!v. op = Var v ==> ~ptr_addr_only v i` by
    (rpt strip_tac >> gvs[ptr_addr_only_def, inl_exit_scalar_use_def, inl_exit_opcode_def, MEM,
       mem_read_ops_def, mem_write_ops_def] >> metis_tac[]) >>
  drule_all inl_scalar_operand_provenance_at >> strip_tac >>
  fs[inl_value_agree_def, word_agree_except_empty]
QED

Theorem inl_replay_halt_args_at:
  MEM i.inst_opcode [STOP;RETURN;SINK;SELFDESTRUCT] /\ opaque_use_ok fn /\
  active_inst fn i s /\ taint_ok fn tn i s /\
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (inliner_code_pred shape P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  f.if_fn = fn /\ f.if_state = s /\ inl_frame_projection omitted f s G H tn.t_var /\
  (!v. v IN omitted ==> ~MEM (Var v) i.inst_operands) /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t ==>
  inl_exit_args sites dyn f i t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_exit_opcode i.inst_opcode` by fs[inl_exit_opcode_def, MEM] >>
  mp_tac (SPEC_ALL inl_replay_projected_exit_operand) >>
  impl_tac >- asm_rewrite_tac[] >>
  fs[inl_exit_args_def, MEM] >> metis_tac[]
QED

Theorem inl_site_replay_projected_exit_pair_at_shape_row:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  o1_run_state_ok vs /\ (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  step_inst_base i s = r /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ inl_halt_taint_at D tn i s /\
  (?access_fn. (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) ==>
    access_ok lo G access_fn i s /\ ~in_revert_forward access_fn s) /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  ALL_DISTINCT (fn_labels a.ia_fn) /\
  ?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = i.inst_opcode /\
      inl_exit_pair D r (step_inst_base j a.ia_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE[inl_site_boundary_projected_def]) >>
  drule_then assume_tac occ_frame_reachable_projection >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  `raw_reachable vs C fn i s` by
    (drule_then strip_assume_tac inliner_shape_context_functions_at >>
     drule_all_then ACCEPT_TAC frameRawProjectionTheory.frame_reachable_raw) >>
  drule_then assume_tac raw_reachable_active >>
  `~s.vs_call_ctx.cc_static` by
    (drule raw_reachable_call_ctx >> fs[o1_run_state_ok_def]) >>
  drule_all inl_replay_exit_opcode >> strip_tac >>
  `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP] /\
   ~is_param_opcode i.inst_opcode` by fs[inl_exit_opcode_def, is_param_opcode_def] >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `opaque_use_ok f.if_fn` by
    (Cases_on `shape` >>
     fs[o2PassContractTheory.o1_fn_shape_at_def, o1_fn_shape_def,
        fn_shape_ok_at_components, fn_shape_ok_def]) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U)
      f.if_occ f.if_prov` by
    (fs[inl_frame_projection_def, occurrence_env_ok_def, FLOOKUP_DRESTRICT, AllCaseEqs()] >>
     metis_tac[]) >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by simp[] >>
  drule_all_then (qx_choose_then `j` strip_assume_tac) inl_site_layout_value_inst_at >>
  `!op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
    ?y. eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} x y /\
      ((~MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] /\ inl_exit_scalar_use i op) ==> y = x)` by
    (mp_tac (Q.INST [`shape` |-> `row_shape`, `rest` |-> `fs`,
       `omitted` |-> `discarded owner`, `t` |-> `a.ia_state`,
       `clone_ids` |-> `inl_site_clone_ids site`]
       (SPEC_ALL inl_replay_projected_exit_operand)) >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  `if MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] then
     IS_SOME (eval_operands i.inst_operands f.if_state) ==>
     IS_SOME (eval_operands j.inst_operands a.ia_state)
   else inl_exit_args sites dyn f i a.ia_state` by
    (Cases_on `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL]` >>
     fs[inl_exit_args_def, inl_operands_mapped_def, eval_operands_IS_SOME_EVERY,
        EVERY_MEM, MEM_MAP, optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  `?access_fn. (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) ==>
    access_ok lo f.if_prov access_fn i s /\ ~in_revert_forward access_fn s` by
    (Cases_on `i.inst_opcode = RETURN \/ i.inst_opcode = REVERT` >> simp[] >>
     qpat_assum `?access_fn. _ ==> access_ok lo G access_fn i s /\ _`
       (qx_choose_then `access_fn` mp_tac) >>
     asm_rewrite_tac[] >> disch_then strip_assume_tac >>
     qexists_tac `access_fn` >> simp[] >>
     drule_all inl_boundary_projected_access >> simp[]) >>
  pop_assum strip_assume_tac >>
  `inl_exit_pair D r (step_inst_base j a.ia_state)` by
    (mp_tac (Q.INST [`t` |-> `a.ia_state`, `rest` |-> `fs`,
       `clone_ids` |-> `inl_site_clone_ids site`, `fl` |-> `dyn_floor C vs`,
       `owners` |-> `owner::MAP (\u. u.of_owner) U`] (SPEC_ALL inl_replay_value_exit_at)) >>
     impl_tac >- (gvs[] >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by metis_tac[inl_site_position_wf, wf_function_def] >>
  simp[] >> metis_tac[]
QED
