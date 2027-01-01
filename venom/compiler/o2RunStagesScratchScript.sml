(*
 * Scratch statements of the O2 per-pass run stages before FmpLowering,
 * one per pass, each over the row index j of its input, and the
 * per-position family they compose to.  Every Theorem whose proof is
 * `cheat` is a statement only, not a result.
 *
 * A stage is the same-state simulation of one pass at the O2 shape, with
 * the source invariant over the O2 pointer row carried from the pass's
 * input context C to its output C', and the entry events of C' extending
 * those of C.  The stale-pointer slot is named and empty.
 *
 * Suppliers of the antecedents every stage shares:
 * - ctx_pass_stage: the schedule's chain (the consumer's antecedent);
 * - o1_ctx_shape_at ShapeO2 C and EVERY (o2_fn_row_djmp_inv j): the
 *   walk's shape and row family at j (the consumer's antecedents);
 * - dead_wf D, o1_run_state_ok vs: the top's antecedents;
 * - src_inv_of F o2_ptr_ok D C vs: the previous stage's output, with the
 *   callee-entry-taint boolean at F at every row.
 * The row at the output is not a stage's conclusion: the walk gives the
 * row at every position (the consumer's antecedent).
 * Owed, each an admitted text here: lowered_window_single_def and
 * m2v_window_single_def, the single-definition hypothesis of MakeSSA's
 * restore carry at rows 1 and 9.
 *)
Theory o2RunStagesScratch
Ancestors
  o2RestoreTypedChildScopeScratch[qualified,ignore_grammar]
  o2RunContextLiftScratch o2WholeContextSimScratch ctxLookupAgreeHelpers
  pointerClosureInclusionScratch ricfRootsJointTrial ricfRootsStageTrial
  affineFoldingWfSsa gasEventsBlockLockstep memLocDefs o1ContractMakeSsaPtrOk o2CodeRowsScratch o2RowPreFmp pointerClosure pointerConfinedDefs venomPassDispatcher
  unitShapeDefs
  phiOrigins phiDefs o2LatePhiElim
  phiCopyRegion
  makeSsaRestoreCarryScratch[qualified] scfgRestoreWideScratch[qualified]
  finite_map pred_set sccpSound venomState dfAnalyzeDefs venomWfProps
  sccpConvergence tailMergeStep venomInstProofs1 rich_list
  o2LateSccp o2FmpHandoffDynRoots frameCfgBoundary cfgAnalysisProps
  o2DallocaRootIsolationDefs
  o2FnRowCheck o2PtrRow o2PassContract o1PassContract o2MiddleStretchDefs
  loadElimSites ctxLookupAgree fcgDefs o2FmpLoweringHandoffDefs
  o2DseStale o2DataLabelRefs makeSsaCurrentPlacementDefs ptrDiscipline
  calleeEntryTaintDrop frameExecutionHistory decodeStopReach
  ptrSafeRun reachableFnSim contextCodegenRel contextCodegenRelProps venomExecProofs
  stepWriteFootprintBase venomInstProofs
  mem2varDefs o2ScfgDjumpInvariantDefs venomPassSchedule venomExecSemantics
  functionInlinerRestoreContract functionInlinerContract functionInlinerDefs
  o2FunctionInlinerContract venomPipelineRunner simplifyCfgStaticInterface
  cfgTransform compileUnit gasEvents irSupply o1PassLift passSimulationDefs
  o2StaleRunCarry o2PtrRunDriver o2RunAssignElimCarry makeSsaCurrentLockstep
  o1FrameLockstep o2PassDataRefs sccpCorrectnessProofs o2DsePair basePtrDefs
  functionInlinerSiteInv taintAgreeReadWindow invokeCopyFwdCommonDefs
  dfgDefs cfgDefs venomInst list midAc49Context option
  o2RowMem2Var[qualified] venomFnScheduleRunner[qualified] o2WalkRtaCfg[qualified] rtaCorrectness[qualified]
  stateFrame stateEquiv unitTransformDefs frameRawProjection dftGasInvOracleFrame
  loadElimMemoryRel loadElimPaddedNoncall loadElimPaddedCalls loadElimPaddedSimHelpers
  o2PtrInPlaceScratch o1ContractLowerDloadTaint[qualified]
  o2AssignElimCopyRun[qualified] o1ContractSue[qualified]
  sccpDefs sccpProofsBase o2Keep2Step[qualified] o2Keep2Access[qualified]
  contextActiveInstProps venomFnInstsProofs venomWf
  o2SccpPtr functionInlinerSitePtr o2ScfgDjumpSccpRow o1CtxShapeProps
  passSharedSubst[qualified] sccpWeakSsa o1ContractSimplifyCfgSrcFrame[qualified] contextRawReachable[qualified]
  affineFoldingProofs affineFoldingCorrectness affineFoldingBoundary
  affineFoldingDefs ssaBoundaryState ssaAvailablePred passSimulationProps
  o1ContractMakeSsaPresort o1ContractMakeSsaPtr o1ContractMakeSsaSrc
  o1ContractMakeSsaTaint o1MakeSsaStageFrame o1MakeSsaParams makeSsaOrderCtx
  gasFocusMakeSsaPresortContext gasFocusMakeSsaOrder o2CodeRowsScratch
  firstRepeatMakeSsaRetained o2WalkMakeSsa o1LowerDloadClosure firstRepeatTargetScope
  o2RemoveUnusedKeepOrder o2RemoveUnusedKeepShape o2RunRemoveUnusedKeep
  o2RunRemoveUnusedDrop[qualified]
  removeUnusedProofs removeUnusedDefs makeSsaOrderDecodeWindow passSharedProps passSharedDefs
  algebraicOptSupplyProofs venomExecProps venomFnInstsProofs lowerDloadPtrStatic
  lowerDloadConfiguredOrigins[qualified] o1ContractLowerDload[qualified]
  o2WalkLabelPositions[qualified] o2PositionAlignmentScratch o2UnitShapeDefs
  o2ScfgDjumpSccp o2ScfgDjumpSccpO2Shape o2ScfgDjumpSccpShape indexedLists
  o2WalkDseRound deadStoreElimDefs deadStoreElimRefDefs deadStoreElimStructure
  deadStoreElimFmpSteps passTransform
  o2M2vStageTermsScratch[qualified] o2DseSkeletonGenScratch[qualified]
  o2Mem2VarPtrKeepScratch[qualified] mem2varCorrectness[qualified]
  mem2varBlockSimHelpers[qualified]
  o2RunGasPrefixScratch o2ConcretizeCutScratch o1SafeUpto
  o2ContractPhiElimination[qualified] phiTransform[qualified]
  phiElimCorrectness[qualified] phiSsa[qualified]
  venomWeakSsaDefs[qualified] o2RowPreFmp[qualified]
  unitMemInv[qualified]
  o2WalkPhi[qualified]
  pointerClosure[qualified] pointerConfinedDefs[qualified] pointerConfinedProps[qualified]
  o2LoadElimValueOriginScratch o2RestoreInterfaceScratch pointerConfinedDefs pointerConfinedProps
  functionInlinerRestoreDiscipline[qualified] venomInstructionPositionProps allocaRemapSSA
  phiOrigins[qualified] o2LatePhiElim[qualified] makeSsaOrderDecodeWindow[qualified]
  concretizeLayoutBlockPairing[qualified] simplifyCfgStruct[qualified]
  o2AlgebraicAlignmentScratch[qualified]
  o2ScfgVisitRunScratch[qualified] o2ScfgVisitLegsScratch[qualified]
  o2WalkSimplifyCfg[qualified]
Libs o2RunGasPrefixLib o2RunStageTermsLib

open o2RunGasPrefixLib o2RunStageTermsLib

(* Static and non-static entries alike. *)
val any_static = ``o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
                   code_layout_valid vs``;

(* The lift with the target fuel existential per function and per run. *)
Theorem run_context_lift_general_exists:
  ^(lift_hyps ``?fuel'. ^(res_rel ``run_blocks fuel C' fn s``
                                  ``run_blocks fuel' C' fn' s``)``) ==>
  ?fuel'. dead_result_rel D (run_context fuel C vs) (run_context fuel' C' vs)
Proof
  cheat
QED

Theorem run_context_lift_same_fuel:
  (!fuel. terminates (run_context fuel C vs) ==>
    ^(lift_hyps (res_rel ``run_blocks fuel C' fn s`` ``run_blocks fuel C' fn' s``))) ==>
  ctx_sim_fuel I D C C' vs vs
Proof
  SIMP_TAC bool_ss [ctx_sim_fuel_def, combinTheory.I_THM] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  mp_tac (Q.INST [`fm` |-> `I`] run_context_lift_general) >>
  SIMP_TAC bool_ss [lift_fuel_I, combinTheory.I_THM] >>
  impl_tac >- ASM_REWRITE_TAC [arithmeticTheory.LESS_EQ_REFL] >>
  simp[]
QED

Theorem run_context_lift_some_fuel:
  (!fuel. terminates (run_context fuel C vs) ==>
    ^(lift_hyps ``?fuel'. ^(res_rel ``run_blocks fuel C' fn s``
                                  ``run_blocks fuel' C' fn' s``)``)) ==>
  ctx_sim D C C' vs vs
Proof
  REWRITE_TAC [ctx_sim_def] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  mp_tac run_context_lift_general_exists >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Theorem le_run_lift_setup_nonstatic:
  EVERY wf_function C.ctx_functions /\ o1_run_state_ok vs /\
  frame_reachable_while F (\G tn fn inst u. T) vs C stk PG G tn caller call s /\
  setup_callee callee args s = SOME cs ==> ~cs.vs_call_ctx.cc_static
Proof
  strip_tac >>
  `raw_reachable vs C caller call s` by
    metis_tac[frame_reachable_while_unrestricted, frameRawProjectionTheory.frame_reachable_raw] >>
  metis_tac[raw_reachable_call_ctx, inv_setup_callee_call_ctx, o1_run_state_ok_def]
QED

fun le_lift_instance t =
  subst [``Q:venom_state -> venom_state -> bool`` |-> ``padded_exec_equiv UNIV``,
         ``E:ir_function -> venom_state -> bool`` |->
           ``\fn s. ~s.vs_call_ctx.cc_static /\ le_sites_ok C' fn s``] t;

Triviality padded_lift_terminal:
  terminates r /\ (!s. r <> OK s) /\
  lift_result R (padded_exec_equiv H) (padded_exec_equiv J) r r' ==>
  ^(le_lift_instance (res_rel ``r:exec_result`` ``r':exec_result``))
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[lift_result_def, terminates_def, padded_exec_equiv_def] >> metis_tac[]
QED

Triviality le_padded_frame_run:
  le_padded_control {} s t /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  terminates (frame_run fuel C fn s) ==>
  lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
    (frame_run fuel C fn s) (frame_run fuel C fn t)
Proof
  strip_tac >>
  `t.vs_current_bb = s.vs_current_bb` by fs[le_padded_control_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- fs[frame_run_def, terminates_def] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) bb.bb_instructions` by
    (fs[EVERY_MEM] >> metis_tac[fragExecTheory.lookup_block_fn_insts]) >>
  mp_tac (Q.SPECL [`fuel`, `C`, `bb`, `s`, `t`]
    (cj 2 le_padded_same_program_mutual)) >>
  impl_tac >- asm_rewrite_tac[] >>
  Cases_on `exec_block fuel C bb s` >>
  Cases_on `exec_block fuel C bb t` >>
  fs[frame_run_def, block_run_def, lift_result_def, terminates_def] >>
  strip_tac >> rename1 `le_padded_control {} u u'` >>
  `u.vs_halted = u'.vs_halted` by
    fs[le_padded_control_def, padded_exec_equiv_def, execution_frame_def,
       venomStateTheory.venom_state_component_equality] >>
  Cases_on `u'.vs_halted`
  >- fs[lift_result_def, le_padded_control_def] >>
  fs[] >>
  mp_tac (Q.INST [`s` |-> `u`, `t` |-> `u'`] le_padded_run_blocks) >>
  Cases_on `run_blocks fuel C fn u` >> gvs[]
QED

(* Conditional same-fuel simulation. The function pair and site
   hypotheses are the two pass-specific suppliers. *)
Theorem le_run_sim_from_lift:
  LIST_REL (\fn fn'.
      fn'.fn_name = fn.fn_name /\ fn_entry_label fn' = fn_entry_label fn /\
      !s fuel. ~s.vs_call_ctx.cc_static /\ le_sites_ok C' fn s /\
               fn_entry_state fn s /\ terminates (run_blocks fuel C' fn s) ==>
        ?H. lift_result (le_padded_control H) (padded_exec_equiv H)
               (padded_exec_equiv UNIV)
               (run_blocks fuel C' fn s) (run_blocks fuel C' fn' s))
    C.ctx_functions C'.ctx_functions /\
  (!name fn lbl.
     C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl ==>
     le_sites_ok C' fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl;
                                  vs_inst_idx := 0|>)) /\
  (!stk PG G tn caller inv s nm ops callee args cs.
     frame_reachable_while F (\G tn fn inst u. T) vs C stk PG G tn caller inv s /\
     active_inst caller inv s /\ inv.inst_opcode = INVOKE /\
     decode_invoke inv = SOME (nm, ops) /\
     lookup_function nm C.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs ==>
     le_sites_ok C' callee cs) /\
  EVERY wf_function C.ctx_functions /\ o1_run_state_ok vs /\
  (!fn. MEM fn C.ctx_functions \/ MEM fn C'.ctx_functions ==>
        EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn)) /\
  C'.ctx_entry = C.ctx_entry /\
  (!fuel v t. run_context fuel C vs <> IntRet v t) /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted ==>
  ctx_sim_fuel I D C C' vs vs
Proof
  strip_tac >>
  mp_tac (INST [``Q:venom_state -> venom_state -> bool`` |-> ``padded_exec_equiv UNIV``,
                ``E:ir_function -> venom_state -> bool`` |->
                  ``\fn s. ~s.vs_call_ctx.cc_static /\ le_sites_ok C' fn s``]
               (Q.INST [`retaint` |-> `F`] run_context_lift_same_fuel)) >>
  impl_tac
  >- (rpt gen_tac >> strip_tac >> BETA_TAC >>
      ASM_REWRITE_TAC [] >> rpt conj_tac
      >- (irule LIST_REL_mono >> goal_assum (drule_at Any) >>
          RULE_ASSUM_TAC BETA_RULE >> BETA_TAC >> rpt strip_tac >> ASM_REWRITE_TAC [] >>
          irule padded_lift_terminal >>
          simp[run_blocks_not_OK] >> metis_tac[])
      >- (rpt strip_tac >> fs[o1_run_state_ok_def] >> metis_tac[])
      >- metis_tac[le_run_lift_setup_nonstatic]
      >- (rpt strip_tac >>
          `le_padded_control {} t t'` by
            fs[le_padded_control_def, padded_exec_equiv_def, venomStateTheory.lookup_var_def] >>
          irule padded_lift_terminal >>
          simp[frame_run_not_ok] >>
          qexistsl_tac [`{}`, `{}`, `le_padded_control {}`] >>
          irule le_padded_frame_run >> simp[EVERY_MEM] >>
          qpat_x_assum `!fn. MEM fn _ \/ MEM fn _ ==> _` mp_tac >>
          simp[EVERY_MEM] >> metis_tac[])
      >- simp[padded_exec_equiv_def, venomStateTheory.read_memory_def]
      >- metis_tac[padded_exec_equiv_setup_callee]
      >- (rpt strip_tac >>
          `padded_exec_equiv UNIV (merge_callee_state t e)
                                  (merge_callee_state t' e')` by
            metis_tac[padded_exec_equiv_merge_callee] >>
          `padded_exec_equiv UNIV (adopt_return_fmp ret (merge_callee_state t e))
                                  (adopt_return_fmp ret (merge_callee_state t' e'))` by
            metis_tac[padded_exec_equiv_adopt_return] >>
          metis_tac[padded_exec_equiv_bind_outputs]) >>
      simp[padded_exec_equiv_refl] >> rpt strip_tac
      >- (irule padded_exec_equiv_trans >> goal_assum (drule_at Any) >> simp[]) >>
      irule unit_result_rel_dead_result_rel >>
      fs[unit_result_rel_def, observable_equiv_def, padded_exec_equiv_def]) >>
  simp[]
QED

Theorem le_run_sim_from_callee_lift:
  (!n name f f' cs ds k.
     k < n /\ lookup_function name C.ctx_functions = SOME f /\
     lookup_function name C'.ctx_functions = SOME f' /\
     fn_entry_state f cs /\ fn_entry_inv (raw_reachable vs) C f cs /\
     le_padded_control {} cs ds /\
     (cs.vs_call_ctx.cc_static ==>
        !j u. run_blocks j C f cs <> Abort ExHalt_abort u) ==>
     lift_result (padded_exec_equiv UNIV) (padded_exec_equiv UNIV)
       (padded_exec_equiv UNIV)
       (run_blocks k C f cs) (run_blocks k C' f' ds)) /\
  C'.ctx_entry = C.ctx_entry /\
  (!name f lbl.
     C.ctx_entry = SOME name /\
     lookup_function name C.ctx_functions = SOME f /\
     fn_entry_label f = SOME lbl ==>
     ?f'. lookup_function name C'.ctx_functions = SOME f' /\
          fn_entry_label f' = SOME lbl) /\
  (!name f lbl.
     C.ctx_entry = SOME name /\
     lookup_function name C.ctx_functions = SOME f /\
     fn_entry_label f = SOME lbl ==>
     fn_entry_inv (raw_reachable vs) C f
       (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) /\
  o1_run_state_ok vs /\
  (!fuel v t. run_context fuel C vs <> IntRet v t) ==>
  ctx_sim_fuel I D C C' vs vs /\
  ^(revert_in ``C:venom_context`` ``C':venom_context``)
Proof
  strip_tac >>
  `!fuel. terminates (run_context fuel C vs) ==>
     lift_result (padded_exec_equiv UNIV) (padded_exec_equiv UNIV)
       (padded_exec_equiv UNIV) (run_context fuel C vs) (run_context fuel C' vs)` by
    (gen_tac >> strip_tac >>
     mp_tac (Q.INST [`r` |-> `run_context fuel C vs`]
       o1LowerDloadRootEntryTheory.ld_run_context_entry) >>
     impl_tac >- simp[] >>
     strip_tac >>
     rename1 `lookup_function name C.ctx_functions = SOME f` >>
     rename1 `fn_entry_label f = SOME lbl` >>
     rename1 `run_blocks fuel C f cs = run_context fuel C vs` >>
     qpat_x_assum `!name f lbl. _ ==> ?f'. _`
       (qspecl_then [`name`, `f`, `lbl`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     strip_tac >> rename1 `lookup_function name C'.ctx_functions = SOME g` >>
     `fn_entry_state f cs` by
       (qpat_x_assum `cs = _` SUBST1_TAC >> irule context_fn_entry_state >>
        fs[o1_run_state_ok_def, o1_initial_state_ok_def]) >>
     `fn_entry_inv (raw_reachable vs) C f cs` by
       (qpat_x_assum `!name f lbl. _ ==> fn_entry_inv _ _ _ _`
          (qspecl_then [`name`, `f`, `lbl`] mp_tac) >> asm_rewrite_tac[]) >>
     `~cs.vs_call_ctx.cc_static` by fs[o1_run_state_ok_def] >>
     `run_context fuel C' vs = run_blocks fuel C' g cs` by
       (qspecl_then [`fuel`, `C'`, `vs`, `name`, `g`, `lbl`] mp_tac
          fragExecTheory.run_context_run_blocks >> asm_rewrite_tac[]) >>
     qpat_x_assum `run_blocks fuel C f cs = run_context fuel C vs`
       (SUBST1_TAC o SYM) >>
     qpat_x_assum `run_context fuel C' vs = run_blocks fuel C' g cs` SUBST1_TAC >>
     qpat_x_assum `!n name f f' cs ds k. _ ==> lift_result _ _ _ _ _`
       (qspecl_then [`SUC fuel`, `name`, `f`, `g`, `cs`, `cs`, `fuel`] mp_tac) >>
     simp[le_padded_control_def, padded_exec_equiv_refl]) >>
  conj_tac
  >- (simp[ctx_sim_fuel_def] >> gen_tac >> strip_tac >>
      qpat_x_assum `!fuel. terminates _ ==> lift_result _ _ _ _ _`
        (qspec_then `fuel` mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >>
      strip_tac >> irule unit_result_rel_dead_result_rel >>
      Cases_on `run_context fuel C vs` >> Cases_on `run_context fuel C' vs` >>
      fs[terminates_def, venomRetPropsTheory.run_context_not_ok, lift_result_def,
         unit_result_rel_def, observable_equiv_def, padded_exec_equiv_def,
         execution_frame_def, venom_state_component_equality] >>
      rename1 `run_context fuel C vs = IntRet rv src` >>
      qpat_x_assum `!fuel v t. run_context fuel C vs <> IntRet v t`
        (qspecl_then [`fuel`, `rv`, `src`] mp_tac) >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!fuel. terminates _ ==> lift_result _ _ _ _ _`
    (qspec_then `fuel` mp_tac) >>
  Cases_on `run_context fuel C' vs` >>
  fs[terminates_def, lift_result_def] >> strip_tac >> gvs[] >>
  fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality]
QED


(* The entry history as an instance of E: every frame the source run
   enters has its own singleton history.  Both coverage conjuncts of the
   lift hold at this E, so a stage whose per-function relation reads the
   entered frame's history conjoins it to its own E.  Supplier: the entry
   rule of frame_history; at an INVOKE, frame_reachable_has_history from
   the while form (stated at F: at T first the drop of plain reachability),
   then the call rule. *)
Theorem lift_entry_history:
  ^(nb (lift_cover ``\fn s. !inst s1.
      enters_block fn s s1 /\ active_inst fn inst s1 ==>
      ?stk PG G tn hs. frame_history vs C stk PG G tn fn inst s1 hs [(inst,s1)]``))
Proof
  conj_tac
  >- (rpt strip_tac >> metis_tac[frame_history_entry]) >>
  rpt strip_tac >>
  drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  rename1 `decode_invoke call_inst = SOME (nm, ops)` >>
  `?reached_stack reached_taint.
      frame_reachable F vs C reached_stack PG G reached_taint caller call_inst s` by
    (Cases_on `retaint` >> fs[] >>
     metis_tac[cj 1 calleeEntryTaintDropTheory.frame_reachable_taint_drop]) >>
  pop_assum strip_assume_tac >>
  drule_then strip_assume_tac frameExecutionHistoryTheory.frame_reachable_has_history >>
  metis_tac[frame_history_call]
QED


(* ===== Run stages ===== *)

(* SimplifyCFG at positions 1, 7, 13, 23, PHIs admitted.  Where each
   hypothesis comes from at input rows 0, 6, 12, 22; "fold" is a hypothesis
   of o2_prefix_stage (o2PrefixStageFold), "row" a conjunct of
   o2_fn_row_djmp_inv j, "shape" one of o1_fn_shape_at ShapeO2.

   At 0:
   - ctx_pass_stage: fold, the steps, at 0;
   - o1_ctx_shape_at ShapeO2 C: fold, the shapes, at 0;
   - EVERY (o2_fn_row_djmp_inv 0): fold, the rows, at 0;
   - dead_wf D: fold;
   - o1_run_state_ok vs: fold, on w, by gas_variant_run_state_ok;
   - src_inv_of F o2_ptr_ok D C vs: fold, its own hypothesis on form 0.
   At 6, 12 and 22: the same fold hypotheses at 6, 12 and 22, and
   src_inv_of F from the output of the stage before:
   - at 6: sccp_run_stage at 5;
   - at 12: sccp_run_stage at 11;
   - at 22: rta_run_stage at 21.

   What the proof reads from the row and the shape:
   - simplify_cfg_fn_ok at 0: simplify_cfg_fn_ok_no_phi, from R2 (no PHI,
     k <= 1), R5 (fn_defs_reach_uses at 0) and the shape's wf_function.
     The row gives neither wf_ssa nor ssa_weak at 0;
   - simplify_cfg_fn_ok at 6, 12, 22: scfg_fn_ok_weak_ssa, from R9
     (ssa_weak) and the shape's first_block_no_phi;
   - fn_defs_reach_uses: R5 at 0; from ssa_weak at 6, 12, 22;
   - scfg_djmp_inv: the row, with T at 0, 6, 12 and F at 22; the F form at
     6 and 12 is scfg_djmp_inv_of_no_djmp at scfg_no_djmp.

   Its own antecedent, scfg_no_djmp, is a fact of the code owed by the
   driver: the raw opcode clause of o2_lowered_walk_shapes, the pre-walk carries after it, then the
   landed o2_fn_chain_opcode_absence at DJMP from form 0. *)
(* The label positions the O2 shape gives; used by SimplifyCFG's
   simplify_cfg_djmp_bisim_o2 and AlgebraicOptimization's
   ao_preserves_wf_function. *)
Theorem o1_fn_shape_at_o2_label_positions_ok:
  o1_fn_shape_at ShapeO2 ctx fn ==> EVERY o2_label_positions_ok (fn_insts fn)
Proof
  simp[o1_fn_shape_at_def, o2UnitShapeDefsTheory.fn_shape_ok_at_def, EVERY_MEM] >>
  metis_tac[o2UnitShapeDefsTheory.inst_shape_ok_at_def]
QED

Theorem scfg_run_stage:
  ^scfg_run_stage_term
Proof
  disch_then (fn root =>
    let
      val input = CONJ (CONJUNCT1 root) root
    in
      assume_tac root >> assume_tac input >>
      strip_assume_tac root >>
      strip_assume_tac
        (MATCH_MP o2ScfgVisitRunScratchTheory.scfg_stage_fuel_and_revert root) >>
      assume_tac
        (MATCH_MP o2ScfgVisitLegsScratchTheory.scfg_run_frames_back input)
    end) >>
  `o1_ctx_shape_at ShapeO2 C'` by
    metis_tac[o2ScfgVisitLegsScratchTheory.scfg_stage_ctx_shape] >>
  `^(snd (dest_imp (concl o2ScfgVisitLegsScratchTheory.scfg_run_pulls_back)))` by (
    mp_tac o2ScfgVisitLegsScratchTheory.scfg_run_pulls_back >>
    impl_tac >- (
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      rpt gen_tac >> strip_tac >>
      mp_tac o2ScfgVisitLegsScratchTheory.scfg_run_visit_sim_stage >>
      impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
      disch_then ACCEPT_TAC) >>
    disch_then ACCEPT_TAC) >>
  `src_inv_of F o2_ptr_ok D C' vs` by (
    mp_tac o2ScfgVisitLegsScratchTheory.scfg_stage_src_inv_o2 >>
    impl_tac >- (
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >> first_assum ACCEPT_TAC) >>
    disch_then ACCEPT_TAC) >>
  `^(snd (dest_imp (concl o2ScfgVisitLegsScratchTheory.scfg_fn_events)))` by (
    mp_tac o2ScfgVisitLegsScratchTheory.scfg_fn_events >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
    disch_then ACCEPT_TAC) >>
  `C'.ctx_entry = C.ctx_entry` by fs[ctx_pass_stage_def] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    metis_tac[lowerDloadSafetyBoundaryTheory.lower_dload_initial_allocations] >>
  mp_tac o2RunGasPrefixScratchTheory.prefix_in_of_fn_events >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED

(* What the generic carriers ask of SCCP, at the input rows of
   sccp_run_stage and under its antecedent.  SCCP rewrites each instruction
   in place and keeps its id: a constant variable becomes its literal, a
   JNZ on a constant becomes a JMP, an ASSERT or ASSERT_UNREACHABLE of a
   nonzero constant becomes a NOP.  So the pairing is ip_pair:
   the same state, pointer origins and taints at the same position, the frames
   equal but for their function and call instruction.  What ae_keep2_pair
   says beyond it (equal instruction ids, no ghosts off the output
   function's variables, the saved call instruction active) is read inside
   AssignElimination's proofs only, by none of the carriers below.

   - ptr_run_ok F lo C' vs, the run half of ptr_discipline_of at C', is
     sccp_ptr_run_carry (below).  Its lo is the witness of
     src_inv_of F at C: the two added conjuncts are the body of that
     existential;
   - pulls_back F vs vs C C' (ip_pair C') is sccp_pullback (below);
   - sccp_taint_observations feeds taint_within_observation_transport, the
     carrier ae_keep2_taint_within uses, and leaves nothing of it open
     (dead_wf and taint_within F D C vs are in the antecedent).
     taint_within_lockstep is not fed: lockstep_ctx pairs instructions by
     inst_pair, which keeps the opcode and turns no variable into a
     literal, and leaves only ASSIGN and NOP unpaired;
   - sccp_ip_mem_carry feeds the three memory rows of src_inv_of F at C',
     as ae_keep2_mem_carry does for AssignElimination: pullback_mem_coverage,
     over sccp_pullback, gives each output state an
     input state in pullback_mem_pair, and mem_inv_transport carries each row
     over it.  A state in a decode-abort prefix goes by decode_prefix_mem_carry,
     which asks both conjuncts of sccp_no_new_dalloca. *)
val sccp_in = fst (dest_imp
  (stage ``CFP_Simple VP_SCCP`` ``[5; 11; 19]`` ``T``));
val af_in = fst (dest_imp
  (stage ``CFP_Simple VP_AffineFolding`` ``[3; 14]`` ``T``));
(* The same hypotheses with the input safe before the n-th reading. *)
val af_cut_in = list_mk_conj (map
  (subst [``src_inv_of F o2_ptr_ok D C vs`` |-> ``o2_safe_cut D lo n C vs``])
  (filter (not o aconv T) (strip_conj af_in)));
val same_readings =
  ``\(s:venom_state) (t:venom_state). s.vs_gas_readings = t.vs_gas_readings``;
val phi_elim_in = fst (dest_imp
  (stage ``CFP_Simple VP_PhiElimination`` ``[2; 10; 17]`` ``T``));

(* The two transport antecedents of taint_within_observation_transport, at
   vs' := vs. *)
val taint_observations =
  o1ContractLowerDloadTaintTheory.taint_within_observation_transport
  |> Q.INST [`vs'` |-> `vs`] |> concl |> dest_imp |> fst |> strip_conj
  |> filter is_forall |> list_mk_conj;
(* The same two clauses before the n-th reading, at equal readings. *)
val taint_observations_cut =
  let
    fun clause tm =
      let
        val (vars, body) = strip_forall tm
        val (from, to) = dest_imp body
        val (wits, res) = strip_exists to
      in
        list_mk_forall (vars, mk_imp
          (mk_conj (from, ``gas_cut n vs (t:venom_state)``),
           list_mk_exists (wits, mk_conj (res,
             ``(s:venom_state).vs_gas_readings = (t:venom_state).vs_gas_readings``))))
      end
  in list_mk_conj (map clause (strip_conj taint_observations)) end;

Theorem sccp_counted_opcode[local]:
  ((sccp_inst st i).inst_opcode = DLOAD <=> i.inst_opcode = DLOAD) /\
  ((sccp_inst st i).inst_opcode = DALLOCA <=> i.inst_opcode = DALLOCA)
Proof
  simp[sccpDefsTheory.sccp_inst_def, LET_THM] >> IF_CASES_TAC >> simp[] >>
  BasicProvers.every_case_tac >> gvs[passSharedDefsTheory.mk_nop_inst_def]
QED

Theorem sccp_block_counted_ops[local]:
  op = DLOAD \/ op = DALLOCA ==>
  MAP (\i. i.inst_opcode = op) (sccp_transform_block fn bb).bb_instructions =
  MAP (\i. i.inst_opcode = op) bb.bb_instructions
Proof
  strip_tac >> simp[LIST_EQ_REWRITE, sccp_transform_block_def,
    sccpProofsBaseTheory.sccp_bt_length, EL_MAP, sccpProofsBaseTheory.sccp_bt_el] >> rw[] >> simp[sccp_counted_opcode]
QED

Theorem sccp_fn_counted_ops[local]:
  sccp_function fn = SOME fn' /\ (op = DLOAD \/ op = DALLOCA) ==>
  MAP (\i. i.inst_opcode = op) (fn_insts fn') =
  MAP (\i. i.inst_opcode = op) (fn_insts fn)
Proof
  strip_tac >>
  `fn'.fn_blocks = MAP (sccp_transform_block fn) fn.fn_blocks` by
    (mp_tac (Q.SPEC `fn` sccp_fn_blocks) >> simp[sccp_fn_def]) >>
  simp[fn_insts_def] >> qspec_tac (`fn.fn_blocks`,`bbs`) >>
  Induct >> simp[fn_insts_blocks_def, sccp_block_counted_ops]
QED

Theorem sccp_fn_counts[local]:
  sccp_function fn = SOME fn' ==>
  (EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts fn') <=>
   EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts fn)) /\
  LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts fn')) =
  LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts fn))
Proof
  strip_tac >> conj_tac
  >- (drule sccp_fn_counted_ops >> disch_then (qspec_then `DALLOCA` mp_tac) >> simp[] >>
      disch_then (mp_tac o AP_TERM ``MEM T``) >> simp[MEM_MAP, EXISTS_MEM, CONJ_COMM]) >>
  drule sccp_fn_counted_ops >> disch_then (qspec_then `DLOAD` mp_tac) >> simp[] >>
  disch_then (mp_tac o AP_TERM ``\xs. LENGTH (FILTER I xs)``) >>
  simp[rich_listTheory.FILTER_MAP, combinTheory.o_DEF]
QED

Theorem sccp_ctx_counts[local]:
  !fs gs. LIST_REL (\f g. sccp_function f = SOME g) fs gs ==>
  (EXISTS (\f. EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts f)) gs <=>
   EXISTS (\f. EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts f)) fs) /\
  SUM (MAP (\f. LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts f))) gs) =
  SUM (MAP (\f. LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts f))) fs)
Proof
  Induct >> Cases_on `gs` >> simp[] >> rpt gen_tac >> strip_tac >>
  drule sccp_fn_counts >> strip_tac >> res_tac >> simp[]
QED

Theorem sccp_no_new_dalloca:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' ==>
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  ctx_dload_count C' <= ctx_dload_count C
Proof
  strip_tac >>
  `LIST_REL (\f g. sccp_function f = SOME g) C.ctx_functions C'.ctx_functions` by
    (fs[ctx_pass_stage_def] >> irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     rpt gen_tac >> strip_tac >> gvs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
       venomPassDispatcherTheory.fn_pass_output_def, AllCaseEqs()]) >>
  drule sccp_ctx_counts >> simp[ctx_has_dalloca_def, lowerDloadDefsTheory.ctx_dload_count_def]
QED

Theorem le_no_new_dalloca:
  ctx_pass_stage rpolicy (CFP_Simple VP_LoadElimination) view C C' ==>
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  ctx_dload_count C' <= ctx_dload_count C
Proof
  strip_tac >>
  `LIST_REL (\f g.
      (EVERY (\i. i.inst_opcode <> DALLOCA) (fn_insts f) ==>
       EVERY (\i. i.inst_opcode <> DALLOCA) (fn_insts g)) /\
      LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts g)) <=
      LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts f)))
    C.ctx_functions C'.ctx_functions` by
    (fs[ctx_pass_stage_def] >> irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     rpt gen_tac >> BETA_TAC >> strip_tac >>
     rename1 `fn_pass_step _ _ _ s f out` >>
     `out.fpo_function = FST (load_elim_function_supplied s f)` by
       (Cases_on `load_elim_function_supplied s f` >>
        gvs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
            venomPassDispatcherTheory.fn_pass_output_def]) >>
     `y = FST (load_elim_function_supplied s f)` by fs[] >>
     simp[loadElimRoundStructureTheory.load_elim_supplied_dload_count_le] >>
     PURE_REWRITE_TAC [loadElimDefsTheory.load_elim_function_supplied_def, LET_THM, pairTheory.UNCURRY] >>
     BETA_TAC >> strip_tac >>
     ntac 5 (irule loadElimRoundStructureTheory.load_elim_round_opcode_absence >> simp[])) >>
  pop_assum mp_tac >> simp[ctx_has_dalloca_def, lowerDloadDefsTheory.ctx_dload_count_def] >>
  qspec_tac (`C'.ctx_functions`, `gs`) >> qspec_tac (`C.ctx_functions`, `fs`) >>
  ho_match_mp_tac LIST_REL_ind >> BETA_TAC >> simp[] >> rpt gen_tac >> strip_tac
  >- (qpat_assum `EVERY _ _ ==> EVERY _ _` (mp_tac o REWRITE_RULE [EVERY_NOT_EXISTS]) >>
      metis_tac[]) >>
  decide_tac
QED

Theorem sccp_pass_step_function:
  fn_pass_step rpolicy (CFP_Simple VP_SCCP) observed s fn out ==>
  out.fpo_function = sccp_fn fn
Proof
  Cases_on `sccpDefs$sccp_function fn` >>
  simp[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
       sccp_fn_def] >>
  strip_tac >> gvs[venomPassDispatcherTheory.fn_pass_output_def]
QED

(* The per-function relation of lift_hyps for SCCP, one context on both sides,
   from an entry state, at Q := execution_equiv {}, what result_equiv {} of
   sccp_run_blocks_equiv gives on Halt, Abort and IntRet.  To be proved from
   sccp_exec_block_eq by induction on the fuel; that lemma keeps ctx fixed and
   asks nothing of it, so neither venom_wf ctx nor wf_invoke_targets is a
   premise here.  Not read off sccp_run_blocks_equiv, whose target runs in
   sccp_context ctx and which asks venom_wf ctx. *)
Theorem sccp_run_blocks_entry:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ fn_entry_state fn s /\
  terminates (run_blocks fuel ctx fn s) ==>
  ^(subst [``Q:venom_state -> venom_state -> bool`` |-> ``execution_equiv {}``]
      (res_rel ``run_blocks fuel ctx fn s`` ``run_blocks fuel ctx (sccp_fn fn) s``))
Proof
  strip_tac >> fs[fn_entry_state_def] >>
  `strict_dom_vars_defined fn s /\ fn_reachable fn s.vs_current_bb` by
    metis_tac[callee_entry_preconditions, finite_mapTheory.FDOM_FEMPTY] >>
  mp_tac (Q.SPECL [`fuel`, `ctx`, `fn`, `s`, `s`]
    sccp_run_blocks_equiv_same_context) >>
  simp[relationTheory.RTC_REFL] >> strip_tac >>
  Cases_on `run_blocks fuel ctx fn s` >>
  Cases_on `run_blocks fuel ctx (sccp_fn fn) s` >>
  gvs[terminates_def, result_equiv_def, run_blocks_not_OK]
QED

Theorem sccp_run_lift_fn_rel:
  MEM j [5; 11; 19] /\
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions ==>
  LIST_REL (\fn fn'.
      fn'.fn_name = fn.fn_name /\ fn_entry_label fn' = fn_entry_label fn /\
      !s fuel. E fn s /\ fn_entry_state fn s /\
        terminates (run_blocks fuel C' fn s) ==>
        ^(subst [``Q:venom_state -> venom_state -> bool`` |-> ``execution_equiv {}``]
            (res_rel ``run_blocks fuel C' fn s`` ``run_blocks fuel C' fn' s``)))
    C.ctx_functions C'.ctx_functions
Proof
  PURE_REWRITE_TAC[ctx_pass_stage_def, LIST_REL_EL_EQN] >> BETA_TAC >>
  strip_tac >> simp[] >> rpt gen_tac >> strip_tac >>
  rename1 `index < LENGTH C'.ctx_functions` >>
  `index < LENGTH C.ctx_functions` by fs[] >>
  qpat_x_assum `!n. _ ==> ?observed supply out. _`
    (qspec_then `index` mp_tac) >> simp[] >> strip_tac >>
  qabbrev_tac `f = EL index C.ctx_functions` >>
  rename1 `fn_pass_step _ _ _ _ f out` >>
  `wf_function f /\ fn_inst_wf f` by
    (fs[o1_ctx_shape_at_def, EVERY_EL, o1_fn_shape_at_def, Abbr `f`] >>
     metis_tac[]) >>
  `o2_fn_row j f` by
    (fs[EVERY_EL, o2_fn_row_djmp_inv_def, Abbr `f`] >> metis_tac[]) >>
  `wf_ssa f` by
    (qpat_x_assum `MEM j [5; 11; 19]` mp_tac >> simp[] >>
     strip_tac >> gvs[o2_fn_row_def]) >>
  `EL index C'.ctx_functions = sccp_fn f` by
    metis_tac[sccp_pass_step_function] >>
  pop_assum (fn th => REWRITE_TAC[th]) >>
  `(sccp_fn f).fn_name = f.fn_name` by simp[sccp_fn_def, sccp_ctx_fn] >>
  simp[sccp_fn_entry_label] >> rpt strip_tac >>
  rename1 `fn_entry_state f st` >>
  mp_tac (Q.INST [`fn` |-> `f`, `ctx` |-> `C'`, `s` |-> `st`]
    sccp_run_blocks_entry) >> simp[]
QED

(* Mem2Var at position 9, every function, INVOKE included.
   - wf_ssa: R8 at 8; fresh names: R14 (the names it mints start with
     alloca_); promotion sizes: the stage's own successful step;
   - m2v_promotable_wf (a store before each load on every path): owed,
     the store-line row conjunct (plan session's store line);
   - m2v_return_size_bounded: owed, the Mem2Var-input row line (2026-12-19
     walk row ruling, item 5).
   To be folded from run_context_lift_general as a placeholder. *)
Theorem m2v_run_stage:
  ^(stage ``CFP_Simple VP_Mem2Var`` ``[8]``
     ``EVERY m2v_promotable_wf C.ctx_functions /\
       EVERY m2v_return_size_bounded C.ctx_functions``)
Proof
  strip_tac >> `j = 8` by fs[MEM] >>
  qpat_x_assum `j = 8` SUBST_ALL_TAC >>
  qpat_x_assum `o1_run_state_ok vs` (strip_assume_tac o REWRITE_RULE [o1_run_state_ok_def]) >>
  mp_tac (SPEC_ALL o2M2vStageTermsScratchTheory.m2v_stage_dispatch) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `fsup` (mk_asm "stage")) >>
  asm "stage" (assume_tac o MP o2DseSkeletonGenScratchTheory.m2v_stage_context_result) >>
  asm "stage" (assume_tac o MP o2DseSkeletonGenScratchTheory.m2v_gas_prefix_in) >>
  conj_tac
  >- (simp[ctx_sim_fuel_def] >> rpt strip_tac >>
      qpat_assum `!fuel. terminates (run_context fuel C vs) ==> _`
        (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  conj_tac
  >- (qpat_assum `src_inv_of F o2_ptr_ok D C vs`
        (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
      drule_all_then strip_assume_tac o2M2vStageTermsScratchTheory.m2v_stage_static >>
      asm "stage" (fn hyps => map_every assume_tac
        (map (fn th => MP th hyps) (map SPEC_ALL
          [o2M2vStageTermsScratchTheory.m2v_stage_raw_mem, o2M2vStageTermsScratchTheory.m2v_stage_dload_offset, o2M2vStageTermsScratchTheory.m2v_stage_dload_headroom] @
          [o2DseSkeletonGenScratchTheory.m2v_pull_request_premise, o2DseSkeletonGenScratchTheory.m2v_pull_halt_premise]))) >>
      `taint_within F D C' vs` by
        (mp_tac (SPEC_ALL o2M2vStageTermsScratchTheory.m2v_stage_taint) >> asm_rewrite_tac[]) >>
      `ptr_discipline_of F o2_ptr_ok lo C' vs` by
        (mp_tac (SPEC_ALL o2M2vStageTermsScratchTheory.m2v_stage_ptr_discipline) >>
         asm "stage" strip_assume_tac >> asm_rewrite_tac[]) >>
      simp[src_inv_of_def] >> qexists_tac `lo` >> asm_rewrite_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `terminates (run_context fuel C vs)` by simp[passSimulationDefsTheory.terminates_def] >>
      qpat_assum `!fuel. terminates (run_context fuel C vs) ==> _`
        (drule_then (mp_tac o CONJUNCT2)) >>
      simp[]) >>
  first_assum ACCEPT_TAC
QED

val m2v_run_stage_mode_statement =
  let
    val m2v_mode = ``b:bool``
    val statement = subst
      [``src_inv_of F o2_ptr_ok D C vs`` |-> ``src_inv_of ^m2v_mode o2_ptr_ok D C vs``,
       ``src_inv_of F o2_ptr_ok D C' vs`` |-> ``src_inv_of ^m2v_mode o2_ptr_ok D C' vs``]
      (concl m2v_run_stage)
    val _ = if List.all (fn invariant => can (find_term (aconv invariant)) statement)
      [``src_inv_of ^m2v_mode o2_ptr_ok D C vs``,
       ``src_inv_of ^m2v_mode o2_ptr_ok D C' vs``]
      then () else raise Fail ("Stage invariants: " ^ term_to_string statement)
    val vars = List.filter (fn v => not (aconv v m2v_mode)) (free_vars statement)
  in list_mk_forall (m2v_mode :: vars, statement) end

val _ = if null (free_vars m2v_run_stage_mode_statement)
  then print "m2v_run_stage_mode_statement: 0 free variables\n"
  else raise Fail "Unbound variables in m2v_run_stage_mode_statement"

(* j is the image of i, or an instruction the pass inserts before the image
   of the JNZ i: its id is not one of i's function. *)
Definition rta_paired_def:
  rta_paired C (i:instruction) (j:instruction) <=>
    j.inst_id = i.inst_id \/
    i.inst_opcode = JNZ /\
    ?fn. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
         ~MEM j.inst_id (fn_ir_inst_ids fn)
End

(* rta_taint_within's hypotheses; those of rta_run_stage imply them. *)
val rta_in = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_RevertToAssert) view C C' /\
  ^(ok_supply_steps ``CFP_Simple VP_RevertToAssert``
      ``C:venom_context`` ``C':venom_context``) /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 21) C.ctx_functions /\
  dead_wf D /\ ^any_static /\ src_inv_of F o2_ptr_ok D C vs``;

(* What an inserted ASSERT tells of the source's JNZ, and what the JMP needs of
   it.  An ASSERT of the condition itself needs only the agreement on common
   names. *)
Definition rta_keep2_pair_def:
  rta_keep2_pair C C' stk PG G tn fn i s stk' PG' G' tn' fn' j t <=>
    keep2_pair C' (rta_paired C) stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    (!cond l1 l2.
       i.inst_opcode = JNZ /\ i.inst_operands = [cond; Label l1; Label l2] ==>
       (!op v.
          j.inst_opcode = ASSERT /\ j.inst_operands = [op] /\ op <> cond /\
          eval_operand op t = SOME v /\ v <> 0w ==>
          eval_operand cond s = SOME 0w) /\
       (!l.
          j.inst_opcode = JMP /\ j.inst_operands = [Label l] ==>
          ?w. eval_operand cond s = SOME w /\ l = if w = 0w then l2 else l1)) /\
    s.vs_gas_readings = t.vs_gas_readings
End

val rta_keep_back = ``
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (rta_keep2_pair C C')``;

(* A target instruction unchanged in its source function. *)
val rta_same_inst = ``
  ?g. MEM g C.ctx_functions /\ g.fn_name = fn'.fn_name /\ MEM j (fn_insts g)``;

Theorem rta_keep2_supply[local]:
  ^rta_in /\ MEM fn C.ctx_functions /\ MEM fn' C'.ctx_functions /\
  fn'.fn_name = fn.fn_name ==>
  ?supply. fn' = FST (rtaDefs$rta_transform_function_supply supply fn) /\
    ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn
Proof
  strip_tac >>
  fs[o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP_R >>
  qmatch_assum_rename_tac `fn_pass_step rpolicy _ observed supply0 g out` >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fn_pass_step_def]) >>
  `g.fn_name = fn.fn_name` by metis_tac[] >>
  `g = fn` by
    (drule o1ScheduleDecompHelpersTheory.lookup_function_member_iff >>
     disch_then (fn th => mp_tac (Q.SPECL [`fn.fn_name`, `g`] th) >>
                   mp_tac (Q.SPECL [`fn.fn_name`, `fn`] th)) >> simp[]) >>
  gvs[] >>
  `ir_supply_covers_fn supply0 fn` by
    metis_tac[venomFnScheduleRunnerPropsTheory.lookup_unique_function_member,
        fmpStepBridgeTheory.ir_supply_covers_unit_member] >>
  gvs[execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >> qexists_tac `supply0` >> simp[]
QED

Theorem rta_keep2_changed_position[local]:
  ^rta_in /\
  frame_reachable F vs C stk PG G tn fn i s /\
  keep2_pair C' (rta_paired C) stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  ~(^rta_same_inst) ==>
  ?bb bb' prefix cond pos neg.
    MEM bb fn.fn_blocks /\ MEM bb' fn'.fn_blocks /\
    bb.bb_label = s.vs_current_bb /\ bb'.bb_label = t.vs_current_bb /\
    bb.bb_instructions = prefix ++ [i] /\ s.vs_inst_idx = LENGTH prefix /\
    i.inst_opcode = JNZ /\ i.inst_operands = [cond; Label pos; Label neg] /\
    LENGTH prefix <= t.vs_inst_idx /\ t.vs_inst_idx < LENGTH bb'.bb_instructions /\
    EL t.vs_inst_idx bb'.bb_instructions = j /\
    ((?iz aid tmp. bb'.bb_instructions = prefix ++
       [mk_iszero_inst iz cond tmp; mk_assert_inst aid (Var tmp); mk_jmp_inst i.inst_id neg]) \/
     (?aid. bb'.bb_instructions = prefix ++ [mk_assert_inst aid cond; mk_jmp_inst i.inst_id pos]))
Proof
  strip_tac >>
  `MEM fn C.ctx_functions /\ active_inst fn i s` by
    metis_tac[frame_reachable_functions_member, o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
  fs[o2RunKeepBoundaryTheory.keep2_pair_def, o2RunKeepBoundaryTheory.keep2_frames_agree_def] >>
  `fn'.fn_name = fn.fn_name /\ s.vs_current_bb = t.vs_current_bb` by
    (conj_tac
     >- (qpat_x_assum `fn' = fn with fn_blocks := _`
          (mp_tac o AP_TERM ``\f:ir_function. f.fn_name``) >> simp[]) >>
     fs[o2RunKeepBoundaryTheory.keep2_state_agrees_def]) >>
  `MEM fn' C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function fn` by (fs[o1_ctx_shape_at_def] >> metis_tac[EVERY_MEM, o1_fn_shape_at_def]) >>
  `~MEM j (fn_insts fn)` by metis_tac[] >>
  `?supply. fn' = FST (rtaDefs$rta_transform_function_supply supply fn) /\
      ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn` by
    metis_tac[rta_keep2_supply] >>
  `wf_function fn'` by metis_tac[rtaSupplyProofsTheory.rta_transform_function_supply_wf_function] >>
  qpat_x_assum `active_inst fn i s` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  qpat_x_assum `active_inst fn' j t` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  `MEM j (fn_insts fn')` by metis_tac[EL_MEM, MEM_fn_insts] >>
  `MEM bb' (FST (rtaDefs$rta_transform_function_supply supply fn)).fn_blocks` by metis_tac[] >>
  drule (BETA_RULE o2WalkRtaOriginTheory.rta_walk_function_block_origin) >> strip_tac >>
  `source = bb` by metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label] >>
  qpat_x_assum `source = bb` SUBST_ALL_TAC
  >- metis_tac[EL_MEM, MEM_fn_insts] >>
  `LENGTH prefix <= t.vs_inst_idx` by
    (Cases_on `t.vs_inst_idx < LENGTH prefix` >> simp[] >>
     fs[EL_APPEND_EQN] >> metis_tac[EL_MEM, MEM_fn_insts, MEM_APPEND]) >>
  drule_all o2WalkRtaOriginTheory.rta_walk_rewrite >> strip_tac >>
  `s.vs_inst_idx = LENGTH prefix` by
    (Cases_on `s.vs_inst_idx < LENGTH prefix`
     >- (`MEM i prefix` by (fs[EL_APPEND_EQN] >> metis_tac[EL_MEM]) >>
         `MEM i (fn_insts fn')` by metis_tac[MEM_fn_insts, MEM_APPEND] >>
         `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts, MEM_APPEND] >>
         fs[rta_paired_def]
         >- metis_tac[fn_insts_id_unique, wf_function_def] >>
         `bb_well_formed bb` by metis_tac[wf_function_def] >>
         qpat_x_assum `bb_well_formed bb` (strip_assume_tac o REWRITE_RULE [bb_well_formed_def]) >>
         qpat_x_assum `!n. n < LENGTH bb.bb_instructions /\ _ ==> _`
           (qspec_then `s.vs_inst_idx` mp_tac) >> simp[is_terminator_def]) >> fs[]) >>
  qexistsl_tac [`bb`, `bb'`, `prefix`, `cond`] >>
  fs[EL_APPEND_EQN] >> metis_tac[]
QED

Theorem rta_keep2_iszero_fresh[local]:
  ^rta_in /\ frame_reachable F vs C stk PG G tn fn i s /\
  keep2_pair C' (rta_paired C) stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  j.inst_opcode = ISZERO /\ ~(^rta_same_inst) ==>
  !v. MEM v j.inst_outputs ==> ~MEM v (fn_ir_vars fn)
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  fs[o2RunKeepBoundaryTheory.keep2_pair_def, o2RunKeepBoundaryTheory.keep2_frames_agree_def] >>
  `fn'.fn_name = fn.fn_name` by
    (qpat_x_assum `fn' = fn with fn_blocks := _`
      (mp_tac o AP_TERM ``\f:ir_function. f.fn_name``) >> simp[]) >>
  `MEM fn' C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `~MEM j (fn_insts fn)` by metis_tac[] >>
  `?supply. fn' = FST (rtaDefs$rta_transform_function_supply supply fn) /\
      ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn` by
    metis_tac[rta_keep2_supply] >>
  qpat_x_assum `active_inst fn' j t` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  `MEM j bb.bb_instructions` by metis_tac[EL_MEM] >>
  `MEM bb (FST (rtaDefs$rta_transform_function_supply supply fn)).fn_blocks` by metis_tac[] >>
  drule (BETA_RULE o2WalkRtaOriginTheory.rta_walk_function_block_fresh_origin) >> strip_tac
  >- metis_tac[MEM_fn_insts] >>
  `MEM j tail` by
    (fs[MEM_APPEND] >> metis_tac[MEM_fn_insts, MEM_APPEND]) >>
  drule_all o2WalkRtaOriginTheory.rta_walk_rewrite >> strip_tac >>
  fs[rtaDefsTheory.mk_iszero_inst_def, rtaDefsTheory.mk_assert_inst_def,
     rtaDefsTheory.mk_jmp_inst_def] >>
  rpt strip_tac >>
  drule irSupplyTheory.fresh_ir_var_contract >> strip_tac >>
  fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
     venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >> metis_tac[]
QED

Triviality rta_keep2_suffix_ids:
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\ wf_function fn /\
  MEM bb fn.fn_blocks /\
  MEM bb' (FST (rtaDefs$rta_transform_function_supply supply fn)).fn_blocks /\
  bb.bb_label = bb'.bb_label /\ bb.bb_instructions = prefix ++ [i] /\
  bb'.bb_instructions = prefix ++ tail /\ tail <> [i] ==>
  !k. MEM k tail /\ k.inst_opcode <> JMP ==> ~MEM k.inst_id (fn_ir_inst_ids fn)
Proof
  strip_tac >> drule_all o2WalkRtaOriginTheory.rta_walk_function_block_fresh_id_origin >>
  strip_tac >> `source = bb` by metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label] >>
  qpat_x_assum `source = bb` SUBST_ALL_TAC >> fs[] >>
  `prefix = prefix' /\ i = i'` by fs[GSYM SNOC_APPEND] >> gvs[]
QED

Theorem rta_keep2_next_iszero[local]:
  ^rta_in /\
  ^rta_keep_back stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  j.inst_opcode = ISZERO /\ ~(^rta_same_inst) /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ^rta_keep_back stk' PG' (step_prov PG' G' j t1)
    (step_taint j t t1 tn') fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> fs[pullback_or_stopped_def, pullback_at_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  disj1_tac >> qexistsl_tac [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`] >>
  asm_simp_tac bool_ss [] >>
  qpat_x_assum `rta_keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [rta_keep2_pair_def]) >>
  `~(^rta_same_inst)` by metis_tac[] >>
  drule_all_then strip_assume_tac rta_keep2_changed_position >>
  `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn` by (fs[o1_ctx_shape_at_def] >> metis_tac[EVERY_MEM, o1_fn_shape_at_def]) >>
  `!v. MEM v j.inst_outputs ==> ~MEM v (fn_ir_vars fn)` by metis_tac[rta_keep2_iszero_fresh] >>
  `t.vs_inst_idx - LENGTH prefix = 0 \/ t.vs_inst_idx - LENGTH prefix = 1 \/
   t.vs_inst_idx - LENGTH prefix = 2` by (fs[] >> decide_tac) >>
  fs[EL_APPEND_EQN, rtaDefsTheory.mk_iszero_inst_def, rtaDefsTheory.mk_assert_inst_def,
     rtaDefsTheory.mk_jmp_inst_def] >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac >> fs[]) >>
  qpat_x_assum `_ = j` (SUBST_ALL_TAC o SYM) >> fs[] >>
  `t.vs_inst_idx = LENGTH prefix` by decide_tac >> fs[] >>
  qabbrev_tac `izinst = <|inst_id := iz; inst_opcode := ISZERO; inst_operands := [cond];
      inst_outputs := [tmp]; inst_error_msg := NONE; inst_alloc_pin := NONE|>` >>
  `functionInlinerSiteScalarStep$inl_scalar_opcode izinst.inst_opcode` by
    simp[Abbr`izinst`, functionInlinerSiteScalarStepTheory.inl_scalar_opcode_def] >>
  `step_inst_base izinst t = OK t1` by metis_tac[functionInlinerSiteScalarStepTheory.inl_scalar_base] >>
  `?w. eval_operand cond t = SOME w /\ t1 = update_var tmp (bool_to_word (w = 0w)) t` by
    (Cases_on `eval_operand cond t` >>
     qpat_x_assum `step_inst_base izinst t = _` mp_tac >>
     asm_simp_tac bool_ss [Abbr`izinst`, Once step_inst_base_def] >>
     simp[exec_pure1_def]) >>
  `~MEM tmp (fn_ir_vars fn)` by fs[] >>
  qpat_x_assum `keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2RunKeepBoundaryTheory.keep2_pair_def,
      o2RunKeepBoundaryTheory.keep2_frames_agree_def]) >>
  `fn'.fn_name = fn.fn_name` by
    (qpat_x_assum `fn' = fn with fn_blocks := _`
      (mp_tac o AP_TERM ``\f:ir_function. f.fn_name``) >> simp[]) >>
  `MEM fn' C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
  drule_all_then strip_assume_tac rta_keep2_supply >>
  `wf_function fn'` by metis_tac[rtaSupplyProofsTheory.rta_transform_function_supply_wf_function] >>
  `bb.bb_label = bb'.bb_label` by fs[o2RunKeepBoundaryTheory.keep2_state_agrees_def] >>
  qpat_assum `active_inst fn' j2 _` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  `t1.vs_current_bb = t.vs_current_bb` by simp[update_var_def] >>
  `bb''.bb_label = bb'.bb_label` by fs[] >>
  `bb'' = bb'` by metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label] >>
  qpat_x_assum `bb'' = bb'` SUBST_ALL_TAC >>
  `j2 = rtaDefs$mk_assert_inst aid (Var tmp)` by
    (qpat_x_assum `EL _ bb'.bb_instructions = j2` mp_tac >>
     simp[EL_APPEND_EQN, rtaDefsTheory.mk_assert_inst_def]) >>
  `~MEM j2.inst_id (fn_ir_inst_ids fn)` by
    (irule rta_keep2_suffix_ids >> simp[rtaDefsTheory.mk_assert_inst_def] >>
     qexistsl_tac [`bb`, `bb'`, `i`, `prefix`, `supply`,
       `[izinst; j2; rtaDefs$mk_jmp_inst i.inst_id neg']`] >>
     fs[rtaDefsTheory.mk_assert_inst_def, rtaDefsTheory.mk_jmp_inst_def] >> metis_tac[]) >>
  `FLOOKUP G tmp = NONE` by
    (`?P. EVERY (o2_ptr_ok P) C.ctx_functions` by
       (fs[src_inv_of_def, ptr_discipline_of_run_ok, EVERY_MEM] >> metis_tac[]) >>
     drule_all o2PtrProvenanceTheory.o2_frame_reachable_prov_support >> strip_tac >>
     `FDOM G SUBSET set (fn_ir_vars fn)` by metis_tac[fn_pv_ir_vars, SUBSET_TRANS] >>
     fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
  `eval_operand cond s = SOME w` by
    (Cases_on `cond` >> fs[eval_operand_def]
     >- (`MEM s' (fn_ir_vars fn) /\ MEM s' (fn_ir_vars fn')` by
           (simp[fn_ir_vars_member] >> conj_tac
            >- (qexistsl_tac [`bb`, `i`] >> simp[inst_uses_def, operand_vars_def, operand_var_def]) >>
            qexistsl_tac [`bb'`, `rtaDefs$mk_iszero_inst iz (Var s') tmp`] >>
            fs[Abbr`izinst`, rtaDefsTheory.mk_iszero_inst_def, inst_uses_def, operand_vars_def, operand_var_def] >> metis_tac[MEM]) >>
         fs[o2Keep2StepTheory.keep2_state_lookup] >> metis_tac[]) >>
     fs[o2RunKeepBoundaryTheory.keep2_state_agrees_def] >>
     qpat_x_assum `execution_frame _ = execution_frame _`
       (mp_tac o AP_TERM ``\v:venom_state. v.vs_labels``) >> simp[execution_frame_def]) >>
  `keep2_state_agrees fn fn' s (t1 with vs_inst_idx := SUC t.vs_inst_idx)` by
    (fs[o2Keep2StepTheory.keep2_state_lookup, execution_frame_def, update_var_def,
        lookup_var_def, FLOOKUP_UPDATE] >> metis_tac[]) >>
  `rta_paired C i j2` by (simp[rta_paired_def] >> metis_tac[MEM_fn_insts, MEM_APPEND, MEM]) >>
  `MEM tmp (fn_ir_vars fn')` by
    (simp[fn_ir_vars_member] >> qexistsl_tac [`bb'`, `izinst`] >>
     simp[Abbr`izinst`] >> metis_tac[MEM]) >>
  drule_all functionInlinerSiteScalarStepTheory.inl_scalar_taint_fields >>
  disch_then (qspec_then `tn'` strip_assume_tac) >>
  `(step_taint izinst t t1 tn').t_var = tn'.t_var |+ (tmp,{})` by
    simp[Abbr`izinst`, step_taint_def, set_var_taint_def, out_taint_def] >>
  `keep2_ghosts fn fn' G tn (step_prov PG' G' izinst t1) (step_taint izinst t t1 tn')` by
    (qpat_x_assum `t1 = update_var _ _ _` SUBST_ALL_TAC >>
     fs[o2RunKeepBoundaryTheory.keep2_ghosts_def, taint_component_equality] >>
     simp[Abbr`izinst`, step_prov_def, out_prov_def, set_prov_def, FLOOKUP_DRESTRICT,
          op_taint_def, FLOOKUP_UPDATE] >> rpt strip_tac >>
     Cases_on `v = tmp` >> fs[FLOOKUP_UPDATE, op_taint_def] >> metis_tac[]) >>
  simp[rta_keep2_pair_def, o2RunKeepBoundaryTheory.keep2_pair_def,
       o2RunKeepBoundaryTheory.keep2_frames_agree_def] >>
  gvs[rtaDefsTheory.mk_assert_inst_def, update_var_def, eval_operand_def, lookup_var_def,
      FLOOKUP_UPDATE, bool_to_word_def] >> metis_tac[]
QED

Triviality rta_assert_ghosts:
  j.inst_opcode = ASSERT /\ j.inst_outputs = [] /\ step_inst fuel C j t = OK t ==>
  step_prov PG G j t = G /\ step_taint j t t tn = tn
Proof
  strip_tac >>
  `functionInlinerSiteScalarStep$inl_scalar_opcode j.inst_opcode` by
    simp[functionInlinerSiteScalarStepTheory.inl_scalar_opcode_def] >>
  `step_inst_base j t = OK t` by metis_tac[functionInlinerSiteScalarStepTheory.inl_scalar_base] >>
  drule_all functionInlinerSiteScalarStepTheory.inl_scalar_taint_fields >>
  disch_then (qspec_then `tn` strip_assume_tac) >>
  `(step_taint j t t tn).t_var = tn.t_var` by simp[step_taint_def, set_var_taint_def, DRESTRICT_UNIV] >>
  simp[step_prov_def, out_prov_def, set_prov_def, DRESTRICT_UNIV, taint_component_equality]
QED

Theorem rta_keep2_next_assert[local]:
  ^rta_in /\
  ^rta_keep_back stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  j.inst_opcode = ASSERT /\ ~(^rta_same_inst) /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ^rta_keep_back stk' PG' (step_prov PG' G' j t1)
    (step_taint j t t1 tn') fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> fs[pullback_or_stopped_def, pullback_at_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  disj1_tac >> qexistsl_tac [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`] >>
  asm_simp_tac bool_ss [] >>
  qpat_x_assum `rta_keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [rta_keep2_pair_def]) >>
  `?op v. j.inst_operands = [op] /\ eval_operand op t = SOME v /\ v <> 0w /\ t1 = t` by
    (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >> simp[step_inst_assert] >>
     BasicProvers.TOP_CASE_TAC >> simp[] >> BasicProvers.TOP_CASE_TAC >> simp[] >>
     BasicProvers.TOP_CASE_TAC >> simp[] >> IF_CASES_TAC >> simp[]) >>
  qpat_x_assum `t1 = t` SUBST_ALL_TAC >>
  `~(^rta_same_inst)` by metis_tac[] >>
  drule_all_then strip_assume_tac rta_keep2_changed_position >>
  `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn` by (fs[o1_ctx_shape_at_def] >> metis_tac[EVERY_MEM, o1_fn_shape_at_def]) >>
  qpat_x_assum `keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2RunKeepBoundaryTheory.keep2_pair_def,
      o2RunKeepBoundaryTheory.keep2_frames_agree_def]) >>
  `fn'.fn_name = fn.fn_name` by
    (qpat_x_assum `fn' = fn with fn_blocks := _`
      (mp_tac o AP_TERM ``\f:ir_function. f.fn_name``) >> simp[]) >>
  `MEM fn' C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
  drule_all_then strip_assume_tac rta_keep2_supply >>
  `wf_function fn'` by metis_tac[rtaSupplyProofsTheory.rta_transform_function_supply_wf_function] >>
  `bb.bb_label = bb'.bb_label` by fs[o2RunKeepBoundaryTheory.keep2_state_agrees_def] >>
  `t.vs_inst_idx = LENGTH prefix \/ t.vs_inst_idx = LENGTH prefix + 1 \/
   t.vs_inst_idx = LENGTH prefix + 2` by (fs[] >> decide_tac) >>
  fs[EL_APPEND_EQN, rtaDefsTheory.mk_iszero_inst_def, rtaDefsTheory.mk_assert_inst_def,
     rtaDefsTheory.mk_jmp_inst_def] >>
  qpat_x_assum `_ = j` (SUBST_ALL_TAC o SYM) >> fs[] >>
  qpat_assum `active_inst _ j2 _` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  `bb'' = bb'` by (fs[] >> metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label]) >>
  qpat_x_assum `bb'' = bb'` SUBST_ALL_TAC >>
  `?l. j2 = rtaDefs$mk_jmp_inst i.inst_id l /\
       (l = pos /\ t.vs_inst_idx = LENGTH prefix \/ l = neg' /\ t.vs_inst_idx = SUC (LENGTH prefix))` by
    (qpat_x_assum `EL _ bb'.bb_instructions = j2` mp_tac >>
     fs[EL_APPEND_EQN, rtaDefsTheory.mk_jmp_inst_def, arithmeticTheory.ADD1,
        GSYM arithmeticTheory.ADD_ASSOC] >> metis_tac[]) >>
  `keep2_state_agrees fn fn' s (t with vs_inst_idx := SUC t.vs_inst_idx)` by
    fs[o2Keep2StepTheory.keep2_state_lookup, execution_frame_def, lookup_var_def] >>
  `rta_paired C i j2` by fs[rta_paired_def, rtaDefsTheory.mk_jmp_inst_def] >>
  simp[rta_keep2_pair_def, o2RunKeepBoundaryTheory.keep2_pair_def,
       o2RunKeepBoundaryTheory.keep2_frames_agree_def] >>
  imp_res_tac rta_assert_ghosts >> fs[rtaDefsTheory.mk_jmp_inst_def] >>
  (conj_tac >- gvs[arithmeticTheory.ADD1])
  >- (`~MEM tmp (fn_ir_vars fn)` by
        (`MEM bb' (FST (rtaDefs$rta_transform_function_supply supply fn)).fn_blocks` by metis_tac[] >>
         drule (BETA_RULE o2WalkRtaOriginTheory.rta_walk_function_block_fresh_origin) >> strip_tac >>
         `source = bb` by metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label] >>
         qpat_x_assum `source = bb` SUBST_ALL_TAC >> fs[] >>
         `prefix = prefix' /\ i = i'` by fs[GSYM SNOC_APPEND] >>
         qpat_x_assum `prefix = prefix'` (SUBST_ALL_TAC o SYM) >>
         qpat_x_assum `i = i'` (SUBST_ALL_TAC o SYM) >>
         drule_all o2WalkRtaOriginTheory.rta_walk_rewrite >> strip_tac >>
         gvs[rtaDefsTheory.mk_iszero_inst_def, rtaDefsTheory.mk_assert_inst_def,
             rtaDefsTheory.mk_jmp_inst_def] >>
         drule irSupplyTheory.fresh_ir_var_contract >> strip_tac >>
         fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
            venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >> metis_tac[]) >>
      `op <> cond` by
        (strip_tac >> `MEM tmp (fn_ir_vars fn)` by
           (qpat_x_assum `~MEM tmp (fn_ir_vars fn)` (K ALL_TAC) >>
            `Var tmp = cond` by metis_tac[] >>
            qpat_x_assum `Var tmp = cond` (SUBST_ALL_TAC o SYM) >>
            simp[fn_ir_vars_member] >> qexistsl_tac [`bb`, `i`] >>
            fs[inst_uses_def, operand_vars_def, operand_var_def]) >> fs[]) >>
      `eval_operand cond s = SOME 0w` by metis_tac[] >> simp[]) >>
  `eval_operand cond t = SOME v` by metis_tac[] >>
  `eval_operand cond s = SOME v` by
    (Cases_on `cond` >> fs[eval_operand_def]
     >- (qpat_x_assum `Var _ = op` (SUBST_ALL_TAC o SYM) >>
         `MEM s' (fn_ir_vars fn) /\ MEM s' (fn_ir_vars fn')` by
           (simp[fn_ir_vars_member] >> conj_tac
            >- (qexistsl_tac [`bb`, `i`] >> fs[inst_uses_def, operand_vars_def, operand_var_def]) >>
            qexistsl_tac [`bb'`, `rtaDefs$mk_assert_inst aid (Var s')`] >>
            fs[rtaDefsTheory.mk_assert_inst_def, inst_uses_def, operand_vars_def, operand_var_def] >> metis_tac[MEM]) >>
         fs[o2Keep2StepTheory.keep2_state_lookup] >> metis_tac[]) >>
     fs[o2RunKeepBoundaryTheory.keep2_state_agrees_def] >>
     qpat_x_assum `execution_frame _ = execution_frame _`
       (mp_tac o AP_TERM ``\v:venom_state. v.vs_labels``) >> simp[execution_frame_def]) >>
  metis_tac[]
QED

Triviality rta_keep2_phi_prefix:
  !p x y xs ys. x.inst_opcode <> PHI /\ y.inst_opcode <> PHI ==>
    phi_prefix_length (p ++ x::xs) = phi_prefix_length (p ++ y::ys) /\
    phi_prefix_length (p ++ x::xs) <= LENGTH p /\
    TAKE (phi_prefix_length (p ++ x::xs)) (p ++ x::xs) =
    TAKE (phi_prefix_length (p ++ y::ys)) (p ++ y::ys)
Proof
  Induct >> simp[phi_prefix_length_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> fs[arithmeticTheory.ADD1] >> metis_tac[]
QED

Triviality rta_keep2_entry_shape:
  MEM fn C.ctx_functions /\ wf_function fn /\ ir_supply_inst_ok supply /\
  ir_supply_covers_fn supply fn /\
  fn' = FST (rtaDefs$rta_transform_function_supply supply fn) /\
  MEM b fn'.fn_blocks /\ k = phi_prefix_length b.bb_instructions /\
  k < LENGTH b.bb_instructions /\ j = EL k b.bb_instructions ==>
  ?bb i. MEM bb fn.fn_blocks /\ bb.bb_label = b.bb_label /\
    k = phi_prefix_length bb.bb_instructions /\ k < LENGTH bb.bb_instructions /\
    i = EL k bb.bb_instructions /\
    TAKE k bb.bb_instructions = TAKE k b.bb_instructions /\
    rta_paired C i j /\
    (i = j \/ j.inst_opcode = ISZERO \/
     (?cond pos neg. i.inst_opcode = JNZ /\ i.inst_operands = [cond;Label pos;Label neg] /\
        j.inst_opcode = ASSERT /\ j.inst_operands = [cond]))
Proof
  strip_tac >> `MEM b (FST (rtaDefs$rta_transform_function_supply supply fn)).fn_blocks` by metis_tac[] >>
  drule (BETA_RULE o2WalkRtaOriginTheory.rta_walk_function_block_origin) >> strip_tac
  >- (qexistsl_tac [`source`, `j`] >> fs[rta_paired_def]) >>
  drule_all o2WalkRtaOriginTheory.rta_walk_rewrite >> strip_tac >>
  `!z. MEM z tail /\ z.inst_opcode <> JMP ==> ~MEM z.inst_id (fn_ir_inst_ids fn)` by
    metis_tac[rta_keep2_suffix_ids] >>
  `(HD tail).inst_opcode <> PHI /\ tail <> [] /\ i.inst_opcode <> PHI` by
    fs[rtaDefsTheory.mk_iszero_inst_def, rtaDefsTheory.mk_assert_inst_def] >>
  `phi_prefix_length (prefix ++ [i]) = phi_prefix_length (prefix ++ tail) /\
    phi_prefix_length (prefix ++ [i]) <= LENGTH prefix /\
    TAKE (phi_prefix_length (prefix ++ [i])) (prefix ++ [i]) =
    TAKE (phi_prefix_length (prefix ++ tail)) (prefix ++ tail)` by
    (Cases_on `tail` >> fs[] >> metis_tac[rta_keep2_phi_prefix]) >>
  fs[rtaDefsTheory.mk_iszero_inst_def, rtaDefsTheory.mk_assert_inst_def, rtaDefsTheory.mk_jmp_inst_def] >>
  qpat_x_assum `tail = _` SUBST_ALL_TAC >>
  `k <= LENGTH prefix` by metis_tac[] >>
  qexists_tac `source` >>
  Cases_on `k < LENGTH prefix` >> fs[EL_APPEND_EQN, rta_paired_def] >>
  gvs[] >>
  qpat_x_assum `_ <= LENGTH prefix` (SUBST_ALL_TAC o REWRITE_RULE [GSYM arithmeticTheory.SUB_EQ_0]) >>
  fs[] >> disj2_tac >> qexists_tac `fn` >> simp[] >>
  conj_tac >- metis_tac[MEM_fn_insts, MEM_APPEND, MEM] >>
  first_x_assum (qspec_then `HD (DROP (LENGTH prefix) b.bb_instructions)` mp_tac) >>
  fs[DROP_LENGTH_APPEND] >> metis_tac[MEM_fn_insts, MEM_APPEND, MEM]
QED

Triviality rta_keep2_enter_blocks:
  MEM fn C.ctx_functions /\ wf_function fn /\ ir_supply_inst_ok supply /\
  ir_supply_covers_fn supply fn /\ fn' = FST (rtaDefs$rta_transform_function_supply supply fn) /\
  keep2_state_agrees fn fn' s t /\ s.vs_gas_readings = t.vs_gas_readings /\
  s.vs_inst_idx = t.vs_inst_idx /\ keep2_ghosts fn fn' G tn G' tn' /\
  enters_block fn' t t1 /\ active_inst fn' j t1 ==>
  ?s1 i. enters_block fn s s1 /\ active_inst fn i s1 /\
    keep2_state_agrees fn fn' s1 t1 /\ s1.vs_gas_readings = t1.vs_gas_readings /\
    keep2_ghosts fn fn' (entry_prov fn s G) (entry_taint_vars fn s tn)
      (entry_prov fn' t G') (entry_taint_vars fn' t tn') /\
    rta_paired C i j /\
    (i = j \/ j.inst_opcode = ISZERO \/
     (?cond pos neg. i.inst_opcode = JNZ /\ i.inst_operands = [cond;Label pos;Label neg] /\
        j.inst_opcode = ASSERT /\ j.inst_operands = [cond]))
Proof
  strip_tac >> `wf_function fn'` by metis_tac[rtaSupplyProofsTheory.rta_transform_function_supply_wf_function] >>
  qpat_x_assum `enters_block _ _ _` (strip_assume_tac o REWRITE_RULE [enters_block_def]) >>
  qpat_x_assum `active_inst _ _ _` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  `MEM bb fn'.fn_blocks /\ bb.bb_label = t.vs_current_bb` by metis_tac[lookup_block_MEM, lookup_block_label] >>
  `s_phi.vs_current_bb = t.vs_current_bb` by metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
  qpat_x_assum `t1 = _` SUBST_ALL_TAC >>
  `bb' = bb` by (fs[] >> metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label]) >>
  qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  `?k. k = phi_prefix_length bb.bb_instructions /\ k < LENGTH bb.bb_instructions /\ j = EL k bb.bb_instructions` by
    (qexists_tac `phi_prefix_length bb.bb_instructions` >> fs[]) >>
  drule_all_then strip_assume_tac rta_keep2_entry_shape >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb'` by
    (fs[o2Keep2StepTheory.keep2_state_lookup] >> metis_tac[venomExecProofsTheory.wf_lookup_block]) >>
  `!pinst. MEM pinst (TAKE k bb.bb_instructions) ==>
     (!v. MEM (Var v) pinst.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
     (!v. MEM v pinst.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn'))` by
    (rpt strip_tac >> simp[fn_ir_vars_member] >>
     `MEM pinst bb.bb_instructions /\ MEM pinst bb'.bb_instructions` by
       metis_tac[lowerDloadPtrPhiTheory.phi_prefix_member] >>
     metis_tac[operand_var_in_inst_uses]) >>
  `state_equiv (COMPL (set (fn_ir_vars fn) INTER set (fn_ir_vars fn'))) t s` by
    fs[state_equiv_def,execution_equiv_def,o2Keep2StepTheory.keep2_state_lookup,o2Keep2StepTheory.keep2_state_full_frame] >>
  `EVERY (\inst. inst.inst_opcode = PHI ==>
      !x. MEM (Var x) inst.inst_operands ==> x NOTIN COMPL (set (fn_ir_vars fn) INTER set (fn_ir_vars fn')))
    (TAKE k bb.bb_instructions)` by (simp[EVERY_MEM] >> metis_tac[]) >>
  `eval_phis t (TAKE k bb.bb_instructions) = OK s_phi` by
    metis_tac[simplifyCfgFragmentsTheory.scfg_eval_phis_take_prefix] >>
  drule_all_then strip_assume_tac venomExecProofsTheory.eval_phis_state_equiv >>
  `eval_phis s bb'.bb_instructions = OK s2'` by
    metis_tac[simplifyCfgFragmentsTheory.scfg_eval_phis_take_prefix] >>
  qpat_x_assum `fn' = _` (K ALL_TAC) >>
  `s.vs_prev_bb = t.vs_prev_bb` by fs[o2Keep2StepTheory.keep2_state_lookup] >>
  `keep2_ghosts fn fn' (entry_prov fn s G) (entry_taint_vars fn s tn)
      (entry_prov fn' t G') (entry_taint_vars fn' t tn')` by
    (asm_simp_tac bool_ss [entry_prov_def, entry_taint_vars_def, optionTheory.option_case_def] >>
     ONCE_REWRITE_TAC [ptrPhiUpdateTheory.phis_prov_prefix,ptrPhiUpdateTheory.phis_taint_prefix] >>
     qpat_assum `k = phi_prefix_length bb.bb_instructions` (SUBST1_TAC o SYM) >>
     qpat_assum `k = phi_prefix_length bb'.bb_instructions` (SUBST1_TAC o SYM) >>
     qpat_assum `TAKE k bb'.bb_instructions = TAKE k bb.bb_instructions` SUBST1_TAC >>
     irule keep2_common_phi_ghosts >> metis_tac[]) >>
  qexistsl_tac [`s2' with vs_inst_idx := k`, `i`] >>
  `s2'.vs_current_bb = s.vs_current_bb` by metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
  fs[enters_block_def, active_inst_def] >>
  (conj_tac >- (qexists_tac `bb'` >> fs[o2Keep2StepTheory.keep2_state_lookup])) >>
  `keep2_state_agrees fn fn' s2' s_phi /\ s2'.vs_gas_readings = s_phi.vs_gas_readings` by
    fs[state_equiv_def,execution_equiv_def,o2Keep2StepTheory.keep2_state_lookup,execution_frame_def] >>
  fs[o2Keep2StepTheory.keep2_state_lookup, execution_frame_def, lookup_var_def] >>
  metis_tac[]
QED

Theorem rta_keep2_jmp_partner[local]:
  ^rta_in /\
  ^rta_keep_back stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  j.inst_opcode = JMP /\ ~(^rta_same_inst) /\
  is_terminator j.inst_opcode /\ step_inst fuel C' j t = OK t0 /\
  ~t0.vs_halted /\ enters_block fn' t0 t1 /\ active_inst fn' j2 t1 ==>
  ?stk PG G tn fn i s.
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
    rta_keep2_pair C C' stk PG G tn fn i s stk' PG' (entry_prov fn' t0 G')
      (entry_taint_vars fn' t0 tn') fn' j2 t1
Proof
  strip_tac >> fs[pullback_or_stopped_def, pullback_at_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  qpat_x_assum `rta_keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [rta_keep2_pair_def]) >>
  `~(^rta_same_inst)` by metis_tac[] >>
  drule_all_then strip_assume_tac rta_keep2_changed_position >>
  `?l. j.inst_operands = [Label l]` by
    (Cases_on `t.vs_inst_idx < LENGTH prefix` >> fs[EL_APPEND_EQN] >>
     `t.vs_inst_idx - LENGTH prefix < 3` by decide_tac >>
     `t.vs_inst_idx - LENGTH prefix = 0 \/ t.vs_inst_idx - LENGTH prefix = 1 \/
      t.vs_inst_idx - LENGTH prefix = 2` by decide_tac >>
     gvs[rtaDefsTheory.mk_iszero_inst_def,rtaDefsTheory.mk_assert_inst_def,rtaDefsTheory.mk_jmp_inst_def]) >>
  `?w. eval_operand cond s = SOME w /\ l = if w = 0w then neg' else pos` by metis_tac[] >>
  `t0 = jump_to l t` by
    (qpat_x_assum `step_inst fuel C' j t = OK t0` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs]) >>
  `step_inst fuel C i s = OK (jump_to l s)` by
    (simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >> Cases_on `w = 0w` >> fs[]) >>
  qpat_x_assum `keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2RunKeepBoundaryTheory.keep2_pair_def,
      o2RunKeepBoundaryTheory.keep2_frames_agree_def]) >>
  `MEM fn C.ctx_functions /\ active_inst fn i s` by
    metis_tac[frame_reachable_functions_member,o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
  `wf_function fn` by (fs[o1_ctx_shape_at_def] >> metis_tac[EVERY_MEM,o1_fn_shape_at_def]) >>
  `fn'.fn_name = fn.fn_name` by
    (qpat_x_assum `fn' = fn with fn_blocks := _`
      (mp_tac o AP_TERM ``\f:ir_function. f.fn_name``) >> simp[]) >>
  `MEM fn' C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
  drule_all_then strip_assume_tac rta_keep2_supply >>
  `keep2_state_agrees fn fn' (jump_to l s) t0 /\
    (jump_to l s).vs_gas_readings = t0.vs_gas_readings /\
    (jump_to l s).vs_inst_idx = t0.vs_inst_idx /\ ~(jump_to l s).vs_halted` by
    fs[o2Keep2StepTheory.keep2_state_lookup,jump_to_def,execution_frame_def,lookup_var_def] >>
  drule_all_then strip_assume_tac rta_keep2_enter_blocks >>
  qexistsl_tac [`stk`, `PG`, `entry_prov fn (jump_to l s) G`,
    `entry_taint_vars fn (jump_to l s) tn`, `fn`, `i'`, `s1`] >>
  (conj_tac
  >- (irule frame_reachable_while_block >> simp[] >> qexistsl_tac [`fuel`, `i`, `s`] >>
      simp[is_terminator_def] >> metis_tac[])) >>
  simp[rta_keep2_pair_def,o2RunKeepBoundaryTheory.keep2_pair_def,
    o2RunKeepBoundaryTheory.keep2_frames_agree_def] >> fs[]
QED

Theorem rta_guard_pulls_back:
  ^rta_in ==>
  stop_transfer_prefix (\G tn fn i s. ~decode_stop G tn fn s)
    vs C (rta_paired C) (\fn i. F) (keep2_pair C' (rta_paired C))
Proof
  cheat
QED


Triviality rta_keep2_close_partner:
  ^rta_in /\ active_inst fn' j t /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
  rta_keep2_pair C C' stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  ^rta_keep_back stk' PG' G' tn' fn' j t
Proof
  strip_tac >>
  `keep2_pair C' (rta_paired C) stk PG G tn fn i s stk' PG' G' tn' fn' j t` by
    fs[rta_keep2_pair_def] >>
  `rta_paired C i j /\ keep2_state_agrees fn fn' s t` by
    fs[o2RunKeepBoundaryTheory.keep2_pair_def,o2RunKeepBoundaryTheory.keep2_frames_agree_def] >>
  Cases_on `decode_stop G' tn' fn' t` >>
  fs[pullback_or_stopped_def,pullback_at_def] >-
    metis_tac[keep2_alloc_bound_ok] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[dftContractGasTheory.o1_ctx_shape_wf_functions_at] >>
  `~decode_stop G tn fn s` by metis_tac[guard_of_stop_transfer,rta_guard_pulls_back] >>
  metis_tac[]
QED

Theorem rta_keep2_block_jmp[local]:
  ^rta_in /\
  ^rta_keep_back stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  j.inst_opcode = JMP /\ ~(^rta_same_inst) /\
  is_terminator j.inst_opcode /\ step_inst fuel C' j t = OK t0 /\
  ~t0.vs_halted /\ enters_block fn' t0 t1 /\ active_inst fn' j2 t1 ==>
  ^rta_keep_back stk' PG' (entry_prov fn' t0 G')
    (entry_taint_vars fn' t0 tn') fn' j2 t1
Proof
  strip_tac >> drule_all_then strip_assume_tac rta_keep2_jmp_partner >>
  metis_tac[rta_keep2_close_partner]
QED

Theorem rta_keep2_entry_partner[local]:
  ^rta_in /\ C'.ctx_entry = SOME name /\
  lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn' = SOME lbl /\
  enters_block fn' (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) t /\
  active_inst fn' j t ==>
  ?fn i s.
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
      [] [] FEMPTY entry_taint fn i s /\
    rta_keep2_pair C C' [] [] FEMPTY entry_taint fn i s
      [] [] FEMPTY entry_taint fn' j t
Proof
  strip_tac >>
  `MEM fn' C'.ctx_functions /\ fn'.fn_name = name` by
    metis_tac[lookup_function_MEM, fmpAnalysisPropsTheory.lookup_function_name] >>
  `C.ctx_entry = SOME name` by fs[ctx_pass_stage_def] >>
  drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP_R >>
  qmatch_assum_rename_tac `fn_pass_step rpolicy _ observed supply0 fn out` >>
  `fn'.fn_name = fn.fn_name` by fs[fn_pass_step_def] >>
  `lookup_function name C.ctx_functions = SOME fn` by
    (fs[o1_ctx_shape_at_def,ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def] >>
     metis_tac[o1ScheduleDecompHelpersTheory.lookup_function_member_iff]) >>
  drule_all_then strip_assume_tac rta_keep2_supply >>
  `wf_function fn /\ first_block_no_phi fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)` by
    (fs[o1_ctx_shape_at_def,EVERY_MEM] >> metis_tac[o1_fn_shape_at_def,fn_shape_ok_at_def,EVERY_MEM]) >>
  `fn_entry_label fn = SOME lbl` by metis_tac[o2WalkRtaCfgTheory.rta_walk_graph] >>
  `wf_function fn'` by metis_tac[rtaSupplyProofsTheory.rta_transform_function_supply_wf_function] >>
  qpat_x_assum `enters_block _ _ _` (strip_assume_tac o REWRITE_RULE [enters_block_def]) >>
  qpat_x_assum `active_inst _ _ _` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  `MEM bb fn'.fn_blocks /\ bb.bb_label = lbl` by (fs[] >> metis_tac[lookup_block_MEM,lookup_block_label]) >>
  `s_phi.vs_current_bb = lbl` by
    (drule venomExecProofsTheory.eval_phis_preserves_current_bb >> simp[]) >>
  qpat_x_assum `t = _` SUBST_ALL_TAC >>
  `bb' = bb` by (fs[] >> metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label]) >>
  qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  `?k. k = phi_prefix_length bb.bb_instructions /\ k < LENGTH bb.bb_instructions /\ j = EL k bb.bb_instructions` by
    (qexists_tac `phi_prefix_length bb.bb_instructions` >> fs[]) >>
  drule_all_then strip_assume_tac rta_keep2_entry_shape >>
  `MEM (HD fn.fn_blocks) fn.fn_blocks /\ (HD fn.fn_blocks).bb_label = lbl` by
    (fs[fn_entry_label_def,entry_block_def] >> Cases_on `fn.fn_blocks` >> fs[]) >>
  `bb' = HD fn.fn_blocks` by metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label] >>
  `phi_prefix_length bb'.bb_instructions = 0` by
    (qpat_assum `bb' = HD fn.fn_blocks` SUBST1_TAC >>
     qpat_assum `first_block_no_phi fn` (mp_tac o REWRITE_RULE [first_block_no_phi_def]) >>
     Cases_on `(HD fn.fn_blocks).bb_instructions` >> fs[phi_prefix_length_def] >> metis_tac[]) >>
  `k = 0` by metis_tac[] >>
  `lookup_block lbl fn.fn_blocks = SOME bb'` by metis_tac[venomExecProofsTheory.wf_lookup_block] >>
  `s_phi = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` by
    fs[analysisSimProofsBaseTheory.phi_prefix_length_zero_eval_phis_ok] >>
  `fn' = fn with fn_blocks := fn'.fn_blocks` by
    (qpat_assum `fn' = FST _` SUBST1_TAC >>
     simp[rtaDefsTheory.rta_transform_function_supply_def] >>
     Cases_on `rta_transform_blocks_supply fn supply fn.fn_blocks` >> simp[]) >>
  qexistsl_tac [`fn`, `i`, `s_phi with vs_inst_idx := 0`] >>
  (conj_tac >-
    (irule frame_reachable_while_entry >>
     fs[enters_block_def,active_inst_def] >>
     (conj_tac >- (qexists_tac `bb'` >> fs[])) >>
     qexistsl_tac [`bb'`, `s_phi`] >>
     fs[analysisSimProofsBaseTheory.phi_prefix_length_zero_eval_phis_ok] >>
     metis_tac[venomExecProofsTheory.wf_lookup_block])) >>
  fs[rta_keep2_pair_def,o2RunKeepBoundaryTheory.keep2_pair_def,
     o2RunKeepBoundaryTheory.keep2_frames_agree_def,o2RunKeepBoundaryTheory.keep2_state_agrees_def,
     o2RunKeepBoundaryTheory.keep2_ghosts_def,entry_taint_def,op_taint_def,active_inst_def,rta_paired_def] >>
  metis_tac[]
QED

Theorem rta_keep2_entry[local]:
  ^rta_in /\ C'.ctx_entry = SOME name /\
  lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn' = SOME lbl /\
  enters_block fn' (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) t /\
  active_inst fn' j t ==>
  ^rta_keep_back [] [] FEMPTY entry_taint fn' j t
Proof
  strip_tac >> drule_all_then strip_assume_tac
    (INST_TYPE [alpha |-> ``:(num # num) option``, beta |-> ``:num # num``]
      rta_keep2_entry_partner) >>
  metis_tac[rta_keep2_close_partner]
QED

Triviality rta_keep2_matched_inst:
  ^rta_in /\ frame_reachable F vs C stk PG G tn fn i s /\
  keep2_pair C' (rta_paired C) stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  ^rta_same_inst ==>
  i = j
Proof
  strip_tac >>
  `MEM fn C.ctx_functions /\ active_inst fn i s` by
    metis_tac[frame_reachable_functions_member,o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
  fs[o2RunKeepBoundaryTheory.keep2_pair_def,o2RunKeepBoundaryTheory.keep2_frames_agree_def] >>
  `fn'.fn_name = fn.fn_name` by
    (qpat_assum `fn' = fn with fn_blocks := _`
      (mp_tac o AP_TERM ``\f:ir_function. f.fn_name``) >> simp[]) >>
  `g = fn` by
    (fs[o1_ctx_shape_at_def,ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def] >>
     drule o1ScheduleDecompHelpersTheory.lookup_function_member_iff >>
     disch_then (fn th => mp_tac (Q.SPECL [`fn.fn_name`, `g`] th) >>
                   mp_tac (Q.SPECL [`fn.fn_name`, `fn`] th)) >> simp[]) >>
  `MEM i (fn_insts fn) /\ MEM j (fn_insts fn)` by
    metis_tac[active_inst_def,MEM_fn_insts,EL_MEM] >>
  `wf_function fn` by (fs[o1_ctx_shape_at_def] >> metis_tac[EVERY_MEM,o1_fn_shape_at_def]) >>
  `!a z. MEM z (fn_insts a) ==> MEM z.inst_id (fn_ir_inst_ids a)` by
    (simp[unitLabelMapIdentityTheory.fn_insts_MEM,fn_ir_inst_ids_def,block_ir_inst_ids_def,MEM_FLAT,MEM_MAP] >> metis_tac[MEM_MAP]) >>
  fs[rta_paired_def]
  >- metis_tac[fn_insts_id_unique,wf_function_def] >>
  `ALL_DISTINCT (FLAT (MAP fn_ir_inst_ids C.ctx_functions))` by
    fs[o1_ctx_shape_at_def,o1FnScheduleDecompHelpersTheory.ctx_inst_ids_distinct_ir_ids] >>
  metis_tac[venomFnInstsProofsTheory.all_distinct_flat_map_unique]
QED

Triviality rta_keep2_next_shape:
  MEM fn C.ctx_functions /\ wf_function fn /\ ir_supply_inst_ok supply /\
  ir_supply_covers_fn supply fn /\
  fn' = FST (rtaDefs$rta_transform_function_supply supply fn) /\
  MEM b fn'.fn_blocks /\ MEM bb fn.fn_blocks /\ bb.bb_label = b.bb_label /\
  k < LENGTH bb.bb_instructions /\ SUC l < LENGTH b.bb_instructions /\
  EL k bb.bb_instructions = i /\ EL l b.bb_instructions = i /\
  ~is_terminator i.inst_opcode /\ j = EL (SUC l) b.bb_instructions ==>
  ?i2. SUC k < LENGTH bb.bb_instructions /\ i2 = EL (SUC k) bb.bb_instructions /\
    rta_paired C i2 j /\
    (i2 = j \/ j.inst_opcode = ISZERO \/
     (?cond pos neg. i2.inst_opcode = JNZ /\ i2.inst_operands = [cond;Label pos;Label neg] /\
        j.inst_opcode = ASSERT /\ j.inst_operands = [cond]))
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\inst. inst.inst_id) bb.bb_instructions)` by
    metis_tac[dftCorrectnessTheory.bb_inst_ids_distinct] >>
  `MEM b (FST (rtaDefs$rta_transform_function_supply supply fn)).fn_blocks` by metis_tac[] >>
  drule (BETA_RULE o2WalkRtaOriginTheory.rta_walk_function_block_origin) >> strip_tac >>
  `source = bb` by metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label] >>
  qpat_x_assum `source = bb` SUBST_ALL_TAC
  >- (`k = l` by (irule mmCorrectnessProofsTheory.all_distinct_inst_id_idx >> qexists_tac `bb.bb_instructions` >> fs[]) >>
      qexists_tac `j` >> fs[rta_paired_def]) >>
  `!z. MEM z tail /\ z.inst_opcode <> JMP ==> ~MEM z.inst_id (fn_ir_inst_ids fn)` by
    metis_tac[rta_keep2_suffix_ids] >>
  `MEM i.inst_id (fn_ir_inst_ids fn)` by
    (simp[fn_ir_inst_ids_def,block_ir_inst_ids_def,MEM_FLAT,MEM_MAP] >>
     metis_tac[EL_MEM,MEM_MAP]) >>
  `l < LENGTH prefix` by
    (Cases_on `l < LENGTH prefix` >> simp[] >>
     `MEM i tail` by
       (fs[EL_APPEND_EQN] >> `l - LENGTH prefix < LENGTH tail` by decide_tac >> metis_tac[EL_MEM]) >>
     `i.inst_opcode <> JMP` by (strip_tac >> fs[is_terminator_def]) >>
     metis_tac[]) >>
  `EL l bb.bb_instructions = i /\ l < LENGTH bb.bb_instructions` by fs[EL_APPEND_EQN] >>
  `k = l` by (irule mmCorrectnessProofsTheory.all_distinct_inst_id_idx >> qexists_tac `bb.bb_instructions` >> fs[]) >>
  drule_all o2WalkRtaOriginTheory.rta_walk_rewrite >> strip_tac >>
  qexists_tac `EL (SUC k) bb.bb_instructions` >>
  Cases_on `SUC l < LENGTH prefix` >> fs[EL_APPEND_EQN,rta_paired_def] >>
  `SUC l = LENGTH prefix` by decide_tac >>
  gvs[rtaDefsTheory.mk_iszero_inst_def,rtaDefsTheory.mk_assert_inst_def] >>
  disj2_tac >> qexists_tac `fn` >> simp[] >>
  (conj_tac >- metis_tac[MEM_fn_insts,MEM_APPEND,MEM]) >>
  qpat_x_assum `!z. _ ==> ~MEM z.inst_id (fn_ir_inst_ids fn)`
    (qspec_then `HD (DROP (LENGTH prefix) b.bb_instructions)` mp_tac) >>
  fs[DROP_LENGTH_APPEND]
QED

Triviality rta_keep2_matched_ghosts:
  keep2_ghosts fn fn' G tn G' tn' /\ i.inst_opcode <> DRET /\
  (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
  execution_frame s = execution_frame t /\ execution_frame s1 = execution_frame t1 /\
  (!v. MEM v i.inst_outputs ==> lookup_var v s1 = lookup_var v t1) /\
  (!op. MEM op i.inst_operands ==> eval_operand op t = eval_operand op s /\
    op_prov G' op = op_prov G op /\ op_taint tn' op = op_taint tn op) ==>
  keep2_ghosts fn fn' (step_prov PG G i s1) (step_taint i s s1 tn)
    (step_prov PG G' i t1) (step_taint i t t1 tn')
Proof
  strip_tac >>
  `tn' with t_var := FEMPTY = tn with t_var := FEMPTY` by fs[o2RunKeepBoundaryTheory.keep2_ghosts_def] >>
  `out_prov PG G' i t1 = out_prov PG G i s1` by
    (mp_tac (Q.INST [`j` |-> `i`,`f` |-> `\op. op`] o2Keep2StepTheory.keep2_out_prov) >> fs[]) >>
  `out_taint tn' i t = out_taint tn i s /\
    step_taint i t t1 tn' with t_var := FEMPTY = step_taint i s s1 tn with t_var := FEMPTY` by
    (mp_tac (Q.INST [`j` |-> `i`,`f` |-> `\op. op`] o2Keep2StepTheory.keep2_taint_step) >> fs[]) >>
  fs[o2RunKeepBoundaryTheory.keep2_ghosts_def,step_prov_def,o1FrameLockstepTheory.FLOOKUP_set_prov] >>
  rpt strip_tac >> fs[step_taint_def,o2Keep2StepTheory.FLOOKUP_set_var_taint,op_taint_def] >>
  metis_tac[]
QED

Triviality rta_keep2_matched_step:
  MEM i (fn_insts fn) /\ MEM i (fn_insts fn') /\ no_dret fn /\
  keep2_state_agrees fn fn' s t /\ s.vs_gas_readings = t.vs_gas_readings /\
  keep2_ghosts fn fn' G tn G' tn' /\ i.inst_opcode <> INVOKE /\
  step_inst fuel C' i t = OK t1 ==>
  ?s1. step_inst fuel C i s = OK s1 /\
    keep2_state_agrees fn fn' s1 t1 /\ execution_frame s1 = execution_frame t1 /\
    s1.vs_gas_readings = t1.vs_gas_readings /\
    keep2_ghosts fn fn' (step_prov PG G i s1) (step_taint i s s1 tn)
      (step_prov PG G' i t1) (step_taint i t t1 tn')
Proof
  strip_tac >>
  `!v. MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs ==>
        MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')` by
    (fs[unitLabelMapIdentityTheory.fn_insts_MEM,fn_ir_vars_member] >>
     metis_tac[operand_var_in_inst_uses]) >>
  `step_inst fuel C i t = OK t1` by metis_tac[step_inst_non_invoke] >>
  `result_equiv (COMPL (set (fn_ir_vars fn) INTER set (fn_ir_vars fn')))
      (result_idx_zero (step_inst fuel C i s)) (result_idx_zero (OK t1))` by
    (qpat_assum `step_inst fuel C i t = OK t1` (SUBST1_TAC o SYM) >>
     irule o2Keep2StepTheory.keep2_step_result >> simp[]) >>
  drule_then assume_tac keep2_idx_result >>
  Cases_on `step_inst fuel C i s` >> fs[o2RunAssignElimTheory.keep2_result_rel_def] >>
  drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) o2Keep2StepTheory.keep2_result_full_frame >>
  fs[] >>
  `execution_frame s = execution_frame t` by metis_tac[o2Keep2StepTheory.keep2_state_full_frame] >>
  irule rta_keep2_matched_ghosts >> fs[dretDesugarDefsTheory.no_dret_def,o2Keep2StepTheory.keep2_state_lookup] >>
  rpt strip_tac >> Cases_on `op` >>
  fs[eval_operand_def,op_prov_def,op_taint_def,o2RunKeepBoundaryTheory.keep2_ghosts_def,execution_frame_def] >>
  metis_tac[]
QED

Theorem rta_keep2_next_partner[local]:
  ^rta_in /\
  ^rta_keep_back stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  (MEM j.inst_opcode [ISZERO; ASSERT] ==> ^rta_same_inst) /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ?stk PG G tn fn i s.
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
    rta_keep2_pair C C' stk PG G tn fn i s stk' PG' (step_prov PG' G' j t1)
      (step_taint j t t1 tn') fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> fs[pullback_or_stopped_def,pullback_at_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  qpat_x_assum `rta_keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [rta_keep2_pair_def]) >>
  `^rta_same_inst` by
    (CCONTR_TAC >> drule_all_then strip_assume_tac rta_keep2_changed_position >>
     `t.vs_inst_idx - LENGTH prefix < 3` by fs[] >>
     `t.vs_inst_idx - LENGTH prefix = 0 \/ t.vs_inst_idx - LENGTH prefix = 1 \/
       t.vs_inst_idx - LENGTH prefix = 2` by decide_tac >>
     gvs[EL_APPEND_EQN,rtaDefsTheory.mk_iszero_inst_def,rtaDefsTheory.mk_assert_inst_def,
         rtaDefsTheory.mk_jmp_inst_def,is_terminator_def]) >>
  `i = j` by metis_tac[rta_keep2_matched_inst] >>
  qpat_x_assum `i = j` SUBST_ALL_TAC >>
  qpat_x_assum `keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2RunKeepBoundaryTheory.keep2_pair_def,
      o2RunKeepBoundaryTheory.keep2_frames_agree_def]) >>
  `MEM fn C.ctx_functions /\ active_inst fn j s` by
    metis_tac[frame_reachable_functions_member,o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
  `wf_function fn /\ no_dret fn` by (fs[o1_ctx_shape_at_def] >> metis_tac[EVERY_MEM,o1_fn_shape_at_def]) >>
  `fn'.fn_name = fn.fn_name` by
    (qpat_assum `fn' = fn with fn_blocks := _` (mp_tac o AP_TERM ``\f:ir_function. f.fn_name``) >> simp[]) >>
  `MEM fn' C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
  drule_all_then strip_assume_tac rta_keep2_supply >>
  `wf_function fn'` by metis_tac[rtaSupplyProofsTheory.rta_transform_function_supply_wf_function] >>
  `MEM j (fn_insts fn) /\ MEM j (fn_insts fn')` by metis_tac[active_inst_def,MEM_fn_insts,EL_MEM] >>
  qpat_x_assum `PG = PG'` SUBST_ALL_TAC >>
  drule_all_then (strip_assume_tac o Q.SPECL [`PG'`,`C`]) rta_keep2_matched_step >>
  `step_inst_base j s = OK s1 /\ step_inst_base j t = OK t1` by metis_tac[step_inst_non_invoke] >>
  `s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb` by
    (mp_tac (Q.SPECL [`j`,`s`,`s1`] venomInstProofs1Theory.step_inst_base_preserves_all) >>
     mp_tac (Q.SPECL [`j`,`t`,`t1`] venomInstProofs1Theory.step_inst_base_preserves_all) >> simp[]) >>
  `s.vs_current_bb = t.vs_current_bb` by fs[o2Keep2StepTheory.keep2_state_lookup] >>
  qpat_x_assum `active_inst fn j s` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  qpat_x_assum `active_inst fn' j t` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  qpat_x_assum `active_inst fn' j2 _` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  `bb'' = bb'` by (fs[] >> metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label]) >>
  qpat_x_assum `bb'' = bb'` SUBST_ALL_TAC >>
  `bb.bb_label = bb'.bb_label /\ SUC t.vs_inst_idx < LENGTH bb'.bb_instructions /\
    EL (SUC t.vs_inst_idx) bb'.bb_instructions = j2` by fs[] >>
  mp_tac (Q.INST [`b` |-> `bb'`,`k` |-> `s.vs_inst_idx`,`l` |-> `t.vs_inst_idx`,
    `i` |-> `j`,`j` |-> `j2`] rta_keep2_next_shape) >>
  (impl_tac >- asm_simp_tac bool_ss []) >> strip_tac >>
  qexistsl_tac [`stk`,`PG'`,`step_prov PG' G j s1`,`step_taint j s s1 tn`,
    `fn`,`i2`,`s1 with vs_inst_idx := SUC s.vs_inst_idx`] >>
  (conj_tac >-
    (irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
     simp[active_inst_def] >> metis_tac[])) >>
  fs[rta_keep2_pair_def,o2RunKeepBoundaryTheory.keep2_pair_def,
     o2RunKeepBoundaryTheory.keep2_frames_agree_def,o2Keep2StepTheory.keep2_state_lookup,
     execution_frame_def,lookup_var_def,active_inst_def] >>
  metis_tac[]
QED

Theorem rta_keep2_next[local]:
  ^rta_in /\
  ^rta_keep_back stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  (MEM j.inst_opcode [ISZERO; ASSERT] ==> ^rta_same_inst) /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ^rta_keep_back stk' PG' (step_prov PG' G' j t1)
    (step_taint j t t1 tn') fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> drule_all_then strip_assume_tac rta_keep2_next_partner >>
  metis_tac[rta_keep2_close_partner]
QED

Theorem rta_keep2_block_partner[local]:
  ^rta_in /\
  ^rta_keep_back stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  (j.inst_opcode = JMP ==> ^rta_same_inst) /\
  is_terminator j.inst_opcode /\ step_inst fuel C' j t = OK t0 /\
  ~t0.vs_halted /\ enters_block fn' t0 t1 /\ active_inst fn' j2 t1 ==>
  ?stk PG G tn fn i s.
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
    rta_keep2_pair C C' stk PG G tn fn i s stk' PG' (entry_prov fn' t0 G')
      (entry_taint_vars fn' t0 tn') fn' j2 t1
Proof
  strip_tac >> fs[pullback_or_stopped_def,pullback_at_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  qpat_x_assum `rta_keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [rta_keep2_pair_def]) >>
  `^rta_same_inst` by
    (CCONTR_TAC >> drule_all_then strip_assume_tac rta_keep2_changed_position >>
     `t.vs_inst_idx - LENGTH prefix < 3` by fs[] >>
     `t.vs_inst_idx - LENGTH prefix = 0 \/ t.vs_inst_idx - LENGTH prefix = 1 \/
       t.vs_inst_idx - LENGTH prefix = 2` by decide_tac >>
     gvs[EL_APPEND_EQN,rtaDefsTheory.mk_iszero_inst_def,rtaDefsTheory.mk_assert_inst_def,
         rtaDefsTheory.mk_jmp_inst_def,is_terminator_def]) >>
  `i = j` by metis_tac[rta_keep2_matched_inst] >>
  qpat_x_assum `i = j` SUBST_ALL_TAC >>
  qpat_x_assum `keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2RunKeepBoundaryTheory.keep2_pair_def,
      o2RunKeepBoundaryTheory.keep2_frames_agree_def]) >>
  `MEM fn C.ctx_functions /\ active_inst fn j s` by
    metis_tac[frame_reachable_functions_member,o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
  `wf_function fn /\ no_dret fn` by (fs[o1_ctx_shape_at_def] >> metis_tac[EVERY_MEM,o1_fn_shape_at_def]) >>
  `fn'.fn_name = fn.fn_name` by
    (qpat_assum `fn' = fn with fn_blocks := _` (mp_tac o AP_TERM ``\f:ir_function. f.fn_name``) >> simp[]) >>
  `MEM fn' C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
  drule_all_then strip_assume_tac rta_keep2_supply >>
  `wf_function fn'` by metis_tac[rtaSupplyProofsTheory.rta_transform_function_supply_wf_function] >>
  `j.inst_opcode <> INVOKE` by
    (qpat_x_assum `is_terminator j.inst_opcode` mp_tac >> Cases_on `j.inst_opcode` >> simp[is_terminator_def]) >>
  `MEM j (fn_insts fn) /\ MEM j (fn_insts fn')` by metis_tac[active_inst_def,MEM_fn_insts,EL_MEM] >>
  qpat_x_assum `PG = PG'` SUBST_ALL_TAC >>
  drule_all_then (strip_assume_tac o Q.SPECL [`PG'`,`C`]) rta_keep2_matched_step >>
  rename1 `step_inst fuel C j s = OK s0` >>
  `step_inst_base j s = OK s0 /\ step_inst_base j t = OK t0` by metis_tac[step_inst_non_invoke] >>
  `s0.vs_inst_idx = t0.vs_inst_idx /\ ~s0.vs_halted` by
    (fs[execution_frame_def] >> metis_tac[instIdxIndepTheory.terminator_OK_inst_idx_0]) >>
  qpat_x_assum `keep2_ghosts fn fn' (step_prov _ _ _ _) _ _ _` (K ALL_TAC) >>
  drule_all_then strip_assume_tac rta_keep2_enter_blocks >>
  rename1 `enters_block fn s0 s2` >>
  rename1 `active_inst fn i2 s2` >>
  qexistsl_tac [`stk`,`PG'`,`entry_prov fn s0 G`,`entry_taint_vars fn s0 tn`,`fn`,`i2`,`s2`] >>
  (conj_tac >-
    (irule frame_reachable_while_block >> simp[] >> qexistsl_tac [`fuel`,`j`,`s`] >> simp[])) >>
  simp[rta_keep2_pair_def,o2RunKeepBoundaryTheory.keep2_pair_def,
    o2RunKeepBoundaryTheory.keep2_frames_agree_def] >> fs[]
QED

Theorem rta_keep2_block[local]:
  ^rta_in /\
  ^rta_keep_back stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  (j.inst_opcode = JMP ==> ^rta_same_inst) /\
  is_terminator j.inst_opcode /\ step_inst fuel C' j t = OK t0 /\
  ~t0.vs_halted /\ enters_block fn' t0 t1 /\ active_inst fn' j2 t1 ==>
  ^rta_keep_back stk' PG' (entry_prov fn' t0 G')
    (entry_taint_vars fn' t0 tn') fn' j2 t1
Proof
  strip_tac >> drule_all_then strip_assume_tac rta_keep2_block_partner >>
  metis_tac[rta_keep2_close_partner]
QED

Theorem rta_keep2_call_partner[local]:
  ^rta_in /\
  ^rta_keep_back stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  j.inst_opcode = INVOKE /\ decode_invoke j = SOME (nm,ops') /\
  lookup_function nm C'.ctx_functions = SOME child' /\
  eval_operands ops' t = SOME args /\ setup_callee child' args t = SOME cs /\
  enters_block child' cs t1 /\ active_inst child' j2 t1 ==>
  ?stk PG G tn fn i s.
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
    rta_keep2_pair C C' stk PG G tn fn i s
      (<| cf_fn := fn'; cf_inst := j; cf_state := t; cf_params := PG'; cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
      (MAP (op_prov G') ops') FEMPTY (tn' with t_var := FEMPTY) child' j2 t1
Proof
  strip_tac >> fs[pullback_or_stopped_def,pullback_at_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  qpat_x_assum `rta_keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [rta_keep2_pair_def]) >>
  `^rta_same_inst` by
    (CCONTR_TAC >> drule_all_then strip_assume_tac rta_keep2_changed_position >>
     `t.vs_inst_idx - LENGTH prefix < 3` by fs[] >>
     `t.vs_inst_idx - LENGTH prefix = 0 \/ t.vs_inst_idx - LENGTH prefix = 1 \/
       t.vs_inst_idx - LENGTH prefix = 2` by decide_tac >>
     gvs[EL_APPEND_EQN,rtaDefsTheory.mk_iszero_inst_def,rtaDefsTheory.mk_assert_inst_def,
         rtaDefsTheory.mk_jmp_inst_def]) >>
  `i = j` by metis_tac[rta_keep2_matched_inst] >>
  qpat_x_assum `i = j` SUBST_ALL_TAC >>
  qpat_x_assum `keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2RunKeepBoundaryTheory.keep2_pair_def,
      o2RunKeepBoundaryTheory.keep2_frames_agree_def]) >>
  `active_inst fn j s` by metis_tac[o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
  `MEM j (fn_insts fn) /\ MEM j (fn_insts fn')` by metis_tac[active_inst_def,MEM_fn_insts,EL_MEM] >>
  `!v. MEM (Var v) ops' ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')` by
    (rpt strip_tac >> `MEM (Var v) j.inst_operands` by metis_tac[MEM_EL,lowerDloadPtrStaticTheory.decode_invoke_arg_var_mem] >>
     fs[unitLabelMapIdentityTheory.fn_insts_MEM,fn_ir_vars_member] >> metis_tac[operand_var_in_inst_uses]) >>
  `eval_operands ops' s = SOME args` by
    (`eval_operands ops' s = eval_operands ops' t` by
       (irule eval_operands_agree >> rpt strip_tac >> Cases_on `op` >>
        fs[eval_operand_def,o2Keep2StepTheory.keep2_state_lookup] >> metis_tac[]) >> fs[]) >>
  `MAP (op_prov G) ops' = MAP (op_prov G') ops'` by
    (simp[MAP_EQ_f] >> rpt strip_tac >> Cases_on `e` >>
     fs[op_prov_def,o2RunKeepBoundaryTheory.keep2_ghosts_def] >> metis_tac[]) >>
  `MEM child' C'.ctx_functions /\ child'.fn_name = nm` by
    metis_tac[lookup_function_MEM,fmpAnalysisPropsTheory.lookup_function_name] >>
  drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP_R >>
  rename1 `MEM child C.ctx_functions` >>
  `child'.fn_name = child.fn_name` by fs[fn_pass_step_def] >>
  `lookup_function nm C.ctx_functions = SOME child` by
    (fs[o1_ctx_shape_at_def,ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def] >>
     metis_tac[o1ScheduleDecompHelpersTheory.lookup_function_member_iff]) >>
  drule_all_then strip_assume_tac rta_keep2_supply >>
  `wf_function child /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts child)` by
    (fs[o1_ctx_shape_at_def,EVERY_MEM] >> metis_tac[o1_fn_shape_at_def,fn_shape_ok_at_def,EVERY_MEM]) >>
  `fn_entry_label child' = fn_entry_label child` by metis_tac[o2WalkRtaCfgTheory.rta_walk_graph] >>
  `setup_callee child args s = SOME cs` by
    metis_tac[o1PassLiftTheory.setup_callee_execution_frame,o2Keep2StepTheory.keep2_state_full_frame] >>
  `child' = child with fn_blocks := child'.fn_blocks` by
    (qpat_assum `child' = FST _` SUBST1_TAC >> simp[rtaDefsTheory.rta_transform_function_supply_def] >>
     Cases_on `rta_transform_blocks_supply child supply child.fn_blocks` >> simp[]) >>
  `keep2_state_agrees child child' cs cs` by simp[o2Keep2StepTheory.keep2_state_lookup] >>
  `keep2_ghosts child child' FEMPTY (tn with t_var := FEMPTY) FEMPTY (tn' with t_var := FEMPTY)` by
    fs[o2RunKeepBoundaryTheory.keep2_ghosts_def,op_taint_def] >>
  mp_tac (Q.INST [`fn` |-> `child`, `fn'` |-> `child'`, `s` |-> `cs`, `t` |-> `cs`,
    `G` |-> `FEMPTY`, `G'` |-> `FEMPTY`, `tn` |-> `tn with t_var := FEMPTY`,
    `tn'` |-> `tn' with t_var := FEMPTY`, `j` |-> `j2`] rta_keep2_enter_blocks) >>
  (impl_tac >- fs[o2RunKeepBoundaryTheory.keep2_ghosts_def,op_taint_def]) >> strip_tac >>
  qexistsl_tac [`<|cf_fn := fn;cf_inst := j;cf_state := s;cf_params := PG;cf_prov := G;cf_tvar := tn.t_var|> :: stk`,
    `MAP (op_prov G) ops'`,`FEMPTY`,`tn with t_var := FEMPTY`,`child`,`i`,`s1`] >>
  (conj_tac >-
    (irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >>
     simp[] >> metis_tac[])) >>
  fs[rta_keep2_pair_def,o2RunKeepBoundaryTheory.keep2_pair_def,
     o2RunKeepBoundaryTheory.keep2_frames_agree_def,o2RunKeepBoundaryTheory.keep2_ghosts_def,op_taint_def] >> metis_tac[]
QED

Theorem rta_keep2_call[local]:
  ^rta_in /\
  ^rta_keep_back stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  j.inst_opcode = INVOKE /\ decode_invoke j = SOME (nm,ops') /\
  lookup_function nm C'.ctx_functions = SOME child' /\
  eval_operands ops' t = SOME args /\ setup_callee child' args t = SOME cs /\
  enters_block child' cs t1 /\ active_inst child' j2 t1 ==>
  ^rta_keep_back
    (<| cf_fn := fn'; cf_inst := j; cf_state := t; cf_params := PG'; cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
    (MAP (op_prov G') ops') FEMPTY (tn' with t_var := FEMPTY) child' j2 t1
Proof
  strip_tac >> drule_all_then strip_assume_tac rta_keep2_call_partner >>
  metis_tac[rta_keep2_close_partner]
QED

Triviality rta_keep2_unchanged_opcode:
  fn' = FST (rtaDefs$rta_transform_function_supply supply fn) /\ MEM j (fn_insts fn') /\
  ~MEM j.inst_opcode [ISZERO; ASSERT; JMP] ==> MEM j (fn_insts fn)
Proof
  rw[unitLabelMapIdentityTheory.fn_insts_MEM] >>
  drule_then strip_assume_tac (BETA_RULE o2WalkRtaOriginTheory.rta_walk_function_block_origin)
  >- metis_tac[] >>
  drule_all_then strip_assume_tac o2WalkRtaOriginTheory.rta_walk_rewrite >>
  gvs[MEM_APPEND,rtaDefsTheory.mk_iszero_inst_def,rtaDefsTheory.mk_assert_inst_def,
     rtaDefsTheory.mk_jmp_inst_def] >> qexists_tac `source` >> simp[]
QED

Theorem rta_keep2_return_partner[local]:
  ^rta_in /\
  ^rta_keep_back (f'::stk') PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  step_inst fuel C' j t = IntRet ret e' /\
  bind_outputs f'.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f'.cf_state e')) = SOME t1 /\
  active_inst f'.cf_fn j2 (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) ==>
  ?stk PG G tn fn i s.
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
    rta_keep2_pair C C' stk PG G tn fn i s stk' f'.cf_params
      (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
      (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
      f'.cf_fn j2 (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)
Proof
  strip_tac >> fs[pullback_or_stopped_def,pullback_at_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  qpat_x_assum `rta_keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [rta_keep2_pair_def]) >>
  `j.inst_opcode <> INVOKE` by metis_tac[step_inst_intret_not_invoke] >>
  `step_inst_base j t = IntRet ret e'` by metis_tac[step_inst_non_invoke] >>
  `~MEM j.inst_opcode [ISZERO;ASSERT;JMP]` by
    (drule_then strip_assume_tac opcodeClassTheory.step_inst_base_intret_opcodes >> simp[]) >>
  `^rta_same_inst` by
    (CCONTR_TAC >> drule_all_then strip_assume_tac rta_keep2_changed_position >>
     `t.vs_inst_idx - LENGTH prefix < 3` by fs[] >>
     `t.vs_inst_idx - LENGTH prefix = 0 \/ t.vs_inst_idx - LENGTH prefix = 1 \/
       t.vs_inst_idx - LENGTH prefix = 2` by decide_tac >>
     gvs[EL_APPEND_EQN,rtaDefsTheory.mk_iszero_inst_def,rtaDefsTheory.mk_assert_inst_def,
         rtaDefsTheory.mk_jmp_inst_def]) >>
  `i = j` by metis_tac[rta_keep2_matched_inst] >>
  qpat_x_assum `i = j` SUBST_ALL_TAC >>
  qpat_x_assum `keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2RunKeepBoundaryTheory.keep2_pair_def,
      o2RunKeepBoundaryTheory.keep2_frames_agree_def]) >>
  namedCases_on `stk` ["", "f rest"] >> fs[] >>
  `MEM fn C.ctx_functions /\ MEM f.cf_fn C.ctx_functions /\ active_inst fn j s` by
    (drule_then strip_assume_tac frame_reachable_functions_member >> fs[] >>
     metis_tac[o1LowerDloadGhostTheory.frame_reachable_active_inst]) >>
  `EVERY wf_function C.ctx_functions` by metis_tac[dftContractGasTheory.o1_ctx_shape_wf_functions_at] >>
  `wf_function f.cf_fn` by metis_tac[EVERY_MEM] >>
  `active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE` by
    (drule_then (drule_then strip_assume_tac) frameRawProjectionTheory.frame_reachable_prefix_stack >>
     fs[frameRawProjectionTheory.matched_prefix_stack_def]) >>
  `MEM j (fn_insts fn) /\ MEM j (fn_insts fn')` by metis_tac[active_inst_def,MEM_fn_insts,EL_MEM] >>
  `!v. MEM (Var v) j.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')` by
    (fs[unitLabelMapIdentityTheory.fn_insts_MEM,fn_ir_vars_member] >> metis_tac[operand_var_in_inst_uses]) >>
  `step_inst fuel C j t = IntRet ret e'` by metis_tac[step_inst_non_invoke] >>
  `result_equiv (COMPL (set (fn_ir_vars fn) INTER set (fn_ir_vars fn')))
       (result_idx_zero (step_inst fuel C j s)) (result_idx_zero (IntRet ret e'))` by
    (qpat_assum `step_inst fuel C j t = IntRet ret e'` (SUBST1_TAC o SYM) >>
     irule o2Keep2StepTheory.keep2_step_result >> simp[]) >>
  drule_then assume_tac keep2_idx_result >>
  Cases_on `step_inst fuel C j s` >> fs[o2RunAssignElimTheory.keep2_result_rel_def] >>
  drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) o2Keep2StepTheory.keep2_result_full_frame >> fs[] >>
  qpat_x_assum `i = ret` SUBST_ALL_TAC >>
  rename1 `step_inst fuel C j s = IntRet ret e` >>
  `execution_frame e = execution_frame e'` by fs[execution_frame_def] >>
  `f'.cf_fn.fn_name = f.cf_fn.fn_name` by
    (qpat_assum `f'.cf_fn = f.cf_fn with fn_blocks := _`
       (mp_tac o AP_TERM ``\g:ir_function. g.fn_name``) >> simp[]) >>
  `MEM f'.cf_fn C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `?supply. f'.cf_fn = FST (rtaDefs$rta_transform_function_supply supply f.cf_fn) /\
     ir_supply_inst_ok supply /\ ir_supply_covers_fn supply f.cf_fn` by metis_tac[rta_keep2_supply] >>
  `wf_function f'.cf_fn` by metis_tac[rtaSupplyProofsTheory.rta_transform_function_supply_wf_function] >>
  `MEM f.cf_inst (fn_insts f.cf_fn) /\ MEM f'.cf_inst (fn_insts f'.cf_fn)` by
    metis_tac[active_inst_def,MEM_fn_insts,EL_MEM] >>
  `f.cf_inst.inst_id = f'.cf_inst.inst_id` by fs[rta_paired_def] >>
  `f'.cf_inst.inst_opcode = INVOKE` by
    (qpat_x_assum `active_inst f.cf_fn f.cf_inst f.cf_state` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
     qpat_x_assum `active_inst f'.cf_fn f'.cf_inst f'.cf_state` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
     `MEM bb' (FST (rtaDefs$rta_transform_function_supply supply f.cf_fn)).fn_blocks` by metis_tac[] >>
     drule_then strip_assume_tac (BETA_RULE o2WalkRtaOriginTheory.rta_walk_function_block_origin) >>
     `source = bb` by (fs[o2Keep2StepTheory.keep2_state_lookup] >> metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label]) >>
     qpat_x_assum `source = bb` SUBST_ALL_TAC
     >- metis_tac[fn_insts_id_unique,wf_function_def,EL_MEM,MEM_fn_insts] >>
     drule_all_then strip_assume_tac o2WalkRtaOriginTheory.rta_walk_rewrite >>
     `MEM f.cf_inst bb.bb_instructions` by metis_tac[EL_MEM] >>
     `MEM f.cf_inst prefix` by
       (qpat_assum `bb.bb_instructions = prefix ++ [i]` (fn th =>
         qpat_x_assum `MEM f.cf_inst bb.bb_instructions` (mp_tac o REWRITE_RULE [th])) >>
        simp[MEM_APPEND] >> strip_tac >> fs[]) >>
     `MEM i (fn_insts f.cf_fn)` by metis_tac[MEM_fn_insts,MEM_APPEND,MEM] >>
     `i.inst_id <> f.cf_inst.inst_id` by
       (strip_tac >> `i = f.cf_inst` by metis_tac[fn_insts_id_unique,wf_function_def] >> fs[]) >>
     `!z. MEM z tail /\ z.inst_opcode <> JMP ==> ~MEM z.inst_id (fn_ir_inst_ids f.cf_fn)` by
       metis_tac[rta_keep2_suffix_ids] >>
     `MEM f.cf_inst.inst_id (fn_ir_inst_ids f.cf_fn)` by
       (simp[fn_ir_inst_ids_def,block_ir_inst_ids_def,MEM_FLAT,MEM_MAP] >> metis_tac[EL_MEM,MEM_MAP]) >>
     `MEM f'.cf_inst prefix` by
       (CCONTR_TAC >> `MEM f'.cf_inst bb'.bb_instructions` by metis_tac[EL_MEM] >>
        `MEM f'.cf_inst tail` by
          (qpat_assum `bb'.bb_instructions = prefix ++ tail` (fn th =>
             qpat_x_assum `MEM f'.cf_inst bb'.bb_instructions` (mp_tac o REWRITE_RULE [th])) >>
           simp[MEM_APPEND]) >>
        `f'.cf_inst.inst_opcode = JMP` by metis_tac[] >>
        gvs[rtaDefsTheory.mk_iszero_inst_def,rtaDefsTheory.mk_assert_inst_def,rtaDefsTheory.mk_jmp_inst_def]) >>
     `MEM f'.cf_inst (fn_insts f.cf_fn)` by metis_tac[MEM_fn_insts,MEM_APPEND] >>
     metis_tac[fn_insts_id_unique,wf_function_def]) >>
  `MEM f'.cf_inst (fn_insts f.cf_fn)` by
    (irule rta_keep2_unchanged_opcode >> simp[] >> qexists_tac `supply` >> metis_tac[]) >>
  `f.cf_inst = f'.cf_inst` by metis_tac[fn_insts_id_unique,wf_function_def] >>
  drule_all_then strip_assume_tac keep2_return_bind >>
  rename1 `bind_outputs f'.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state f.cf_state e)) = SOME s1` >>
  `keep2_ghosts f.cf_fn f'.cf_fn
    (DRESTRICT f.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
    (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
    (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
    (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))` by
    (irule keep2_return_ghosts >> fs[o2RunKeepBoundaryTheory.keep2_ghosts_def]) >>
  `s1.vs_current_bb = f.cf_state.vs_current_bb /\ t1.vs_current_bb = f'.cf_state.vs_current_bb` by
    metis_tac[frameHistoryCfgTheory.return_binding_current_bb] >>
  qpat_x_assum `active_inst f.cf_fn f.cf_inst f.cf_state` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  qpat_x_assum `active_inst f'.cf_fn f'.cf_inst f'.cf_state` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  qpat_x_assum `active_inst f'.cf_fn j2 _` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  `bb'' = bb'` by (fs[] >> metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label]) >>
  qpat_x_assum `bb'' = bb'` SUBST_ALL_TAC >>
  `bb.bb_label = bb'.bb_label /\ SUC f'.cf_state.vs_inst_idx < LENGTH bb'.bb_instructions /\
    EL (SUC f'.cf_state.vs_inst_idx) bb'.bb_instructions = j2` by fs[o2Keep2StepTheory.keep2_state_lookup] >>
  `~is_terminator f.cf_inst.inst_opcode` by fs[is_terminator_def] >>
  mp_tac (Q.INST [`fn` |-> `f.cf_fn`,`fn'` |-> `f'.cf_fn`,`b` |-> `bb'`,
    `k` |-> `f.cf_state.vs_inst_idx`,`l` |-> `f'.cf_state.vs_inst_idx`,
    `i` |-> `f.cf_inst`,`j` |-> `j2`] rta_keep2_next_shape) >>
  (impl_tac >- asm_simp_tac bool_ss []) >> strip_tac >>
  `active_inst f.cf_fn i2 (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx)` by
    (simp[active_inst_def] >> qexists_tac `bb` >> fs[]) >>
  qexistsl_tac [`rest`,`f.cf_params`,`DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs))`,
    `tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs))`,
    `f.cf_fn`,`i2`,`s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx`] >>
  (conj_tac >- (irule frame_reachable_while_ret >> simp[] >> metis_tac[])) >>
  fs[rta_keep2_pair_def,o2RunKeepBoundaryTheory.keep2_pair_def,
     o2RunKeepBoundaryTheory.keep2_frames_agree_def,o2Keep2StepTheory.keep2_state_lookup,
     execution_frame_def,lookup_var_def,active_inst_def] >> metis_tac[]
QED

Theorem rta_keep2_return[local]:
  ^rta_in /\
  ^rta_keep_back (f'::stk') PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  step_inst fuel C' j t = IntRet ret e' /\
  bind_outputs f'.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f'.cf_state e')) = SOME t1 /\
  active_inst f'.cf_fn j2 (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) ==>
  ^rta_keep_back stk' f'.cf_params (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
    (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
    f'.cf_fn j2 (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)
Proof
  strip_tac >> drule_all_then strip_assume_tac rta_keep2_return_partner >>
  metis_tac[rta_keep2_close_partner]
QED



Theorem rta_keep2_pullback_cases:
  ^rta_in ==>
  pullback_cases F (\G tn fn i s. ~decode_stop G tn fn s) vs C'
    (pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
       (rta_keep2_pair C C'))
Proof
  strip_tac >> simp[pullback_cases_def,pullback_return_case_def] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[rta_keep2_entry]
  >- (qmatch_assum_rename_tac `^rta_keep_back stk' PG' G' tn' fn' j t` >>
      Cases_on `^rta_same_inst` >- metis_tac[rta_keep2_next] >>
      Cases_on `j.inst_opcode = ISZERO` >- metis_tac[rta_keep2_next_iszero] >>
      Cases_on `j.inst_opcode = ASSERT` >- metis_tac[rta_keep2_next_assert] >>
      metis_tac[rta_keep2_next, MEM])
  >- (qmatch_assum_rename_tac `^rta_keep_back stk' PG' G' tn' fn' j t` >>
      Cases_on `^rta_same_inst` >- metis_tac[rta_keep2_block] >>
      Cases_on `j.inst_opcode = JMP` >- metis_tac[rta_keep2_block_jmp] >>
      metis_tac[rta_keep2_block])
  >- metis_tac[rta_keep2_call]
  >> metis_tac[rta_keep2_return]
QED

Theorem rta_stage_functions:
  ctx_pass_stage rpolicy (CFP_Simple VP_RevertToAssert) view C C' /\
  o1_ctx_shape_at ShapeO2 C ==>
  LIST_REL (\f g. wf_function f /\ g.fn_name = f.fn_name /\
    fn_entry_label g = fn_entry_label f /\
    (?s. g = FST (rtaDefs$rta_transform_function_supply s f)))
    C.ctx_functions C'.ctx_functions
Proof
  simp[ctx_pass_stage_def, o1_ctx_shape_at_def, LIST_REL_EL_EQN, EVERY_MEM] >>
  strip_tac >> asm_rewrite_tac[] >> gen_tac >> strip_tac >>
  qabbrev_tac `f = EL n C.ctx_functions` >>
  qabbrev_tac `g = EL n C'.ctx_functions` >>
  `MEM f C.ctx_functions` by metis_tac[EL_MEM] >>
  `wf_function f /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts f)` by
    metis_tac[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `?s. g = FST (rtaDefs$rta_transform_function_supply s f) /\
       g.fn_name = f.fn_name` by
    (qpat_assum `!n. n < LENGTH C.ctx_functions ==> _` (qspec_then `n` mp_tac) >>
     impl_tac >- fs[] >> strip_tac >> unabbrev_all_tac >>
     qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
     Cases_on `rtaDefs$rta_transform_function_supply s (EL n C.ctx_functions)` >>
     simp[fn_pass_output_def] >> strip_tac >> qexists_tac `s` >> gvs[]) >>
  metis_tac[o2WalkRtaCfgTheory.rta_walk_graph]
QED

Triviality rta_fn_opcode_filter:
  wf_function f /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts f) /\
  g = FST (rtaDefs$rta_transform_function_supply s f) ==>
  !opc. opc = DALLOCA \/ opc = DLOAD ==>
    FILTER (\i. i.inst_opcode = opc) (fn_insts g) =
    FILTER (\i. i.inst_opcode = opc) (fn_insts f)
Proof
  strip_tac >>
  drule_all_then strip_assume_tac o2WalkRtaCfgTheory.rta_walk_graph >>
  gen_tac >> disch_tac >>
  simp[fn_insts_def, fn_insts_blocks_flat, FILTER_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> qpat_x_assum `fn_labels g = fn_labels f` mp_tac >>
  simp[fn_labels_def, MAP_EQ_LIST_REL, LIST_REL_EL_EQN] >> rpt strip_tac >>
  `MEM (EL n g.fn_blocks) g.fn_blocks /\ MEM (EL n f.fn_blocks) f.fn_blocks` by simp[EL_MEM] >>
  mp_tac (Q.INST [`b` |-> `EL n g.fn_blocks`, `fn` |-> `f`, `s` |-> `s`]
    (BETA_RULE o2WalkRtaOriginTheory.rta_walk_function_block_origin)) >>
  impl_tac >- (qpat_assum `g = _` (ONCE_REWRITE_TAC o single o GSYM) >> simp[]) >> strip_tac >>
  rename1 `MEM source f.fn_blocks` >>
  `source = EL n f.fn_blocks` by
    (qpat_assum `!k. k < _ ==> _ = _` (qspec_then `n` mp_tac) >>
     fs[EL_MEM] >> metis_tac[codegenReadyComputeTheory.wf_function_blocks_same_label]) >>
  gvs[FILTER_APPEND] >>
  drule rtaSupplyProofsTheory.rta_transform_inst_supply_cases >> strip_tac >>
  Cases_on `opc = DALLOCA` >>
  gvs[rtaDefsTheory.mk_iszero_inst_def, rtaDefsTheory.mk_assert_inst_def,
      rtaDefsTheory.mk_jmp_inst_def]
QED

Triviality ctx_opcode_counts:
  !fs gs. LIST_REL (\f g.
      (EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts g) ==>
       EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts f)) /\
      LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts g)) <=
      LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts f))) fs gs ==>
  (EXISTS (\f. EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts f)) gs ==>
   EXISTS (\f. EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts f)) fs) /\
  SUM (MAP (\f. LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts f))) gs) <=
  SUM (MAP (\f. LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts f))) fs)
Proof
  Induct >> Cases_on `gs` >> simp[] >> rpt strip_tac >> res_tac >>
  simp[arithmeticTheory.LESS_EQ_LESS_EQ_MONO] >> metis_tac[]
QED

Theorem rta_no_new_dalloca:
  ctx_pass_stage rpolicy (CFP_Simple VP_RevertToAssert) view C C' /\
  o1_ctx_shape_at ShapeO2 C ==>
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  ctx_dload_count C' <= ctx_dload_count C
Proof
  simp[ctx_has_dalloca_def, lowerDloadDefsTheory.ctx_dload_count_def] >>
  strip_tac >> irule ctx_opcode_counts >>
  drule_all rta_stage_functions >> strip_tac >>
  fs[LIST_REL_EL_EQN] >> rpt strip_tac >>
  `n < LENGTH C.ctx_functions` by fs[] >>
  qpat_assum `!k. k < LENGTH C.ctx_functions ==> _` (drule_then strip_assume_tac) >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by fs[EL_MEM] >>
  `EVERY (inst_shape_ok_at ShapeO2) (fn_insts (EL n C.ctx_functions))` by
    metis_tac[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `!opc. opc = DALLOCA \/ opc = DLOAD ==>
     FILTER (\i. i.inst_opcode = opc) (fn_insts (EL n C'.ctx_functions)) =
     FILTER (\i. i.inst_opcode = opc) (fn_insts (EL n C.ctx_functions))` by
    metis_tac[rta_fn_opcode_filter] >>
  qpat_x_assum `!opc. _` (fn th =>
    mp_tac (Q.SPEC `DALLOCA` th) >> mp_tac (Q.SPEC `DLOAD` th)) >>
  simp[] >> rpt strip_tac >> gs[EXISTS_MEM, GSYM FILTER_NEQ_NIL]
QED

Theorem rta_mem_exempt_kept:
  ^rta_in /\
  frame_reachable F vs C stk PG G tn fn i s /\
  keep2_pair C' (rta_paired C) stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  (in_revert_forward fn s ==> in_revert_forward fn' t) /\
  (decode_read_at fn i s ==> decode_read_at fn' j t)
Proof
  cheat
QED

Triviality rta_changed_pair_memory:
  MEM j.inst_opcode [ISZERO; ASSERT; JMP] /\
  t.vs_alloca_next = s.vs_alloca_next /\ t.vs_fmp = s.vs_fmp /\
  t.vs_initial_fmp = s.vs_initial_fmp ==>
  (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
  (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' j t)
Proof
  simp[MEM] >> strip_tac >> gvs[lowerDloadDefsTheory.dload_offset_ok_def] >>
  simp[unitMemInvTheory.raw_mem_ok_def, inst_mem_ok_in_fn_def,
       inst_mem_below_frontiers_def,
       dalloca_no_wrap_def, source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def]
QED

Triviality rta_kept_pair_instruction:
  o1_ctx_shape_at ShapeO2 C /\ MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
  keep2_pair C' (rta_paired C) stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  ^rta_same_inst ==>
  i = j
Proof
  rpt strip_tac >>
  `fn' = fn with fn_blocks := fn'.fn_blocks` by
    fs[o2RunKeepBoundaryTheory.keep2_pair_def, o2RunKeepBoundaryTheory.keep2_frames_agree_def] >>
  fs[o2RunKeepBoundaryTheory.keep2_pair_def, rta_paired_def, o1_ctx_shape_at_def]
  >- metis_tac[source_instruction_unique] >>
  rename1 `~MEM j.inst_id (fn_ir_inst_ids h)` >>
  `g.fn_name = fn.fn_name` by
    (qpat_x_assum `fn' = fn with fn_blocks := _`
       (mp_tac o AP_TERM ``\f:ir_function. f.fn_name``) >> simp[] >> metis_tac[]) >>
  `g = fn` by
    (`ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions)` by
       fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
     `lookup_function fn.fn_name C.ctx_functions = SOME g /\
      lookup_function fn.fn_name C.ctx_functions = SOME fn` by
       simp[o1ScheduleDecompHelpersTheory.lookup_function_member_iff] >>
     gvs[]) >>
  `!f. fn_ir_inst_ids f = MAP (\i. i.inst_id) (fn_insts f)` by
    (PURE_REWRITE_TAC [fn_ir_inst_ids_def, fn_insts_def, fn_insts_blocks_map_id] >>
     simp_tac bool_ss [GSYM block_ir_inst_ids_def, ETA_AX]) >>
  `MEM i.inst_id (fn_ir_inst_ids fn) /\ MEM i.inst_id (fn_ir_inst_ids h)` by metis_tac[MEM_MAP] >>
  `h = fn` by
    metis_tac[o1FnScheduleDecompHelpersTheory.ctx_inst_ids_distinct_ir_ids, all_distinct_flat_map_unique] >>
  metis_tac[MEM_MAP]
QED

Triviality rta_changed_pair_opcode:
  ^rta_in /\ frame_reachable F vs C stk PG G tn fn i s /\
  keep2_pair C' (rta_paired C) stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  ~(^rta_same_inst) ==>
  MEM j.inst_opcode [ISZERO; ASSERT; JMP]
Proof
  strip_tac >>
  mp_tac rta_keep2_changed_position >> impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
  strip_tac >> gvs[EL_APPEND_EQN] >>
  qabbrev_tac `k = t.vs_inst_idx - LENGTH prefix` >>
  `k = 0 \/ k = 1 \/ k = 2` by (simp[Abbr `k`] >> decide_tac) >>
  fs[rtaDefsTheory.mk_iszero_inst_def, rtaDefsTheory.mk_assert_inst_def,
     rtaDefsTheory.mk_jmp_inst_def] >> fs[Abbr `k`] >> decide_tac
QED

Theorem rta_keep2_mem_carry:
  ^rta_in /\
  frame_reachable F vs C stk PG G tn fn i s /\
  keep2_pair C' (rta_paired C) stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
  (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' j t) /\
  (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' j t)
Proof
  strip_tac >>
  `t.vs_alloca_next = s.vs_alloca_next /\ t.vs_fmp = s.vs_fmp /\
   t.vs_initial_fmp = s.vs_initial_fmp` by
    fs[o2RunKeepBoundaryTheory.keep2_pair_def, o2RunKeepBoundaryTheory.keep2_frames_agree_def,
       o2RunKeepBoundaryTheory.keep2_state_agrees_def, execution_frame_def,
       venom_state_component_equality] >>
  `dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' j t` by
    metis_tac[rta_no_new_dalloca, dload_headroom_transport, arithmeticTheory.LESS_EQ_REFL] >>
  asm_rewrite_tac[] >>
  Cases_on `^rta_same_inst`
  >- (gvs[] >>
      `MEM fn C.ctx_functions /\ active_inst fn i s` by
        metis_tac[frame_reachable_functions_member, o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
      `active_inst fn' j t /\ fn' = fn with fn_blocks := fn'.fn_blocks` by
        fs[o2RunKeepBoundaryTheory.keep2_pair_def, o2RunKeepBoundaryTheory.keep2_frames_agree_def] >>
      `MEM i (fn_insts fn) /\ MEM j (fn_insts fn')` by metis_tac[active_inst_mem_fn_insts] >>
      `i = j` by metis_tac[rta_kept_pair_instruction] >>
      `(in_revert_forward fn s ==> in_revert_forward fn' t) /\
       (decode_read_at fn i s ==> decode_read_at fn' j t)` by
        (mp_tac rta_mem_exempt_kept >> impl_tac >- asm_rewrite_tac[] >> simp[]) >>
      `inst_wf i /\ i.inst_opcode <> DRET` by
        (fs[o1_ctx_shape_at_def, EVERY_MEM] >>
         metis_tac[o1_fn_shape_at_def, fn_inst_wf_def, fn_insts_mem_block,
                   dretDesugarDefsTheory.no_dret_def, EVERY_MEM]) >>
      gvs[] >>
      irule (SIMP_RULE (srw_ss()) [combinTheory.I_THM] (Q.INST [`f` |-> `I`] keep2_mem_map)) >>
      fs[o2RunKeepBoundaryTheory.keep2_pair_def, o2RunKeepBoundaryTheory.keep2_frames_agree_def,
         o2Keep2StepTheory.keep2_state_lookup] >>
      `s.vs_labels = t.vs_labels` by fs[execution_frame_def, venom_state_component_equality] >>
      Cases >> simp[eval_operand_def] >>
      metis_tac[fn_ir_vars_member, fn_insts_mem_block, operand_var_in_inst_uses]) >>
  metis_tac[rta_changed_pair_opcode, rta_changed_pair_memory]
QED

Triviality rta_unstopped_partner:
  ^rta_in /\ frame_reachable F vs C' stk' PG' G' tn' fn' j t /\
  ~MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode j.inst_opcode /\
  j.inst_opcode <> ASSERT /\ j.inst_opcode <> NOP ==>
  ?stk PG G tn fn i s. frame_reachable F vs C stk PG G tn fn i s /\
    rta_keep2_pair C C' stk PG G tn fn i s stk' PG' G' tn' fn' j t
Proof
  strip_tac >> drule_all frame_reachable_while_not_decode_stop >> strip_tac >>
  `pullback_cases F (\G tn fn i s. ~decode_stop G tn fn s) vs C' ^rta_keep_back` by
    metis_tac[rta_keep2_pullback_cases] >>
  drule_all frame_pullback_rel >>
  simp[pullback_or_stopped_def, pullback_at_def] >>
  metis_tac[frame_reachable_while_unrestricted]
QED

Triviality rta_observed_partner:
  ^rta_in /\ frame_reachable F vs C' stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ j.inst_opcode <> INVOKE /\
  ((?u. step_inst fuel C' j t = OK u /\ LENGTH t.vs_requests < LENGTH u.vs_requests) \/
   (?h. step_inst fuel C' j t = Halt h)) ==>
  ?stk PG G tn f s.
    frame_reachable F vs C stk PG G tn f j s /\ active_inst f j s /\
    execution_frame s = execution_frame t /\ j.inst_opcode <> DRET /\
    tn' with t_var := FEMPTY = tn with t_var := FEMPTY /\
    (!op. MEM op j.inst_operands ==>
      eval_operand op t = eval_operand op s /\ op_taint tn' op = op_taint tn op) /\
    result_equiv (COMPL (set (fn_ir_vars f) INTER set (fn_ir_vars fn')))
      (result_idx_zero (step_inst fuel C j s)) (result_idx_zero (step_inst fuel C' j t))
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `~MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode j.inst_opcode /\
   j.inst_opcode <> ASSERT /\ j.inst_opcode <> NOP` by
    (spose_not_then assume_tac >>
     mp_tac (Q.INST [`inst` |-> `j`, `ctx` |-> `C'`, `s` |-> `t`]
       decode_window_no_taint_observations) >>
     impl_tac >- metis_tac[] >> metis_tac[prim_recTheory.LESS_REFL]) >>
  drule_all rta_unstopped_partner >> strip_tac >>
  qmatch_assum_rename_tac
    `rta_keep2_pair C C' stk PG G tn f i s stk' PG' G' tn' fn' j t` >>
  `j.inst_opcode <> ISZERO /\ j.inst_opcode <> JMP` by
    (conj_tac >- fs[decodeAbortDefsTheory.pure_decode_opcode_def,
                     decodeAbortDefsTheory.operand_only_opcode_def] >>
     strip_tac >>
     qpat_x_assum `(?u. step_inst _ _ _ _ = OK u /\ _) \/ _` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_def, AllCaseEqs(), jump_to_def] >>
     rpt strip_tac >> gvs[]) >>
  qpat_x_assum `(?u. step_inst _ _ _ _ = OK u /\ _) \/ _` (K ALL_TAC) >>
  `keep2_pair C' (rta_paired C) stk PG G tn f i s stk' PG' G' tn' fn' j t` by
    fs[rta_keep2_pair_def] >>
  `^rta_same_inst` by
    (spose_not_then assume_tac >>
     mp_tac (Q.INST [`fn` |-> `f`] rta_changed_pair_opcode) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
     simp[MEM]) >>
  `MEM f C.ctx_functions /\ active_inst f i s` by
    metis_tac[frame_reachable_functions_member, o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
  `MEM i (fn_insts f) /\ MEM j (fn_insts fn')` by metis_tac[active_inst_mem_fn_insts] >>
  `i = j` by metis_tac[rta_kept_pair_instruction] >>
  qpat_x_assum `i = j` SUBST_ALL_TAC >>
  gvs[o2RunKeepBoundaryTheory.keep2_pair_def, o2RunKeepBoundaryTheory.keep2_frames_agree_def,
      rta_keep2_pair_def] >>
  `!v. MEM (Var v) j.inst_operands ==> MEM v (fn_ir_vars f) /\ MEM v (fn_ir_vars fn')` by
    metis_tac[fn_ir_vars_member, operand_var_in_inst_uses, fn_insts_mem_block] >>
  `execution_frame s = execution_frame t` by metis_tac[o2Keep2StepTheory.keep2_state_full_frame] >>
  `j.inst_opcode <> DRET` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_at_def, dretDesugarDefsTheory.no_dret_def, EVERY_MEM]) >>
  qpat_assum `execution_frame s = execution_frame t`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [execution_frame_def, venom_state_component_equality]) >>
  qexistsl_tac [`stk`, `PG`, `G`, `tn`, `f`, `s`] >>
  rpt (first_assum ACCEPT_TAC ORELSE conj_tac)
  >- fs[o2RunKeepBoundaryTheory.keep2_ghosts_def]
  >- (fs[o2Keep2StepTheory.keep2_state_lookup, o2RunKeepBoundaryTheory.keep2_ghosts_def] >>
      Cases >> simp[eval_operand_def, op_taint_def] >>
      metis_tac[execution_frame_fields]) >>
  `step_inst fuel C j t = step_inst fuel C' j t` by
    qpat_assum `j.inst_opcode <> INVOKE` (fn th => simp_tac bool_ss [step_inst_non_invoke, th]) >>
  mp_tac (Q.INST [`fn` |-> `f`] o2Keep2StepTheory.keep2_step_result) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[]
QED

Theorem rta_taint_observations:
  ^rta_in ==> ^taint_observations
Proof
  strip_tac >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      mp_tac (Q.INST [`stk'` |-> `stk`, `PG'` |-> `PG`, `G'` |-> `G`, `tn'` |-> `tt`,
                       `fn'` |-> `fn`] rta_observed_partner) >>
      impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
      disch_then (qx_choose_then `stk0` (qx_choose_then `PG0` (qx_choose_then `G0`
        (qx_choose_then `tn` (qx_choose_then `f` (qx_choose_then `s` strip_assume_tac)))))) >>
      `?s'. step_inst fuel C j s = OK s' /\ execution_frame s' = execution_frame t'` by
        (drule o2Keep2StepTheory.keep2_result_full_frame >>
         Cases_on `step_inst fuel C j s` >>
         qpat_assum `step_inst fuel C' j t = OK t'`
           (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> PURE_REWRITE_TAC [th]) >>
         fs[runInstsExecBlockPropsTheory.result_idx_zero_def,
            instIdxIndepTheory.exec_result_map_def, result_equiv_def]) >>
      qpat_assum `tt with t_var := FEMPTY = tn with t_var := FEMPTY`
        (mp_tac o Q.AP_TERM `\tn. (tn.t_stor,tn.t_trans)`) >> simp[] >> strip_tac >>
      qexistsl_tac [`stk0`, `PG0`, `G0`, `tn`, `f`, `j`, `s`, `s'`, `fuel`] >>
      imp_res_tac execution_frame_fields >>
      simp[storage_agree_except_def, word_agree_except_def]) >>
  map_every qx_gen_tac [`h'`, `tt`, `Rt`] >> strip_tac >>
  qpat_x_assum `final_taint F _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [final_taint_def]) >>
  mp_tac (Q.INST [`stk'` |-> `stk`, `PG'` |-> `PG`, `G'` |-> `G`, `tn'` |-> `T0`,
                   `fn'` |-> `fn`, `j` |-> `inst`, `t` |-> `s`] rta_observed_partner) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
  disch_then (qx_choose_then `stk0` (qx_choose_then `PG0` (qx_choose_then `G0`
    (qx_choose_then `tn` (qx_choose_then `f` (qx_choose_then `s'` strip_assume_tac)))))) >>
  `?h. step_inst fuel C inst s' = Halt h /\ execution_frame h = execution_frame h'` by
    (drule o2Keep2StepTheory.keep2_result_full_frame >>
     Cases_on `step_inst fuel C inst s'` >>
     qpat_assum `step_inst fuel C' inst s = Halt h'`
       (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> PURE_REWRITE_TAC [th]) >>
     fs[runInstsExecBlockPropsTheory.result_idx_zero_def,
        instIdxIndepTheory.exec_result_map_def, result_equiv_def]) >>
  `step_taint inst s h' T0 with t_var := FEMPTY =
   step_taint inst s' h tn with t_var := FEMPTY /\ ret_taint T0 inst s = ret_taint tn inst s'` by
    (mp_tac (Q.INST [`f` |-> `I`, `i` |-> `inst`, `j` |-> `inst`,
      `s` |-> `s'`, `t` |-> `s`, `s1` |-> `h`, `t1` |-> `h'`, `tn'` |-> `T0`]
      o2Keep2StepTheory.keep2_taint_step) >>
     impl_tac
     >- fs[MAP_ID, combinTheory.I_THM, execution_frame_def, venom_state_component_equality] >>
     simp[]) >>
  qpat_assum `step_taint _ _ _ _ with t_var := FEMPTY = _`
    (mp_tac o Q.AP_TERM `\tn. (tn.t_stor,tn.t_trans,tn.t_imm)`) >> simp[] >> strip_tac >>
  qexistsl_tac [`h`, `step_taint inst s' h tn`, `ret_taint tn inst s'`] >>
  conj_tac
  >- (simp[final_taint_def] >>
      qexistsl_tac [`stk0`, `PG0`, `G0`, `tn`, `f`, `inst`, `s'`, `fuel`] >> simp[]) >>
  imp_res_tac execution_frame_fields >>
  simp[storage_agree_except_def, word_agree_except_def, imms_agree_except_def]
QED

(* The taint conjunct of rta_run_stage's src_inv_of, on its hypotheses.
   Route: taint_within_observation_transport, as ae_keep2_taint_within. *)
Theorem rta_taint_within:
  ctx_pass_stage rpolicy (CFP_Simple VP_RevertToAssert) view C C' /\
  ^(ok_supply_steps ``CFP_Simple VP_RevertToAssert``
      ``C:venom_context`` ``C':venom_context``) /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 21) C.ctx_functions /\
  dead_wf D /\ ^any_static /\ src_inv_of F o2_ptr_ok D C vs ==>
  taint_within F D C' vs
Proof
  strip_tac >>
  mp_tac rta_taint_observations >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`vs'` |-> `vs`] o1ContractLowerDloadTaintTheory.taint_within_observation_transport) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[src_inv_of_def])) >>
  simp[]
QED

val rta_run_stage_term =
  stage ``CFP_Simple VP_RevertToAssert`` ``[21]``
    (ok_supply_steps ``CFP_Simple VP_RevertToAssert``
       ``C:venom_context`` ``C':venom_context``);

val rta_stage_in = fst (dest_imp rta_run_stage_term);

Theorem rta_stage_fmp_free:
  ^rta_stage_in ==> EVERY (\f. f.fn_eom = NONE) C'.ctx_functions /\ fmp_free_ctx C'
Proof
  strip_tac >>
  qpat_x_assum `LIST_REL (\f g. ?unit s out. _ /\ ir_supply_inst_ok s /\ _) _ _` (K ALL_TAC) >>
  `j = 21` by fs[MEM] >>
  gvs[src_inv_of_def, ctx_pass_stage_def, fmp_free_ctx_def, EVERY_MEM,
      fnScheduleContextShapeTheory.o1_ctx_shape_at_components] >>
  `!g. MEM g C'.ctx_functions ==>
       g.fn_eom = NONE /\ g.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok g` by
    (gen_tac >> disch_tac >>
     drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
     pop_assum mp_tac >> BETA_TAC >> strip_tac >>
     rename1 `fn_pass_step _ _ observed s f out` >>
     `o1_fn_shape_at ShapeO2 observed.cu_context f` by
       (qpat_assum `!f. MEM f C.ctx_functions ==> o1_fn_shape_at _ _ f`
          (drule_then assume_tac) >>
        mp_tac (Q.INST [`ctx'` |-> `observed.cu_context`, `ctx` |-> `C`,
                        `shape` |-> `ShapeO2`, `fn` |-> `f`]
          fnScheduleContextShapeTheory.o1_fn_shape_at_ctx_eq) >> simp[]) >>
     `ssa_form f` by
       (qpat_assum `!f. MEM f C.ctx_functions ==> o2_fn_row_djmp_inv 21 f`
          (drule_then assume_tac) >>
        fs[MEM, o2_fn_row_djmp_inv_def, o2_fn_row_def,
           venomWeakSsaDefsTheory.ssa_weak_def]) >>
     qpat_assum `!f. MEM f C.ctx_functions ==> f.fn_eom = NONE` (drule_then assume_tac) >>
     qpat_assum `!f. MEM f C.ctx_functions ==> f.fn_fmp_signature = NONE /\ _`
       (drule_then strip_assume_tac) >>
     drule_all_then assume_tac (SPEC_ALL o2RowPreFmpTheory.o2_revert_to_assert_pre_fmp_syntax_ok) >>
     `?t. rtaDefs$rta_transform_function_supply s f = (g,t)` by
       (Cases_on `rtaDefs$rta_transform_function_supply s f` >>
        gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
     pop_assum mp_tac >> simp[rtaDefsTheory.rta_transform_function_supply_def] >>
     CASE_TAC >> strip_tac >> gvs[] >>
     qpat_assum `_ = out.fpo_function` (ONCE_REWRITE_TAC o single o GSYM) >>
     simp[ir_function_accfupds]) >>
  conj_tac >> gen_tac >> disch_tac >> first_x_assum drule >> simp[]
QED


Theorem rta_stage_memory:
  ^rta_stage_in ==>
  mem_inv raw_mem_ok C' vs /\ mem_inv dload_offset_ok C' vs /\
  mem_inv dload_headroom_ok C' vs
Proof
  strip_tac >>
  `j = 21` by fs[MEM] >>
  `^rta_in` by gvs[o1_run_state_ok_def] >>
  drule_all rta_stage_functions >> strip_tac >>
  drule_all rta_no_new_dalloca >> strip_tac >>
  `pulls_back F vs vs C C' (rta_keep2_pair C C')` by
    metis_tac[o2RunAssignElimTheory.pulls_back_from_cases, rta_keep2_pullback_cases] >>
  mp_tac (Q.INST [`B` |-> `rta_keep2_pair C C'`] pulls_back_memory) >>
  impl_tac >-
    (asm_rewrite_tac[] >> rpt conj_tac
     >- fs[ctx_pass_stage_def]
     >- (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[])
     >- (rpt strip_tac >>
         fs[rta_keep2_pair_def, o2RunKeepBoundaryTheory.keep2_pair_def,
            o2RunKeepBoundaryTheory.keep2_frames_agree_def] >>
         metis_tac[keep2_alloc_bound_ok])
     >- (rpt strip_tac >> fs[rta_keep2_pair_def] >> metis_tac[rta_keep2_mem_carry]) >>
     fs[src_inv_of_def]) >>
  simp[]
QED

Theorem rta_stage_pointer:
  ^rta_stage_in ==>
  ?lo. fixed_region_reserved lo C' /\ ptr_discipline_of F o2_ptr_ok lo C' vs
Proof
  cheat
QED

Theorem rta_run_stage_src_inv:
  ^rta_stage_in ==> src_inv_of F o2_ptr_ok D C' vs
Proof
  strip_tac >>
  mp_tac rta_stage_fmp_free >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac rta_stage_memory >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac rta_stage_pointer >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac rta_taint_within >> impl_tac >- gvs[MEM, o1_run_state_ok_def] >> strip_tac >>
  `reserved_intervals_wf C'.ctx_global_reserved` by fs[ctx_pass_stage_def, src_inv_of_def] >>
  asm_rewrite_tac[src_inv_of_def] >> qexists_tac `lo` >> asm_rewrite_tac[]
QED

Triviality rta_events_list_prefix:
  !prefix xs ys s t.
    state_equiv H s t /\
    (!i v. MEM i prefix /\ MEM (Var v) i.inst_operands ==> v NOTIN H) /\
    EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE) xs /\
    EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE) ys ==>
    gas_events_block n C owner (bb' with bb_instructions := prefix ++ ys)
      (t with vs_inst_idx := 0) =
    gas_events_block n C owner (bb with bb_instructions := prefix ++ xs)
      (s with vs_inst_idx := 0)
Proof
  Induct >- simp[midAc49SuffixTheory.gas_events_silent_list] >>
  rpt gen_tac >> simp[] >> strip_tac >>
  `!v. MEM (Var v) h.inst_operands ==> v NOTIN H` by metis_tac[] >>
  `state_equiv H t s` by metis_tac[stateEquivProofsTheory.state_equiv_sym] >>
  mp_tac (Q.INST [`X` |-> `H`,`fuel` |-> `n`,`i` |-> `h`]
    (SPEC_ALL midAc49RunTheory.ac_same_context_step_events)) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`X` |-> `H`,`fuel` |-> `n`,`i` |-> `h`,
    `s` |-> `t`,`t` |-> `s`] (SPEC_ALL midAc49RunTheory.ac_same_context_step_events)) >>
  simp[] >> strip_tac >>
  simp[midAc49ListEventsTheory.gas_events_block_cons] >>
  Cases_on `step_inst n C h s` >> Cases_on `step_inst n C h t` >> fs[] >>
  CASE_TAC >> simp[] >> first_x_assum irule >> simp[] >> metis_tac[]
QED

Triviality rta_events_block_prefix:
  bb.bb_instructions = prefix ++ xs /\ bb'.bb_instructions = prefix ++ ys /\
  (xs = [] \/ (HD xs).inst_opcode <> PHI) /\
  (ys = [] \/ (HD ys).inst_opcode <> PHI) /\
  (!i v. MEM i prefix /\ MEM (Var v) i.inst_operands ==> v NOTIN H) /\
  EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE) xs /\
  EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE) ys /\
  state_equiv H s t ==>
  (case eval_phis t bb'.bb_instructions of
     OK p => gas_events_block n C owner bb'
       (p with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
   | _ => []) =
  (case eval_phis s bb.bb_instructions of
     OK p => gas_events_block n C owner bb
       (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
   | _ => [])
Proof
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  mp_tac (Q.SPECL [`prefix`,`xs`,`s`]
    blockPrefixEquivTheory.eval_phis_append_non_phi) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  mp_tac (Q.SPECL [`prefix`,`ys`,`t`]
    blockPrefixEquivTheory.eval_phis_append_non_phi) >>
  impl_tac >- metis_tac[] >> strip_tac >> simp[] >>
  `EVERY (\i. i.inst_opcode = PHI ==>
      !v. MEM (Var v) i.inst_operands ==> v NOTIN H) prefix` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  `state_equiv H t s` by metis_tac[stateEquivProofsTheory.state_equiv_sym] >>
  `!u. eval_phis s prefix = OK u ==>
      ?v. eval_phis t prefix = OK v /\ state_equiv H u v` by
    (rpt strip_tac >> irule eval_phis_state_equiv >> simp[] >> qexists_tac `s` >> simp[]) >>
  `!v. eval_phis t prefix = OK v ==>
      ?u. eval_phis s prefix = OK u /\ state_equiv H v u` by
    (rpt strip_tac >> irule eval_phis_state_equiv >> simp[] >> qexists_tac `t` >> simp[]) >>
  Cases_on `eval_phis s prefix` >> Cases_on `eval_phis t prefix` >> fs[] >>
  rename1 `eval_phis s prefix = OK u` >>
  rename1 `eval_phis t prefix = OK v` >>
  `state_equiv H u v` by metis_tac[] >>
  `phi_prefix_length prefix <= LENGTH prefix` by simp[phi_prefix_length_le] >>
  mp_tac (Q.INST [`fuel` |-> `n`] (Q.SPECL [`DROP (phi_prefix_length prefix) prefix ++ xs`, `bb`,
    `u with vs_inst_idx := phi_prefix_length prefix`, `0`,
    `bb with bb_instructions := DROP (phi_prefix_length prefix) prefix ++ xs`]
    midAc49ListEventsTheory.gas_events_block_drop_cursor)) >>
  simp[DROP_APPEND1] >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  mp_tac (Q.INST [`fuel` |-> `n`] (Q.SPECL [`DROP (phi_prefix_length prefix) prefix ++ ys`, `bb'`,
    `v with vs_inst_idx := phi_prefix_length prefix`, `0`,
    `bb' with bb_instructions := DROP (phi_prefix_length prefix) prefix ++ ys`]
    midAc49ListEventsTheory.gas_events_block_drop_cursor)) >>
  simp[DROP_APPEND1] >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  irule rta_events_list_prefix >> simp[] >> metis_tac[MEM_DROP_IMP]
QED

Triviality rta_events_block_equal:
  wf_function fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb
    (FST (rtaDefs$rta_transform_function_supply sp fn)).fn_blocks = SOME bb' /\
  state_equiv {x | ~MEM x (fn_ir_vars fn)} s t ==>
  (case eval_phis t bb'.bb_instructions of
     OK p => gas_events_block n C fn.fn_name bb'
       (p with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
   | _ => []) =
  (case eval_phis s bb.bb_instructions of
     OK p => gas_events_block n C fn.fn_name bb
       (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
   | _ => [])
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  `MEM bb' (FST (rtaDefs$rta_transform_function_supply sp fn)).fn_blocks /\
     bb'.bb_label = s.vs_current_bb` by metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  `!i v. MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==>
      MEM v (fn_ir_vars fn)` by
    (rpt strip_tac >> simp[fn_ir_vars_member] >>
     metis_tac[operand_var_in_inst_uses]) >>
  mp_tac (Q.INST [`s` |-> `sp`, `b` |-> `bb'`]
    (SPEC_ALL o2WalkRtaOriginTheory.rta_walk_function_block_origin)) >> simp[] >> strip_tac >>
  `source = bb` by
    (mp_tac (Q.SPECL [`fn`,`source`] venomExecProofsTheory.wf_lookup_block) >> simp[]) >> gvs[]
  >- (mp_tac (Q.INST [`H` |-> `{x | ~MEM x (fn_ir_vars fn)}`,
       `owner` |-> `fn.fn_name`,`prefix` |-> `bb.bb_instructions`,
       `xs` |-> `[]`,`ys` |-> `[]`] (SPEC_ALL rta_events_block_prefix)) >>
      simp[] >> impl_tac >- asm_rewrite_tac[] >> simp[]) >>
  drule_all o2WalkRtaOriginTheory.rta_walk_rewrite >> strip_tac >>
  mp_tac (Q.INST [`H` |-> `{x | ~MEM x (fn_ir_vars fn)}`,
    `owner` |-> `fn.fn_name`,`xs` |-> `[i]`,`ys` |-> `tail`]
    (SPEC_ALL rta_events_block_prefix)) >>
  gvs[rtaDefsTheory.mk_iszero_inst_def,rtaDefsTheory.mk_assert_inst_def,
      rtaDefsTheory.mk_jmp_inst_def] >> metis_tac[]
QED

Triviality rta_events_revert_label:
  rtaDefs$is_revert_label fn s.vs_current_bb /\ ~s.vs_halted ==>
  gas_events_blocks n C fn s = []
Proof
  Cases_on `n` >- simp[Once gas_events_blocks_def] >>
  strip_tac >>
  `?bb inst. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    bb.bb_instructions = [inst] /\ inst.inst_opcode = REVERT` by
    (qpat_x_assum `rtaDefs$is_revert_label _ _` mp_tac >>
     simp[rtaDefsTheory.is_revert_label_def] >> CASE_TAC >>
     simp[rtaDefsTheory.is_simple_revert_block_def,LENGTH_EQ_NUM_compute] >>
     strip_tac >>
     qpat_x_assum `(HD _).inst_opcode = REVERT` mp_tac >>
     qpat_assum `_.bb_instructions = [_]` (ONCE_REWRITE_TAC o single) >> simp[]) >>
  `?u. run_block 0 C bb s = Abort Revert_abort u` by
    (mp_tac (Q.INST [`n` |-> `0`,`ctx` |-> `C`,`u` |-> `s`]
       (SPEC_ALL rta_run_empty_revert)) >>
     simp[Once run_blocks_unfold] >>
     Cases_on `run_block 0 C bb s` >> simp[] >>
     CASE_TAC >> simp[Once run_blocks_def]) >>
  `run_block n' C bb s = Abort Revert_abort u` by
    (irule venomExecPropsTheory.run_block_fuel_mono >> simp[] >> qexists_tac `0` >> simp[]) >>
  simp[gasEventsBlockLockstepTheory.gas_events_blocks_run_block,phi_prefix_length_def,
       eval_phis_no_phis] >>
  mp_tac (Q.INST [`fuel` |-> `n'`, `C` |-> `C`, `owner` |-> `fn.fn_name`,`bb` |-> `bb`]
    (Q.SPECL [`bb.bb_instructions`,`s`] midAc49SuffixTheory.gas_events_silent_list)) >>
  simp[eval_phis_no_phis,phi_prefix_length_def,basic_block_component_equality]
QED

Triviality rta_events_equal:
  !n C fn sp s t.
    wf_function fn /\ ir_supply_covers_fn sp fn /\ ~s.vs_halted /\
    state_equiv {x | ~MEM x (fn_ir_vars fn)} s t ==>
    gas_events_blocks n C (FST (rtaDefs$rta_transform_function_supply sp fn)) t =
    gas_events_blocks n C fn s
Proof
  Induct >- simp[gas_events_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  `t.vs_current_bb = s.vs_current_bb` by fs[state_equiv_def] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks)` by
    fs[wf_function_def,fn_labels_def] >>
  `(FST (rtaDefs$rta_transform_function_supply sp fn)).fn_name = fn.fn_name /\
   MAP (\bb. bb.bb_label) (FST (rtaDefs$rta_transform_function_supply sp fn)).fn_blocks =
     MAP (\bb. bb.bb_label) fn.fn_blocks` by
    (Cases_on `rtaDefs$rta_transform_blocks_supply fn sp fn.fn_blocks` >>
     simp[rtaDefsTheory.rta_transform_function_supply_def] >>
     drule_all rtaSupplyProofsTheory.rta_transform_blocks_supply_fresh >> simp[]) >>
  `IS_SOME (lookup_block s.vs_current_bb
    (FST (rtaDefs$rta_transform_function_supply sp fn)).fn_blocks) <=>
   IS_SOME (lookup_block s.vs_current_bb fn.fn_blocks)` by
    metis_tac[venomExecProofsTheory.lookup_block_labels_agree] >>
  simp[gasEventsBlockLockstepTheory.gas_events_blocks_run_block] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >>
  Cases_on `lookup_block s.vs_current_bb
    (FST (rtaDefs$rta_transform_function_supply sp fn)).fn_blocks` >> fs[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  rename1 `lookup_block s.vs_current_bb (FST _).fn_blocks = SOME bb'` >>
  mp_tac (Q.INST [`n` |-> `n`] (SPEC_ALL rta_events_block_equal)) >>
  simp[] >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  mp_tac (Q.INST [`fuel` |-> `n`,`ctx` |-> `C`] (SPEC_ALL rta_block_pair_supply)) >>
  simp[] >> strip_tac >>
  Cases_on `run_block n C bb s` >> Cases_on `run_block n C bb' t` >>
  fs[result_equiv_def]
  >- (rename1 `run_block_entry n C bb s = OK u0` >>
      rename1 `run_block_entry n C bb' t = OK u1` >>
      `u1.vs_halted = u0.vs_halted` by metis_tac[blockPrefixEquivTheory.state_equiv_halted] >>
      Cases_on `u0.vs_halted` >> simp[] >> first_x_assum irule >> simp[]) >>
  metis_tac[rta_events_revert_label]
QED

(* The function-pair premise of prefix_in_of_fn_events across RevertToAssert,
   as ae_fn_events has it across AssignElimination. *)
Theorem rta_function_events:
  ^rta_stage_in ==>
  ^(prefix_in_of_fn_events |> concl |> dest_imp |> fst |> strip_conj |> hd)
Proof
  strip_tac >>
  drule_all rta_stage_functions >> strip_tac >>
  simp[LIST_REL_EL_EQN] >>
  qpat_x_assum `LIST_REL (\f g. wf_function f /\ _) _ _` mp_tac >>
  simp[LIST_REL_EL_EQN] >> strip_tac >>
  rpt strip_tac >>
  rename1 `k < LENGTH C'.ctx_functions` >>
  qpat_x_assum `!m. m < LENGTH C.ctx_functions ==> _`
    (qspec_then `k` mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `EL k C'.ctx_functions = FST _` (K ALL_TAC) >> simp[] >>
  `MEM (EL k C.ctx_functions) C.ctx_functions /\
    MEM (EL k C'.ctx_functions) C'.ctx_functions` by simp[EL_MEM] >>
  `^rta_in` by gvs[o1_run_state_ok_def] >>
  `?sp. EL k C'.ctx_functions =
       FST (rtaDefs$rta_transform_function_supply sp (EL k C.ctx_functions)) /\
       ir_supply_inst_ok sp /\ ir_supply_covers_fn sp (EL k C.ctx_functions)` by
    (irule rta_keep2_supply >> simp[] >>
     qexistsl_tac [`C`,`C'`,`D`,`rpolicy`,`view`,`vs`] >> simp[]) >>
  qexists_tac `[]` >> simp[] >>
  conj_tac
  >- (irule rta_events_equal >> fs[fn_entry_state_def,stateEquivProofsTheory.state_equiv_refl]) >>
  `terminates (run_blocks n' ctx (EL k C.ctx_functions) s) ==>
    frame_result_rel (run_blocks n' ctx (EL k C.ctx_functions) s)
      (run_blocks n' ctx
        (FST (rtaDefs$rta_transform_function_supply sp (EL k C.ctx_functions))) s)` by
    (strip_tac >> irule rta_supply_function_frame_sim >> simp[]) >>
  Cases_on `run_blocks n' ctx (EL k C.ctx_functions) s` >>
  fs[terminates_def,frame_result_rel_def] >>
  Cases_on `run_blocks n' ctx
    (FST (rtaDefs$rta_transform_function_supply sp (EL k C.ctx_functions))) s` >>
  fs[stateFrameTheory.execution_frame_def,venom_state_component_equality] >-
    (qpat_assum `run_blocks _ _ (FST _) _ = Halt _`
       (EXISTS_TAC o rand o rhs o concl) >> simp[])
  >- (qpat_assum `run_blocks _ _ (FST _) _ = IntRet _ _`
       (EXISTS_TAC o rand o rhs o concl) >> simp[])
QED

Theorem rta_stage_prefix:
  ^rta_stage_in ==> ^(prefix_in ``C:venom_context`` ``C':venom_context``)
Proof
  strip_tac >>
  mp_tac rta_function_events >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac prefix_in_of_fn_events >> impl_tac >-
    (asm_rewrite_tac[] >> fs[ctx_pass_stage_def,o1_run_state_ok_def,o1_initial_state_ok_def]) >>
  simp[]
QED

(* RevertToAssert at position 22, every function, INVOKE included. *)
Theorem rta_run_stage:
  ^rta_run_stage_term
Proof
  strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  mp_tac rta_whole_context_sim >> impl_tac >-
    (asm_rewrite_tac[] >> fs[o1_ctx_shape_at_def, EVERY_MEM] >> conj_tac
     >- (rpt strip_tac >>
         `MEM fn C.ctx_functions /\ fn.fn_name = name` by
           metis_tac[venomInstTheory.lookup_function_MEM, lookup_function_selected_name] >>
         qpat_assum `!f. MEM f C.ctx_functions ==> o1_fn_shape_at _ _ f`
           (mp_tac o REWRITE_RULE[o1_fn_shape_at_def] o UNDISCH o Q.SPEC `fn`) >> simp[]) >>
     rpt strip_tac >> res_tac >> fs[o1_fn_shape_at_def]) >>
  strip_tac >>
  mp_tac rta_run_stage_src_inv >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac rta_stage_prefix >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  asm_rewrite_tac[]
QED

(* AlgebraicOptimization at positions 5, 16.
   - wf_ssa: R8 at 4 and 15; o2_label_positions_ok: the shape;
   - ir_supply_covers_fn: the step's ir_supply_covers_unit;
   - ir_supply_inst_ok of each step's supply: owed by the walk member's
     supply part (2026-12-19 walk step ruling), which threads
     ir_supply_inst_ok from the initial supply through every step;
   - outputs unset at entry: every frame starts with no variables. *)
Overload ao_opcode_counts[local] = ``
  \g g'.
    (EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts g') ==>
     EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts g)) /\
    LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts g')) <=
    LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts g))``

Triviality ao_chunk_opcode_count:
  inst_wf i /\ ((opc = DALLOCA \/ opc = DLOAD) \/ opc = PARAM) ==>
  LENGTH (FILTER (\j. j.inst_opcode = opc)
    (ao_transform_inst dfg ra lbl idx live fr i)) =
  LENGTH (FILTER (\j. j.inst_opcode = opc) [i])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> Cases_on `i.inst_opcode = opc`
  >- (`ao_transform_inst dfg ra lbl idx live fr i = [ao_resolve_iszero_inst live i]` by
        (irule algebraicOptShapeProofsTheory.ao_transform_inst_residual_singleton >> fs[MEM]) >>
      simp[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields]) >>
  simp[FILTER_EQ_NIL, EVERY_MEM] >> rpt strip_tac >> rename1 `MEM j _` >>
  `j = ao_resolve_iszero_inst live i` by
    (Cases_on `opc = DLOAD`
     >- metis_tac[o2WalkAlgebraicTheory.ao_transform_inst_dload_origin] >>
     irule o2WalkAlgebraicTheory.ao_transform_inst_protected_origin >>
     fs[] >> metis_tac[]) >>
  gvs[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields]
QED

Triviality ao_put_opcode_count:
  fn_inst_ids_distinct g /\ FIND (\i. i.inst_id = id) (fn_insts g) = SOME i /\
  inst_wf i /\ ((opc = DALLOCA \/ opc = DLOAD) \/ opc = PARAM) /\
  out = ao_transform_inst dfg ra lbl idx live fr i ==>
  LENGTH (FILTER (\j. j.inst_opcode = opc) (fn_insts (ao_put id out g))) =
  LENGTH (FILTER (\j. j.inst_opcode = opc) (fn_insts g))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (MATCH_MP venomInstTheory.FIND_MEM (ASSUME
    ``FIND (\i. i.inst_id = id) (fn_insts g) = SOME i``)) >>
  simp[MEM_SPLIT] >> strip_tac >>
  drule venomInstTheory.FIND_P >> simp[] >> disch_tac >>
  drule_all algebraicOptFoldStepScratchTheory.ao_put_insts >> disch_tac >>
  drule_all ao_chunk_opcode_count >> strip_tac >>
  qpat_x_assum `i.inst_id = id` (SUBST1_TAC o SYM) >>
  asm_simp_tac bool_ss [FILTER_APPEND, LENGTH_APPEND]
QED

Triviality ao_cmp_flip_apply_inst_opcode_count:
  (!opc w op. ALOOKUP flips inst.inst_id = SOME (opc,w,op) ==>
    is_comparator inst.inst_opcode /\ is_comparator opc) /\
  (MEM inst.inst_id removes ==> inst.inst_opcode = ISZERO) /\
  (!out id v. ALOOKUP named inst.inst_id = SOME (out,id,v) ==> inst.inst_opcode = ASSERT) /\
  ~is_comparator opc /\ opc <> ISZERO /\ opc <> ASSIGN ==>
  LENGTH (FILTER (\j. j.inst_opcode = opc)
    (ao_cmp_flip_apply_inst flips removes named inst)) =
  LENGTH (FILTER (\j. j.inst_opcode = opc) [inst])
Proof
  strip_tac >>
  simp[algebraicOptDefsTheory.ao_cmp_flip_apply_inst_def] >>
  rpt CASE_TAC >> gvs[] >> metis_tac[]
QED

Triviality ao_chunk_filter_count:
  !xs. (!i. MEM i xs ==> LENGTH (FILTER P (m i)) = LENGTH (FILTER P [i])) ==>
    LENGTH (FILTER P (FLAT (MAP m xs))) = LENGTH (FILTER P xs)
Proof
  Induct >> simp[FILTER_APPEND] >> rpt strip_tac >>
  Cases_on `P h` >> fs[] >> metis_tac[]
QED

Triviality ao_flip_user_param_count:
  fn_inst_ids_distinct g /\ set out SUBSET set (fn_insts g) /\
  ao_cmp_flip_function_supply (dfg_build_function g) s out g = (g',s') ==>
  LENGTH (fn_user_param_insts g') = LENGTH (fn_user_param_insts g)
Proof
  strip_tac >>
  drule_then strip_assume_tac algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases
  >- simp[] >>
  drule_all_then strip_assume_tac algebraicOptWfProofsTheory.ao_cmp_flip_scan_lookup_safety >>
  `!i out id v. MEM i (fn_insts g) /\ ALOOKUP named i.inst_id = SOME (out,id,v) ==>
     i.inst_opcode = ASSERT` by
    (rpt strip_tac >>
     `MEM i.inst_id (MAP FST inserts)` by
       metis_tac[algebraicOptSupplyProofsTheory.ao_name_inserts_supply_lookup_key] >>
     Cases_on `ALOOKUP inserts i.inst_id` >> fs[alistTheory.ALOOKUP_NONE] >>
     PairCases_on `x` >> metis_tac[]) >>
  `!i. MEM i (fn_insts g) ==>
    LENGTH (FILTER (\j. j.inst_opcode = PARAM)
      (ao_cmp_flip_apply_inst flips removes named i)) =
    LENGTH (FILTER (\j. j.inst_opcode = PARAM) [i])` by
    (rpt strip_tac >> irule ao_cmp_flip_apply_inst_opcode_count >>
     simp[is_comparator_def] >> metis_tac[is_comparator_def]) >>
  Cases_on `g.fn_blocks` >>
  simp[callLayoutDefsTheory.fn_user_param_insts_def,
       callLayoutDefsTheory.fn_entry_insts_def, entry_block_def] >>
  irule ao_chunk_filter_count >> rpt strip_tac >>
  first_x_assum irule >> metis_tac[MEM_fn_insts, MEM]
QED

Triviality ao_flip_dalloca_absent:
  EVERY (\i. i.inst_opcode <> DALLOCA) (fn_insts g) /\
  ao_cmp_flip_function_supply dfg s out g = (g',s') ==>
  EVERY (\i. i.inst_opcode <> DALLOCA) (fn_insts g')
Proof
  strip_tac >> drule_then strip_assume_tac algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases >>
  gvs[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts, EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF] >>
  drule algebraicOptWfProofsTheory.ao_cmp_flip_scan_opcodes >> simp[EVERY_MEM, pairTheory.FORALL_PROD] >>
  rpt strip_tac >>
  rename1 `MEM hit (ao_cmp_flip_apply_inst _ _ _ inst)` >>
  mp_tac (Q.INST [`excluded` |-> `DALLOCA`, `i` |-> `inst`, `inserts` |-> `named`]
    o2ScfgOpcodeAbsenceAlgebraicTheory.apply_flip_opcode_absence) >>
  impl_tac >- (simp[] >> fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> fs[is_comparator_def]) >>
  simp[EXISTS_MEM, combinTheory.o_DEF] >> qexists_tac `hit` >> simp[]
QED

Triviality ao_visit_opcode_counts:
  fn_inst_ids_distinct g /\ EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts g) /\
  EVERY inst_wf (fn_insts g) /\
  ao_visit ra (ao_compute_fn_iszero_targets f0) (g,s) p = (g',s') ==>
  EVERY inst_wf (fn_insts g') /\ ao_opcode_counts g g'
Proof
  strip_tac >> PairCases_on `p` >>
  Cases_on `FIND (\i. i.inst_id = p2) (fn_insts g)` >- gvs[algebraicOptDefsTheory.ao_visit_def] >>
  rename1 `FIND _ _ = SOME i` >> Cases_on `ao_alloc_fresh s` >>
  rename1 `ao_alloc_fresh s = (fr,next)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)` >>
  qabbrev_tac `out = ao_transform_inst
    (dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] g)) ra p0 p1 live fr i` >>
  qabbrev_tac `put = ao_put p2 out g` >>
  imp_res_tac venomInstTheory.FIND_MEM >> imp_res_tac venomInstTheory.FIND_P >>
  `inst_wf i` by fs[EVERY_MEM] >>
  `EVERY inst_wf out` by
    (simp[Abbr `out`] >> irule o2WalkAlgebraicTheory.ao_transform_inst_wf >> simp[] >>
     qexists_tac `fn_insts f0` >> simp[Abbr `live`, algebraicOptDefsTheory.ao_compute_fn_iszero_targets_def,
        algebraicOptChainProofsTheory.ao_live_targets_subset]) >>
  `EVERY inst_wf (fn_insts put) /\ set out SUBSET set (fn_insts put)` by
    (qpat_assum `MEM i (fn_insts g)` (mp_tac o REWRITE_RULE[MEM_SPLIT]) >> strip_tac >>
     rename1 `fn_insts g = front ++ i::back` >>
     mp_tac (Q.INST [`g` |-> `g`, `i` |-> `i`, `front` |-> `front`, `back` |-> `back`,
                    `out` |-> `out`] algebraicOptFoldStepScratchTheory.ao_put_insts) >>
     fs[Abbr `put`, EVERY_APPEND, SUBSET_DEF, MEM_APPEND]) >>
  drule_then (assume_tac o CONJUNCT1) algebraicOptSupplyProofsTheory.ao_alloc_fresh_props >>
  `fn_inst_ids_distinct put` by
    (simp[Abbr `put`] >> irule algebraicOptShapeProofsTheory.ao_put_ids_distinct >> simp[] >>
     qexistsl_tac [`fr`, `s`, `next`] >> simp[Abbr `out`, algebraicOptShapeProofsTheory.ao_transform_inst_layout]) >>
  `ao_cmp_flip_function_supply (dfg_build_function put) next out put = (g',s')` by
    (gvs[algebraicOptDefsTheory.ao_visit_def, Abbr `put`, Abbr `out`, Abbr `live`] >>
     metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg]) >>
  drule_all_then (assume_tac o CONJUNCT1) algebraicOptFlipOriginScratchTheory.ao_cmp_flip_function_protected_origin >>
  `!opc. opc = DALLOCA \/ opc = DLOAD ==> LENGTH (FILTER (\i. i.inst_opcode = opc) (fn_insts put)) =
    LENGTH (FILTER (\i. i.inst_opcode = opc) (fn_insts g))` by
    (gen_tac >> disch_tac >> mp_tac (Q.INST
       [`g` |-> `g`, `id` |-> `p2`, `i` |-> `i`, `out` |-> `out`, `opc` |-> `opc`,
        `dfg` |-> `dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] g)`,
        `ra` |-> `ra`, `lbl` |-> `p0`, `idx` |-> `p1`, `live` |-> `live`, `fr` |-> `fr`]
       ao_put_opcode_count) >> simp[Abbr `put`, Abbr `out`]) >>
  simp[] >> conj_tac
  >- (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM] >> disch_tac >>
      `FILTER (\i. i.inst_opcode = DALLOCA) (fn_insts g) = []` by
        fs[FILTER_EQ_NIL, combinTheory.o_DEF] >>
      `FILTER (\i. i.inst_opcode = DALLOCA) (fn_insts put) = []` by
        (first_x_assum (qspec_then `DALLOCA` mp_tac) >> simp[]) >>
      drule_all (SIMP_RULE bool_ss [GSYM FILTER_EQ_NIL] ao_flip_dalloca_absent) >>
      simp_tac bool_ss [GSYM FILTER_NEQ_NIL, EXISTS_MEM]) >>
  mp_tac (Q.INST [`dfg` |-> `dfg_build_function put`, `s` |-> `next`, `g` |-> `put`]
    o2ScfgOpcodeAbsenceAlgebraicTheory.ao_cmp_flip_dload_count) >> fs[]
QED

Triviality ao_map_counted_opcodes:
  (!i. i.inst_opcode <> DALLOCA ==> (m i).inst_opcode <> DALLOCA) /\
  (!i. i.inst_opcode <> DLOAD ==> (m i).inst_opcode <> DLOAD) /\
  fn_insts g = MAP m (fn_insts f) ==> ao_opcode_counts f g
Proof
  strip_tac >> simp[EVERY_MAP, rich_listTheory.FILTER_MAP, combinTheory.o_DEF] >> conj_tac
  >- (simp[EXISTS_MEM, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  irule LENGTH_FILTER_LEQ_MONO >> metis_tac[]
QED

Triviality ao_fn_opcode_counts:
  o1_fn_shape_at ShapeO2 C f /\
  fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed s f out ==>
  ao_opcode_counts f out.fpo_function
Proof
  strip_tac >> drule lowerDloadPtrStaticTheory.fn_pass_step_input_covers_fn >> strip_tac >>
  `wf_function f /\ fn_inst_wf f` by fs[o1_fn_shape_at_def] >>
  qabbrev_tac `f0 = ao_offset_function f` >>
  `fn_insts f0 = MAP ao_handle_offset_inst (fn_insts f)` by
    simp[Abbr `f0`, algebraicOptMainShapeProofsTheory.ao_offset_function_insts] >>
  `ao_opcode_counts f f0` by
    (irule ao_map_counted_opcodes >> qexists_tac `ao_handle_offset_inst` >>
     simp[] >> conj_tac >> gen_tac >> Cases_on `i.inst_opcode = ADD` >>
     simp[algebraicOptDefsTheory.ao_handle_offset_inst_def] >> rpt CASE_TAC >> gvs[]) >>
  Cases_on `FOLDL (ao_visit (range_analyze f) (ao_compute_fn_iszero_targets f0)) (f0,s) (ao_places f0)` >>
  rename1 `FOLDL _ _ _ = (mid,t)` >>
  `out.fpo_function = ao_post_flip_cmp_function mid` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def, algebraicOptDefsTheory.ao_transform_function_supply_def, Abbr `f0`] >>
  `ao_opcode_counts f0 mid` by
    (mp_tac (Q.SPECL [`ao_places f0`, `f0`, `s`, `mid`, `t`] (Q.INST
       [`Q` |-> `\ps g s. EVERY inst_wf (fn_insts g) /\ ao_opcode_counts f0 g`,
        `ra` |-> `range_analyze f`, `targets` |-> `ao_compute_fn_iszero_targets f0`]
       algebraicOptShapeProofsTheory.ao_fold_ids)) >> impl_tac >- (simp_tac bool_ss [] >> conj_tac
     >- (rpt strip_tac >> drule_all_then strip_assume_tac ao_visit_opcode_counts >>
         metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
     simp[EVERY_MAP, MAP_MAP_o, combinTheory.o_DEF, algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape,
       algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] >>
     imp_res_tac algebraicOptSupplyProofsTheory.ao_initial_inst_id_bound >> fs[EVERY_MAP] >>
     conj_tac >- simp[algebraicOptSupplyProofsTheory.ao_initial_inst_ids_distinct] >>
     simp[EVERY_MEM] >> rpt strip_tac >> irule algebraicOptMainShapeProofsTheory.ao_handle_offset_inst_wf >>
     fs[fn_inst_wf_def] >> metis_tac[venomFnInstsProofsTheory.fn_insts_mem_block]) >> simp[]) >>
  `ao_opcode_counts mid out.fpo_function` by
    (irule ao_map_counted_opcodes >> qexists_tac `ao_post_flip_cmp_inst` >>
     simp[algebraicOptSsaCmpProofsTheory.ao_post_cmp_function_insts] >>
     conj_tac >> gen_tac >> disch_tac >> irule o2ScfgOpcodeAbsenceAlgebraicTheory.post_flip_cmp_opcode_absence >> simp[]) >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Triviality ao_visit_user_param_count:
  fn_inst_ids_distinct g /\ EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts g) /\
  EVERY inst_wf (fn_insts g) /\
  ao_visit ra targets (g,s) p = (g',s') ==>
  LENGTH (fn_user_param_insts g') = LENGTH (fn_user_param_insts g)
Proof
  strip_tac >> PairCases_on `p` >>
  Cases_on `FIND (\i. i.inst_id = p2) (fn_insts g)` >- gvs[algebraicOptDefsTheory.ao_visit_def] >>
  rename1 `FIND _ _ = SOME i` >> Cases_on `ao_alloc_fresh s` >>
  rename1 `ao_alloc_fresh s = (fr,next)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) targets` >>
  qabbrev_tac `out = ao_transform_inst
    (dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] g)) ra p0 p1 live fr i` >>
  qabbrev_tac `put = ao_put p2 out g` >>
  imp_res_tac venomInstTheory.FIND_MEM >> imp_res_tac venomInstTheory.FIND_P >>
  `inst_wf i` by fs[EVERY_MEM] >>
  `set out SUBSET set (fn_insts put)` by (simp[Abbr `put`, SUBSET_DEF] >> metis_tac[algebraicOptFoldStepScratchTheory.ao_put_member]) >>
  drule_then (assume_tac o CONJUNCT1) algebraicOptSupplyProofsTheory.ao_alloc_fresh_props >>
  `fn_inst_ids_distinct put` by
    (simp[Abbr `put`] >> irule algebraicOptShapeProofsTheory.ao_put_ids_distinct >> simp[] >>
     qexistsl_tac [`fr`,`s`,`next`] >> simp[Abbr `out`, algebraicOptShapeProofsTheory.ao_transform_inst_layout]) >>
  `ao_cmp_flip_function_supply (dfg_build_function put) next out put = (g',s')` by
    (gvs[algebraicOptDefsTheory.ao_visit_def, Abbr `put`, Abbr `out`, Abbr `live`] >>
     metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg]) >>
  drule_all_then assume_tac ao_flip_user_param_count >>
  `LENGTH (fn_user_param_insts put) = LENGTH (fn_user_param_insts g)` suffices_by metis_tac[] >>
  Cases_on `g.fn_blocks` >>
  simp[Abbr `put`, algebraicOptDefsTheory.ao_put_def, callLayoutDefsTheory.fn_user_param_insts_def,
       callLayoutDefsTheory.fn_entry_insts_def, entry_block_def] >>
  irule ao_chunk_filter_count >> rpt strip_tac >> rename1 `MEM u _` >>
  Cases_on `u.inst_id = p2` >> simp[] >>
  `MEM u (fn_insts g)` by metis_tac[MEM_fn_insts, MEM] >>
  `u = i` by metis_tac[venomFnInstsProofsTheory.fn_insts_id_unique] >>
  mp_tac (Q.INST [`opc` |-> `PARAM`, `dfg` |-> `dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] g)`,
    `lbl` |-> `p0`, `idx` |-> `p1`] ao_chunk_opcode_count) >> simp[Abbr `out`]
QED

Theorem ao_fn_user_param_count:
  o1_fn_shape_at ShapeO2 C f /\
  fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed s f out ==>
  LENGTH (fn_user_param_insts out.fpo_function) = LENGTH (fn_user_param_insts f)
Proof
  strip_tac >> drule lowerDloadPtrStaticTheory.fn_pass_step_input_covers_fn >> strip_tac >>
  `wf_function f /\ fn_inst_wf f` by fs[o1_fn_shape_at_def] >>
  qabbrev_tac `f0 = ao_offset_function f` >>
  `fn_insts f0 = MAP ao_handle_offset_inst (fn_insts f)` by simp[Abbr `f0`, algebraicOptMainShapeProofsTheory.ao_offset_function_insts] >>
  `!i. (ao_handle_offset_inst i).inst_opcode = PARAM <=> i.inst_opcode = PARAM` by
    (gen_tac >> simp[algebraicOptDefsTheory.ao_handle_offset_inst_def] >> rpt CASE_TAC >> gvs[]) >>
  `LENGTH (fn_user_param_insts f0) = LENGTH (fn_user_param_insts f)` by
    (Cases_on `f.fn_blocks` >> simp[Abbr `f0`, callLayoutDefsTheory.fn_user_param_insts_def,
       callLayoutDefsTheory.fn_entry_insts_def, entry_block_def, rich_listTheory.FILTER_MAP, combinTheory.o_DEF]) >>
  Cases_on `FOLDL (ao_visit (range_analyze f) (ao_compute_fn_iszero_targets f0)) (f0,s) (ao_places f0)` >>
  rename1 `FOLDL _ _ _ = (mid,t)` >>
  `out.fpo_function = ao_post_flip_cmp_function mid` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def, algebraicOptDefsTheory.ao_transform_function_supply_def, Abbr `f0`] >>
  `LENGTH (fn_user_param_insts mid) = LENGTH (fn_user_param_insts f0)` by
    (mp_tac (Q.SPECL [`ao_places f0`,`f0`,`s`,`mid`,`t`] (Q.INST
       [`Q` |-> `\ps g s. EVERY inst_wf (fn_insts g) /\ LENGTH (fn_user_param_insts g) = LENGTH (fn_user_param_insts f0)`,
        `ra` |-> `range_analyze f`,`targets` |-> `ao_compute_fn_iszero_targets f0`]
       algebraicOptShapeProofsTheory.ao_fold_ids)) >> impl_tac >- (simp_tac bool_ss [] >> conj_tac
     >- (rpt strip_tac >> drule_all_then strip_assume_tac ao_visit_opcode_counts >>
         drule_all_then assume_tac ao_visit_user_param_count >> metis_tac[]) >>
     simp[EVERY_MAP, MAP_MAP_o, combinTheory.o_DEF, algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape,
          algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt, algebraicOptSupplyProofsTheory.ao_initial_inst_ids_distinct] >>
     imp_res_tac algebraicOptSupplyProofsTheory.ao_initial_inst_id_bound >>
     fs[EVERY_MAP, algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape, fn_inst_wf_def, EVERY_MEM] >>
     metis_tac[algebraicOptMainShapeProofsTheory.ao_handle_offset_inst_wf, venomFnInstsProofsTheory.fn_insts_mem_block]) >> simp[]) >>
  `!i. (ao_post_flip_cmp_inst i).inst_opcode = PARAM <=> i.inst_opcode = PARAM` by
    (gen_tac >> mp_tac (Q.INST [`i` |-> `i`] o2AlgebraicAlignmentScratchTheory.ao_post_flip_cmp_inst_operands) >>
     Cases_on `is_comparator i.inst_opcode` >> simp[] >> strip_tac >> fs[is_comparator_def]) >>
  Cases_on `mid.fn_blocks` >>
  gvs[algebraicOptDefsTheory.ao_post_flip_cmp_function_def, callLayoutDefsTheory.fn_user_param_insts_def,
      callLayoutDefsTheory.fn_entry_insts_def, entry_block_def, rich_listTheory.FILTER_MAP, combinTheory.o_DEF]
QED

Triviality ao_ctx_opcode_counts:
  !fs gs. LIST_REL ao_opcode_counts fs gs ==>
  (EXISTS (\f. EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts f)) gs ==>
   EXISTS (\f. EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts f)) fs) /\
  SUM (MAP (\f. LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts f))) gs) <=
  SUM (MAP (\f. LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts f))) fs)
Proof
  Induct >> Cases_on `gs` >> simp[] >> rpt strip_tac >> res_tac >>
  metis_tac[arithmeticTheory.LESS_EQ_LESS_EQ_MONO]
QED

Theorem ao_no_new_dalloca:
  ctx_pass_stage rpolicy (CFP_Simple VP_AlgebraicOptimization) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\
  ^(ok_supply_steps ``CFP_Simple VP_AlgebraicOptimization`` ``C:venom_context`` ``C':venom_context``) ==>
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  ctx_dload_count C' <= ctx_dload_count C
Proof
  strip_tac >> simp[ctx_has_dalloca_def, lowerDloadDefsTheory.ctx_dload_count_def] >>
  irule ao_ctx_opcode_counts >> fs[LIST_REL_EL_EQN, fnScheduleContextShapeTheory.o1_ctx_shape_at_components, EVERY_EL] >>
  rpt strip_tac >> `n < LENGTH C.ctx_functions` by fs[] >>
  res_tac >> drule_all ao_fn_opcode_counts >> simp[]
QED

Theorem ao_stage_fmp_free:
  ^(mk_imp (fst (dest_imp ao_run_stage_term),
      ``EVERY (\f. f.fn_eom = NONE) C'.ctx_functions /\ fmp_free_ctx C'``))
Proof
  strip_tac >>
  qpat_x_assum `LIST_REL (\f g. ?unit s out. _ /\ ir_supply_inst_ok s /\ _) _ _` (K ALL_TAC) >>
  fs[src_inv_of_def, ctx_pass_stage_def, fmp_free_ctx_def, EVERY_MEM,
     fnScheduleContextShapeTheory.o1_ctx_shape_at_components] >>
  `!g. MEM g C'.ctx_functions ==>
       g.fn_eom = NONE /\ g.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok g` by
    (gen_tac >> disch_tac >>
     drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
     pop_assum mp_tac >> BETA_TAC >> strip_tac >>
     rename1 `fn_pass_step _ _ observed s f out` >>
     `o1_fn_shape_at ShapeO2 observed.cu_context f` by
       (qpat_assum `!f. MEM f C.ctx_functions ==> o1_fn_shape_at _ _ f`
          (drule_then assume_tac) >>
        mp_tac (Q.INST [`ctx'` |-> `observed.cu_context`, `ctx` |-> `C`, `shape` |-> `ShapeO2`, `fn` |-> `f`]
          fnScheduleContextShapeTheory.o1_fn_shape_at_ctx_eq) >> simp[]) >>
     `ssa_form f` by
       (qpat_assum `!f. MEM f C.ctx_functions ==> o2_fn_row_djmp_inv j f` (drule_then mp_tac) >>
        Cases_on `j = 4` >> fs[MEM, o2_fn_row_djmp_inv_def, o2_fn_row_def, wf_ssa_def]) >>
     qpat_assum `!f. MEM f C.ctx_functions ==> f.fn_eom = NONE` (drule_then assume_tac) >>
     qpat_assum `!f. MEM f C.ctx_functions ==> f.fn_fmp_signature = NONE /\ _`
       (drule_then strip_assume_tac) >>
     drule_all_then assume_tac (SPEC_ALL o2RowAlgebraicFmpTheory.o2_algebraic_opt_pre_fmp_syntax_ok) >>
     `?t. ao_transform_function_supply s f = (g,t)` by
       (Cases_on `ao_transform_function_supply s f` >>
        gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
     pop_assum mp_tac >> simp[algebraicOptDefsTheory.ao_transform_function_supply_def] >> CASE_TAC >> strip_tac >>
     drule_then strip_assume_tac algebraicOptSsaCmpProofsTheory.ao_visit_fold_fields >>
     gvs[algebraicOptDefsTheory.ao_post_flip_cmp_function_def, ir_function_accfupds] >>
     qpat_assum `_ = out.fpo_function` (ONCE_REWRITE_TAC o single o GSYM) >> simp[]) >>
  conj_tac >> gen_tac >> disch_tac >> first_x_assum drule >> simp[]
QED

(* The pass's image fn' of a function fn, over a state s0 a run of fn starts in:
   g is the function before the last comparator flip, and cs gives each block's
   chunks, one for each source instruction and ended by that instruction's
   image. *)
Overload "ao_fn_image"[local] = ``
  \C fn s0 fn' truthy flipped g supply cs.
    ao_place_inv C (ao_offset_function fn) s0 truthy flipped [] g supply /\
    ao_event_sites C (ao_offset_function fn) g /\
    fn' = algebraicOptDefs$ao_post_flip_cmp_function g /\
    !lbl bb b.
      lookup_block lbl (ao_offset_function fn).fn_blocks = SOME bb /\
      lookup_block lbl g.fn_blocks = SOME b ==>
      b.bb_instructions = FLAT (cs lbl) /\
      LIST_REL (\i c.
        ao_place C (ao_offset_function fn) s0 (ao_value_rel truthy flipped)
          bb i c /\
        (LAST c).inst_id = i.inst_id) bb.bb_instructions (cs lbl)``;

(* The source at i, the target at a member m of i's chunk in g.  t0 is the
   target at the head of the chunk, t is t0 after the members before m.  Head
   and saved frames alike, each over the state its own source run starts in; a
   saved target frame waits at its call. *)
Definition ao_pull_pair_def:
  ao_pull_pair C C' stk PG G tn fn i s stk' PG' G' tn' fn' j t <=>
    tn' with t_var := FEMPTY = tn with t_var := FEMPTY /\
    EVERY (\f'. f'.cf_inst.inst_opcode = INVOKE) stk' /\
    ?rs s0.
      o1ContractSimplifyCfgSrcFrame$scfg_root_history C stk rs fn s0 /\
      frame_reach C fn s0 i s /\
      LIST_REL (\(f,s0) f'.
        lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME f'.cf_fn /\
        active_inst f'.cf_fn f'.cf_inst f'.cf_state /\
        f'.cf_params = f.cf_params /\
        keep2_ghosts f.cf_fn f'.cf_fn f.cf_prov (entry_taint with t_var := f.cf_tvar)
          f'.cf_prov (entry_taint with t_var := f'.cf_tvar) /\
        ?truthy flipped g supply cs k bb front m post t0.
          ao_fn_image C f.cf_fn s0 f'.cf_fn truthy flipped g supply cs /\
          lookup_block f.cf_state.vs_current_bb
            (ao_offset_function f.cf_fn).fn_blocks = SOME bb /\
          get_instruction bb f.cf_state.vs_inst_idx =
            SOME (algebraicOptDefs$ao_handle_offset_inst f.cf_inst) /\
          EL f.cf_state.vs_inst_idx (cs f.cf_state.vs_current_bb) =
            front ++ m::post /\
          f'.cf_inst = algebraicOptDefs$ao_post_flip_cmp_inst m /\
          ao_same_frame f.cf_state t0 /\
          t0.vs_inst_idx =
            LENGTH (FLAT (TAKE f.cf_state.vs_inst_idx
              (cs f.cf_state.vs_current_bb))) /\
          (!x. MEM x (fn_ir_vars (ao_offset_function f.cf_fn)) ==>
               ao_value_rel truthy flipped x (lookup_var x f.cf_state)
                 (lookup_var x t0)) /\
          ao_cmp_exec_chunk k C front t0 = OK f'.cf_state)
        (ZIP (<| cf_fn := fn; cf_inst := i; cf_state := s; cf_params := PG;
                 cf_prov := G; cf_tvar := tn.t_var |> :: stk, s0::rs))
        (<| cf_fn := fn'; cf_inst := j; cf_state := t; cf_params := PG';
            cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
End

(* Every state of a frame's run is reached by a source prefix, at a fuel as
   large as asked. *)
Theorem ao_frame_source_prefix:
  wf_function f /\ frame_reach C f s0 i t ==>
  !m. ?n k. m <= k /\ ao_source_prefix C f s0 n k F t
Proof
  qsuff_tac
    `!C f s0 i t. frame_reach C f s0 i t ==> wf_function f ==>
       !m. ?n k. m <= k /\ ao_source_prefix C f s0 n k F t`
  >- metis_tac[] >>
  ho_match_mp_tac frame_reach_strongind >> rpt conj_tac >> rpt strip_tac
  >- (fs[enters_block_def] >>
      qexistsl_tac [`SUC m`, `m`] >>
      simp[] >>
      irule (cj 2 algebraicOptReachabilityProofsTheory.ao_source_prefix_rules) >>
      metis_tac[cj 1 algebraicOptReachabilityProofsTheory.ao_source_prefix_rules])
  >- (rename1 `step_inst fuel C i s = OK u` >>
      qpat_x_assum `wf_function _ ==> _` drule >>
      disch_then (qspec_then `MAX fuel m` strip_assume_tac) >>
      drule frame_reach_active >> strip_tac >>
      fs[wf_function_def] >>
      drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
      strip_tac >>
      `step_inst k C i s = OK u` by
        (sg `terminates (step_inst fuel C i s)` >- simp[terminates_def] >>
         drule step_inst_terminates_mono >> fs[arithmeticTheory.MAX_LE]) >>
      qexistsl_tac [`n`, `k`] >>
      conj_tac >- (fs[arithmeticTheory.MAX_LE] >> decide_tac) >>
      irule (cj 3 algebraicOptReachabilityProofsTheory.ao_source_prefix_rules) >>
      metis_tac[])
  >- (rename1 `step_inst fuel C i s = OK u` >>
      qpat_x_assum `wf_function _ ==> _` drule >>
      disch_then (qspec_then `MAX fuel (SUC m)` strip_assume_tac) >>
      drule frame_reach_active >> strip_tac >>
      fs[enters_block_def, wf_function_def] >>
      drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
      strip_tac >>
      Cases_on `k` >> fs[] >>
      rename1 `fuel <= SUC k` >>
      `step_inst (SUC k) C i s = OK u` by
        (sg `terminates (step_inst fuel C i s)` >- simp[terminates_def] >>
         drule step_inst_terminates_mono >> fs[arithmeticTheory.MAX_LE]) >>
      `ao_source_prefix C f s0 n (SUC k) T u` by
        (irule (cj 4 algebraicOptReachabilityProofsTheory.ao_source_prefix_rules) >>
         metis_tac[]) >>
      qexistsl_tac [`n`, `k`] >> simp[] >> gvs[] >>
      irule (cj 2 algebraicOptReachabilityProofsTheory.ao_source_prefix_rules) >>
      metis_tac[])
QED

(* The PHIs of the block a frame's run enters next have their values. *)
Theorem ao_source_phis_defined:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ all_reachable f /\
  fn_entry_state f s0 /\ frame_reach C f s0 i s /\
  is_terminator i.inst_opcode /\ step_inst fuel C i s = OK s' /\
  ~s'.vs_halted /\ lookup_block s'.vs_current_bb f.fn_blocks = SOME bb ==>
  ?p. eval_phis s' bb.bb_instructions = OK p
Proof
  strip_tac >>
  drule o1ContractSueTheory.sue_frame_reach_defined >>
  disch_then strip_assume_tac >>
  irule ru_phi_source_success >>
  metis_tac[]
QED

(* The output of an instruction outside this list is never a stale word and
   never a pointer. *)
val ao_plain_excluded = ``
  [ALLOCA; DALLOCA; PARAM; ADD; SUB; ASSIGN; MLOAD; ILOAD; SLOAD; TLOAD;
   MUL; SHL; SHR; SAR; PHI]``;

Overload "ao_plain_ghosts"[local] = ``\fn tv G.
  !d v. MEM d (fn_insts fn) /\ ~MEM d.inst_opcode ^ao_plain_excluded /\
        MEM v d.inst_outputs ==> var_taint tv v = {} /\ FLOOKUP G v = NONE``;

Triviality ao_reachable_plain_output_frames:
  !vs C stk PG G tn fn i s.
    frame_reachable F vs C stk PG G tn fn i s ==> EVERY ssa_form C.ctx_functions ==>
    MEM fn C.ctx_functions /\ ao_plain_ghosts fn tn.t_var G /\
    EVERY (\f. MEM f.cf_fn C.ctx_functions /\
               ao_plain_ghosts f.cf_fn f.cf_tvar f.cf_prov) stk
Proof
  `!is x prev G tn. (!i. MEM i is /\ i.inst_opcode = PHI ==> ~MEM x i.inst_outputs) ==>
     FLOOKUP (phis_prov prev G is) x = FLOOKUP G x /\
     FLOOKUP (phis_taint prev tn is) x = FLOOKUP tn.t_var x` by
    (Induct >> simp[phis_prov_def, phis_taint_def] >> rpt strip_tac >>
     Cases_on `h.inst_opcode = PHI` >>
     fs[phis_prov_def, phis_taint_def, FLOOKUP_set_prov, o2Keep2StepTheory.FLOOKUP_set_var_taint]) >>
  `!i tn s PG G u. ~MEM i.inst_opcode ^ao_plain_excluded ==>
    out_taint tn i s = {} /\ out_prov PG G i u = NONE` by
    (rpt gen_tac >> simp[MEM] >> strip_tac >> conj_tac
     >- (Cases_on `i.inst_operands` >> simp[out_taint_def] >>
         rename1 `i.inst_operands = a::ops` >> Cases_on `ops`
         >- (Cases_on `eval_operand a s` >> simp[out_taint_def]) >>
         rename1 `i.inst_operands = a::b::rest` >> Cases_on `rest` >>
         Cases_on `eval_operand a s` >> simp[out_taint_def]) >>
     simp[out_prov_def]) >>
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac
  >- (simp[entry_taint_def, var_taint_def] >> metis_tac[venomInstTheory.lookup_function_MEM])
  >- (fs[] >> simp[step_taint_def, step_prov_def, var_taint_set, FLOOKUP_set_prov] >>
      rpt gen_tac >> strip_tac >>
      Cases_on `MEM v i.inst_outputs` >> simp[]
      >- (`i = d` by metis_tac[ssa_unique_output, active_inst_mem_fn_insts, EVERY_MEM] >>
          gvs[] >> metis_tac[]) >>
      metis_tac[])
  >- (fs[] >> simp[] >> rpt gen_tac >> strip_tac >>
      rename1 `entry_prov fn u G` >>
      Cases_on `lookup_block u.vs_current_bb fn.fn_blocks` >>
      simp[entry_prov_def, entry_taint_vars_def]
      >- metis_tac[] >>
      rename1 `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` >>
      `!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==> ~MEM v i.inst_outputs` by
        (rpt strip_tac >> rename1 `MEM q bb.bb_instructions` >>
         `q = d` by metis_tac[venomExecProofsTheory.lookup_block_MEM, MEM_fn_insts,
                              ssa_unique_output, EVERY_MEM] >> fs[]) >>
      qpat_assum `!is x prev G tn. _ ==> FLOOKUP (phis_prov prev G is) x = _ /\ _`
        (qspecl_then [`bb.bb_instructions`, `v`, `u.vs_prev_bb`, `G`, `tn`] mp_tac) >>
      impl_tac >- simp[] >> simp[var_taint_def] >> fs[var_taint_def] >> metis_tac[])
  >- (fs[entry_taint_def, var_taint_def] >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
  fs[] >> rpt gen_tac >> strip_tac >>
  simp[var_taint_DRESTRICT, FLOOKUP_DRESTRICT] >> metis_tac[]
QED

Theorem ao_reachable_plain_output:
  EVERY ssa_form C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn i s /\
  MEM d (fn_insts fn) /\
  ~MEM d.inst_opcode
     [ALLOCA; DALLOCA; PARAM; ADD; SUB; ASSIGN; MLOAD; ILOAD; SLOAD; TLOAD;
      MUL; SHL; SHR; SAR; PHI] /\
  MEM v d.inst_outputs ==>
  op_taint tn (Var v) = {} /\ op_prov G (Var v) = NONE
Proof
  strip_tac >> drule_all_then strip_assume_tac ao_reachable_plain_output_frames >>
  qpat_assum `ao_plain_ghosts fn tn.t_var G` (qspecl_then [`d`, `v`] mp_tac) >>
  simp[op_taint_def, op_prov_def, var_taint_def]
QED

val ao_in = fst (dest_imp ao_run_stage_term);
(* i' is the target's instruction: j is the stage's row. *)
val ao_pull_at = ``
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    stk PG G tn fn i s /\
  ~decode_stop G tn fn s /\
  ao_pull_pair C C' stk PG G tn fn i s stk' PG' G' tn' fn' i' t``;

(* cover_noninvoke_noerror at a CODECOPY from a data-section label, which
   label_positions_ok leaves out. *)
Theorem codecopy_label_noerror:
  inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; Label l; sz] /\
  (!op. MEM op inst.inst_operands ==> IS_SOME (eval_operand op s)) ==>
  step_inst fuel C inst s <> Error err
Proof
  strip_tac >>
  `IS_SOME (eval_operand dst s) /\ IS_SOME (eval_operand (Label l) s) /\
   IS_SOME (eval_operand sz s)` by
    (rpt conj_tac >> qpat_assum `!op. MEM op _ ==> _` irule >> simp[]) >>
  drule_all_then (qspecl_then [`s`, `fuel`, `C`] SUBST1_TAC)
    lowerDloadMacroBoundaryTheory.ld_macro_copy_step >>
  Cases_on `eval_operand dst s` >>
  Cases_on `eval_operand (Label l) s` >>
  Cases_on `eval_operand sz s` >> fs[]
QED

(* The one open premise of the rows: a DJMP of the source is no Error. *)
Overload "ao_djmp_source_steps"[local] = ``
  \C i s. i.inst_opcode = DJMP ==> !fuel e. step_inst fuel C i s <> Error e``;

Triviality ao_image_lookup_step:
  !fs gs.
    LIST_REL (\f g. ?observed sp out.
      fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed sp f out /\
      ir_supply_inst_ok sp /\ out.fpo_function = g) fs gs ==>
    !name f g.
      lookup_function name fs = SOME f /\ lookup_function name gs = SOME g ==>
      ?observed sp out.
        fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed sp f out /\
        ir_supply_inst_ok sp /\ out.fpo_function = g
Proof
  Induct_on `fs` >> Cases_on `gs` >> simp[lookup_function_def, FIND_thm] >>
  rpt strip_tac >>
  rename1 `fn_pass_step _ _ _ _ src out` >>
  rename1 `out.fpo_function = dst` >>
  `dst.fn_name = src.fn_name` by
    (qpat_assum `fn_pass_step _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [fn_pass_step_def]) >>
     qpat_assum `out.fpo_function = dst` (fn eq =>
       qpat_assum `out.fpo_function.fn_name = src.fn_name` (ACCEPT_TAC o REWRITE_RULE [eq]))) >>
  Cases_on `src.fn_name = name` >> fs[]
  >- (qexistsl_tac [`observed`,`sp`,`out`] >> asm_rewrite_tac[]) >>
  first_x_assum irule >> qexistsl_tac [`t`, `name`] >> asm_rewrite_tac[lookup_function_def]
QED

Triviality ao_image_chunks:
  ao_place_inv C f0 s0 truthy flipped [] g supply ==>
  ?cs. !lbl bb b.
    lookup_block lbl f0.fn_blocks = SOME bb /\ lookup_block lbl g.fn_blocks = SOME b ==>
    b.bb_instructions = FLAT (cs lbl) /\
    LIST_REL (\i c. ao_place C f0 s0 (ao_value_rel truthy flipped) bb i c /\
                    (LAST c).inst_id = i.inst_id) bb.bb_instructions (cs lbl)
Proof
  strip_tac >> qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss
      [MAP, MEM, algebraicOptFoldStepScratchTheory.ao_place_inv_def,
       algebraicOptFoldStepScratchTheory.ao_fold_shape_def]) >>
  qabbrev_tac `R = \bb b. b.bb_label = bb.bb_label /\ ?chunks.
    b.bb_instructions = FLAT chunks /\
    LIST_REL (\i chunk. ao_place C f0 s0 (ao_value_rel truthy flipped) bb i chunk)
      bb.bb_instructions chunks` >>
  `LIST_REL R f0.fn_blocks g.fn_blocks` by simp[Abbr `R`, LIST_REL_CONJ] >>
  `!bb b. R bb b ==> b.bb_label = bb.bb_label` by simp[Abbr `R`] >>
  simp[GSYM SKOLEM_THM] >> gen_tac >>
  Cases_on `lookup_block lbl f0.fn_blocks` >- (qexists_tac `[]` >> simp[]) >>
  Cases_on `lookup_block lbl g.fn_blocks` >- (qexists_tac `[]` >> simp[]) >>
  mp_tac (Q.SPECL [`f0.fn_blocks`, `g.fn_blocks`, `R`, `lbl`]
    branchOptCheckProofsTheory.lookup_block_LIST_REL) >> simp[] >>
  fs[Abbr `R`] >> rpt strip_tac >>
  rename1 `LIST_REL _ _.bb_instructions parts` >>
  qexists_tac `parts` >> simp[] >>
  irule LIST_REL_mono >> first_assum (irule_at Any) >>
  rw[] >> fs[algebraicOptFoldStepScratchTheory.ao_place_def]
QED

(* The start of a run of a function and of its image: rows entry and call. *)
Theorem ao_fn_image_exists:
  ^ao_in /\ lookup_function name C.ctx_functions = SOME fn /\
  lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_state fn s0 ==>
  ?truthy flipped g supply cs.
    ao_fn_image C fn s0 fn' truthy flipped g supply cs
Proof
  strip_tac >>
  drule ao_image_lookup_step >>
  disch_then (qspecl_then [`name`, `fn`, `fn'`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`observed`,`sp`,`out`] strip_assume_tac) >>
  `MEM fn C.ctx_functions` by (irule lookup_function_MEM >> goal_assum drule) >>
  `o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row_djmp_inv j fn` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM]) >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ all_reachable fn /\
   EVERY o2_label_positions_ok (fn_insts fn)` by
    (drule o1_fn_shape_at_o2_label_positions_ok >> strip_tac >>
     fs[o1_fn_shape_at_def, o2_fn_row_djmp_inv_def, o2_fn_row_def] >>
     Cases_on `j = 4` >> fs[]) >>
  drule lowerDloadPtrStaticTheory.fn_pass_step_input_covers_fn >> strip_tac >>
  qabbrev_tac `f0 = ao_offset_function fn` >>
  qabbrev_tac `ra = range_analyze fn` >>
  Cases_on `FOLDL (ao_visit ra (ao_compute_fn_iszero_targets f0))
    (f0,sp) (ao_places f0)` >> rename1 `FOLDL _ _ _ = (mid,sp1)` >>
  `fn' = ao_post_flip_cmp_function mid` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
        algebraicOptDefsTheory.ao_transform_function_supply_def, Abbr `f0`, Abbr `ra`] >>
  `wf_function f0` by
    (irule algebraicOptOffsetProofsTheory.ao_offset_function_well_formed >>
     qexists_tac `fn` >> simp[Abbr `f0`]) >>
  `wf_ssa f0` by
    (irule algebraicOptOffsetProofsTheory.ao_offset_function_ssa >>
     qexists_tac `fn` >> simp[Abbr `f0`]) >>
  `fn_inst_wf f0` by
    (irule algebraicOptMainShapeProofsTheory.ao_offset_function_inst_wf >>
     qexists_tac `fn` >> simp[Abbr `f0`]) >>
  `all_reachable f0` by
    (irule algebraicOptOffsetProofsTheory.ao_offset_all_reachable >>
     qexists_tac `fn` >> simp[Abbr `f0`]) >>
  `EVERY o2_label_positions_ok (fn_insts f0)` by
    (mp_tac (Q.SPECL [`fn`, `f0`]
       algebraicOptMainShapeProofsTheory.ao_offset_function_label_contract) >>
     impl_tac >- fs[Abbr `f0`] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `ir_supply_covers_fn sp f0` by
    (irule algebraicOptOffsetProofsTheory.ao_offset_function_coverage >>
     qexists_tac `fn` >> simp[Abbr `f0`]) >>
  `ao_ranges_sound C f0 s0 ra` by
    (simp[Abbr `f0`, Abbr `ra`] >>
     mp_tac (Q.INST [`ctx` |-> `C`]
       algebraicOptFoldStepScratchTheory.ao_offset_ranges_sound) >>
     impl_tac >- fs[fn_entry_state_def, lookup_var_def] >> disch_then ACCEPT_TAC) >>
  `ao_place_inv C f0 s0 {} {} (ao_places f0) f0 sp` by
    (irule algebraicOptFoldStepScratchTheory.ao_place_inv_start >>
     fs[fn_entry_state_def, lookup_var_def] >>
     simp[Abbr `f0`, algebraicOptOffsetProofsTheory.ao_offset_entry_label]) >>
  `ao_event_sites C f0 f0` by
    (irule algebraicOptEntryScratchTheory.ao_event_sites_start >> fs[wf_function_def]) >>
  `ao_visit_tracks C f0 s0 ra (K T)` by
    (irule algebraicOptFoldStepScratchTheory.ao_visit_tracks_all >>
     irule algebraicOptFoldStepScratchTheory.ao_visit_comparator_tracks) >>
  qspecl_then [`ao_places f0`, `{}`, `{}`, `f0`, `sp`, `mid`, `sp1`] mp_tac
    (Q.INST [`ctx` |-> `C`] algebraicOptFoldStepScratchTheory.ao_fold_tracks) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`truthy`,`flipped`] strip_assume_tac) >>
  qspecl_then [`ao_places f0`, `{}`, `{}`, `f0`, `sp`, `mid`, `sp1`] mp_tac
    (Q.INST [`ctx` |-> `C`] algebraicOptEntryScratchTheory.ao_fold_event_sites) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then assume_tac >>
  drule ao_image_chunks >> disch_then (qx_choose_then `cs` assume_tac) >>
  qexistsl_tac [`truthy`,`flipped`,`mid`,`sp1`,`cs`] >>
  qpat_x_assum `Abbrev (f0 = _)`
    (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  rpt (first_assum ACCEPT_TAC ORELSE conj_tac)
QED

(* The stage step at AlgebraicOptimization runs the pass's function. *)
Theorem ao_pass_step_function:
  fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed s fn out ==>
  out.fpo_function =
    FST (algebraicOptDefs$ao_transform_function_supply s fn)
Proof
  strip_tac >>
  Cases_on `ao_transform_function_supply s fn` >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]
QED

Triviality ao_pull_resolved_read_origins:
  ssa_form fn /\ set live SUBSET set (ao_compute_fn_iszero_targets fn) /\
  ~MEM opc [JNZ; ASSERT; ASSERT_UNREACHABLE] /\
  ao_resolve_iszero_op live opc op <> op ==>
  ?x y dx dy. op = Var x /\ ao_resolve_iszero_op live opc op = Var y /\
    MEM dx (fn_insts fn) /\ dx.inst_opcode = ISZERO /\ dx.inst_outputs = [x] /\
    MEM dy (fn_insts fn) /\ dy.inst_opcode = ISZERO /\ dy.inst_outputs = [y]
Proof
  strip_tac >> Cases_on `opc = ISZERO` >>
  fs[algebraicOptIszeroPreservationProofsTheory.ao_resolve_iszero_self] >>
  `~(opc = JNZ \/ opc = ASSERT \/ opc = ASSERT_UNREACHABLE)` by fs[MEM] >>
  Cases_on `op` >> fs[algebraicOptDefsTheory.ao_resolve_iszero_op_def, LET_THM] >>
  rename1 `ALOOKUP live x` >>
  Cases_on `ALOOKUP live x` >> fs[] >> rename1 `EL _ chn` >>
  qabbrev_tac `n = LENGTH chn - 1` >> qabbrev_tac `k = 2 - n MOD 2` >>
  qpat_x_assum `(if _ then _ else _) <> _` mp_tac >>
  asm_rewrite_tac [COND_CLAUSES] >>
  Cases_on `(2 < n MOD 2 + n /\ 0 < n) /\ 2 < LENGTH chn + n MOD 2 /\ 0 < LENGTH chn` >> fs[] >> strip_tac >>
  `ALOOKUP (ao_compute_iszero_targets (fn_insts fn)) x = SOME chn` by
    (simp[GSYM algebraicOptDefsTheory.ao_compute_fn_iszero_targets_def] >>
     irule alistTheory.ALOOKUP_ALL_DISTINCT_MEM >>
     simp[algebraicOptChainProofsTheory.ao_compute_fn_iszero_targets_distinct] >>
     qpat_assum `set live SUBSET _` (irule o REWRITE_RULE [SUBSET_DEF]) >>
     irule alistTheory.ALOOKUP_MEM >> first_assum ACCEPT_TAC) >>
  `0 < k /\ k < LENGTH chn /\ 0 < n /\ n < LENGTH chn` by
    (Cases_on `EVEN n` >> fs[Abbr `k`, arithmeticTheory.MOD_2] >>
     fs[Abbr `n`]) >>
  `EL n chn = Var x` by
    (drule_then strip_assume_tac algebraicOptChainProofsTheory.ao_compute_iszero_targets_endpoint >>
     qpat_assum `chn <> []` (mp_tac o MATCH_MP LAST_EL) >>
     simp[arithmeticTheory.PRE_SUB1, Abbr `n`]) >>
  `!j. 0 < j /\ j < LENGTH chn ==>
     ?d v. MEM d (fn_insts fn) /\ d.inst_opcode = ISZERO /\ d.inst_outputs = [v] /\ EL j chn = Var v` by
    (Cases >> simp[] >> rpt strip_tac >>
     drule_all algebraicOptChainProofsTheory.ao_compute_iszero_targets_adjacent >>
     disch_then strip_assume_tac >> goal_assum drule >> simp[]) >>
  first_x_assum (fn th => mp_tac (Q.SPEC `n` th) >> mp_tac (Q.SPEC `k` th)) >>
  simp[] >>
  disch_then (qx_choosel_then [`dy`, `y`] strip_assume_tac) >>
  disch_then (qx_choose_then `dx` strip_assume_tac) >>
  qexistsl_tac [`y`, `dx`, `dy`] >> simp[]
QED

(* Outside JNZ, ASSERT and ASSERT_UNREACHABLE a resolved operand is the operand
   or the output of an ISZERO.  The targets are distinct by
   ao_compute_fn_iszero_targets_distinct. *)
Theorem ao_resolved_operand:
  ssa_form f0 /\
  set live SUBSET set (algebraicOptDefs$ao_compute_fn_iszero_targets f0) /\
  ~MEM opc [JNZ; ASSERT; ASSERT_UNREACHABLE] ==>
  algebraicOptDefs$ao_resolve_iszero_op live opc op = op \/
  ?v d. algebraicOptDefs$ao_resolve_iszero_op live opc op = Var v /\
        MEM d (fn_insts f0) /\ d.inst_opcode = ISZERO /\ d.inst_outputs = [v]
Proof
  strip_tac >> Cases_on `ao_resolve_iszero_op live opc op = op` >> simp[] >>
  drule_all_then strip_assume_tac ao_pull_resolved_read_origins >>
  qexistsl_tac [`y`, `dy`] >> simp[]
QED

(* The operand of g's ISZERO with output v is no stale word at taint tn. *)
Overload "ao_iszero_operand_clean"[local] = ``\g tn v.
  !d op.
    MEM d (fn_insts g) /\ d.inst_opcode = ISZERO /\
    d.inst_operands = [op] /\ d.inst_outputs = [v] ==>
    op_taint tn op = {}``

(* ao_iszero_operand_taint with each saved frame's row, in the shape of
   ao_reachable_plain_output_frames. *)
Theorem ao_iszero_operand_taint_frames:
  !lo vs C stk PG G tn fn i s.
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
      stk PG G tn fn i s ==>
    EVERY (\fn. wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn) C.ctx_functions /\
    ptr_discipline_of F o2_ptr_ok lo C vs ==>
    MEM fn C.ctx_functions /\ fn_boundary fn (ao_iszero_operand_clean fn tn) s /\
    EVERY (\f. MEM f.cf_fn C.ctx_functions /\
               fn_boundary f.cf_fn
                 (ao_iszero_operand_clean f.cf_fn (tn with t_var := f.cf_tvar))
                 f.cf_state) stk
Proof
  cheat
QED

(* The operand of an ISZERO is no stale word wherever its output is available:
   taint_ok says it at the ISZERO's own step, and in SSA form nothing on the way
   from there writes the operand again.  The top frame of
   ao_iszero_operand_taint_frames; admitted until that one is proved. *)
Theorem ao_iszero_operand_taint:
  EVERY (\fn. wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn) C.ctx_functions /\
  ptr_discipline_of F o2_ptr_ok lo C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    stk PG G tn fn i s ==>
  fn_boundary fn
    (\v. !d op.
       MEM d (fn_insts fn) /\ d.inst_opcode = ISZERO /\
       d.inst_operands = [op] /\ d.inst_outputs = [v] ==>
       op_taint tn op = {}) s
Proof
  cheat
QED

(* The root of a chain is no stale word at a reached use of the chain's end:
   the chain's first ISZERO read it. *)
Theorem ao_chain_root_taint:
  ^ao_in /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    stk PG G tn fn i s /\
  i.inst_opcode <> PHI /\ MEM (Var v) i.inst_operands /\
  ALOOKUP (ao_compute_fn_iszero_targets (ao_offset_function fn)) v = SOME chn ==>
  op_taint tn (HD chn) = {}
Proof
  cheat
QED

(* An operand of these opcodes is no pointer. *)
Theorem ao_scalar_operand_prov:
  EVERY (o2_ptr_ok P) C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn i s /\ MEM op i.inst_operands /\
  MEM i.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; XOR; AND; OR; MUL; Div; SDIV; ISZERO] ==>
  op_prov G op = NONE
Proof
  strip_tac >>
  drule o2PtrProvenanceTheory.o2_frame_reachable_prov_support >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  drule o1LowerDloadGhostTheory.frame_reachable_active_inst >> strip_tac >>
  `o2_ptr_ok P fn` by fs[EVERY_MEM] >>
  `ptr_use_o2_ok P (fn_pv P fn) i` by
    (irule o2RunRemoveUnusedDropTheory.ru_drop_ptr_use >>
     asm_rewrite_tac[] >> conj_tac
     >- (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >>
         strip_tac >> simp[]) >>
     qexists_tac `s` >> asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`pv` |-> `fn_pv P fn`, `P` |-> `P`,
    `G` |-> `G`, `i` |-> `i`]
    o2RunRemoveUnusedDropTheory.ru_drop_scalar_provenance) >>
  impl_tac >-
    (asm_rewrite_tac[] >> qpat_x_assum `MEM i.inst_opcode _` mp_tac >>
     simp[] >> strip_tac >>
     simp[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def]) >>
  disch_then (qspec_then `op` mp_tac) >> simp[]
QED

(* A SUB takes a pointer only as its first operand (affine_pointer_ops in
   o2_ptr_ok), so this is no line of ao_scalar_operand_prov, which speaks of
   every operand. *)
Triviality ao_sub_operand_prov:
  EVERY (o2_ptr_ok P) C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn i s /\
  i.inst_opcode = SUB /\ i.inst_operands = [op1; op2] ==>
  op_prov G op2 = NONE
Proof
  cheat
QED

(* What the pass inserts.  The ASSIGN is an inserted ISZERO whose comparator was
   flipped at a later visit. *)
Theorem ao_inserted_opcodes:
  ^ao_in /\ lookup_function name C.ctx_functions = SOME fn /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  MEM u (fn_insts fn') /\
  ~MEM u.inst_id (MAP (\i. i.inst_id) (fn_insts fn)) ==>
  MEM u.inst_opcode [NOT; XOR; ISZERO] \/
  u.inst_opcode = ASSIGN /\
  ?x d. u.inst_operands = [Var x] /\ MEM d (fn_insts fn) /\
        is_comparator d.inst_opcode /\ MEM x d.inst_outputs
Proof
  strip_tac >>
  drule list_rel_lookup_function >>
  impl_tac >- (rpt gen_tac >> strip_tac >> gvs[fn_pass_step_def]) >>
  disch_then (qspec_then `name` mp_tac) >> simp[optionTheory.OPTREL_def] >> strip_tac >>
  drule_then assume_tac lowerDloadPtrStaticTheory.fn_pass_step_input_covers_fn >>
  `MEM fn C.ctx_functions` by
    (qpat_assum `lookup_function name C.ctx_functions = SOME fn` mp_tac >>
     simp_tac bool_ss [lookup_function_def] >> metis_tac[FIND_MEM]) >>
  `wf_function fn /\ fn_inst_wf fn` by
    fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components, EVERY_MEM, o1_fn_shape_at_def] >>
  `ssa_form fn` by
    (qpat_assum `EVERY (o2_fn_row_djmp_inv j) _`
       (drule_then mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     Cases_on `j = 4` >> fs[o2_fn_row_djmp_inv_def, o2_fn_row_def, wf_ssa_def]) >>
  `?P. o2_ptr_ok P fn` by
    (qpat_assum `src_inv_of _ _ _ C vs` mp_tac >>
     simp_tac (srw_ss()) [src_inv_of_def, ptr_discipline_of_run_ok, EVERY_MEM] >>
     strip_tac >> qexists_tac `P` >>
     qpat_assum `!f. MEM f C.ctx_functions ==> _` (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  qabbrev_tac `f0 = ao_offset_function fn` >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets f0))
    (f0,s) (ao_places f0)` >> rename1 `FOLDL _ _ _ = (mid,t)` >>
  `fn' = ao_post_flip_cmp_function mid` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
        algebraicOptDefsTheory.ao_transform_function_supply_def, Abbr `f0`] >>
  qpat_x_assum `MEM u (fn_insts fn')` mp_tac >>
  simp[algebraicOptSsaCmpProofsTheory.ao_post_cmp_function_insts, MEM_MAP] >>
  disch_then (qx_choose_then `v` strip_assume_tac) >>
  `~MEM v.inst_id (MAP (\i. i.inst_id) (fn_insts fn))` by
    fs[algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape] >>
  mp_tac (Q.INST [`u` |-> `v`, `g` |-> `mid`]
    o2AlgebraicAlignmentScratchTheory.ao_fold_inserted_opcodes) >>
  impl_tac >- (qunabbrev_tac `f0` >> asm_rewrite_tac[]) >>
  strip_tac >> fs[o2AlgebraicAlignmentScratchTheory.ao_post_flip_cmp_inst_operands,
                  is_comparator_def] >> qexists_tac `d` >> simp[]
QED

Triviality ao_pull_current_chunk:
  ao_fn_image C fn s0 fn' truthy flipped g supply cs /\
  lookup_block lbl (ao_offset_function fn).fn_blocks = SOME bb /\
  get_instruction bb idx = SOME (ao_handle_offset_inst i) /\
  EL idx (cs lbl) = c ==>
  (?b. lookup_block lbl g.fn_blocks = SOME b /\ b.bb_instructions = FLAT (cs lbl)) /\
  ao_place C (ao_offset_function fn) s0 (ao_value_rel truthy flipped)
    bb (ao_handle_offset_inst i) c /\
  idx < LENGTH (cs lbl) /\
  EVERY (\m. m.inst_id <> i.inst_id ==>
    ~MEM m.inst_id (MAP (\j. j.inst_id) (fn_insts (ao_offset_function fn)))) c
Proof
  strip_tac >>
  `?b. lookup_block lbl g.fn_blocks = SOME b` by
    (mp_tac (Q.SPECL [`(ao_offset_function fn).fn_blocks`, `g.fn_blocks`,
       `\(b0:basic_block) (b:basic_block). b.bb_label = b0.bb_label`, `lbl`]
       branchOptCheckProofsTheory.lookup_block_LIST_REL) >>
     impl_tac >- gvs[algebraicOptFoldStepScratchTheory.ao_place_inv_def, algebraicOptFoldStepScratchTheory.ao_fold_shape_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  qpat_assum `get_instruction _ _ = _`
    (strip_assume_tac o SIMP_RULE bool_ss [get_instruction_def, AllCaseEqs()]) >>
  qpat_assum `LIST_REL _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [LIST_REL_EL_EQN]) >>
  qpat_x_assum `EL idx (cs lbl) = c` (SUBST_ALL_TAC o SYM) >>
  qpat_assum `!n. n < LENGTH bb.bb_instructions ==> _`
    (qspec_then `idx` mp_tac) >>
  simp[] >>
  `LIST_REL (\i c. ?j. MEM j c /\ j.inst_id = i.inst_id)
       bb.bb_instructions (cs lbl)` by
    (simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
     qpat_assum `!n. n < LENGTH bb.bb_instructions ==> _`
       (qspec_then `n` mp_tac) >> impl_tac >- fs[] >>
     disch_then (strip_assume_tac o REWRITE_RULE
       [algebraicOptFoldStepScratchTheory.ao_place_def] o CONJUNCT1) >>
     rename1 `j.inst_id = (EL n bb.bb_instructions).inst_id` >>
     qexists_tac `j` >> simp[]) >>
  `MEM (ao_handle_offset_inst i, EL idx (cs lbl)) (ZIP (bb.bb_instructions,cs lbl))` by
    (simp[MEM_ZIP, PULL_EXISTS] >> qexists_tac `idx` >> fs[] >>
     metis_tac[]) >>
  qabbrev_tac `parts = cs lbl` >>
  mp_tac (Q.INST [`f0` |-> `ao_offset_function fn`, `ctx` |-> `C`,
    `rest` |-> `[]`, `cs` |-> `parts`, `i` |-> `ao_handle_offset_inst i`,
    `c` |-> `EL idx parts`]
    algebraicOptEntryScratchTheory.ao_place_inv_chunk_split) >>
  impl_tac >- simp[] >> strip_tac >>
  fs[EVERY_MEM, MEM_APPEND, algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >>
  rpt strip_tac >> gvs[] >>
  qpat_assum `!n. n < _ ==> algebraicOptFoldStepScratch$ao_place _ _ _ _ _ _ _ /\ _`
    (qspec_then `idx` (strip_assume_tac o UNDISCH)) >>
  qpat_assum `EL idx bb.bb_instructions = _` (fn inst_eq =>
    qpat_assum `EL idx parts = _` (fn chunk_eq =>
      qpat_assum `algebraicOptFoldStepScratch$ao_place _ _ _ _ _ _ _`
        (ACCEPT_TAC o PURE_REWRITE_RULE [inst_eq, chunk_eq])))
QED

Triviality ao_pull_chunk_members:
  lookup_block lbl g.fn_blocks = SOME b /\ b.bb_instructions = FLAT block_chunks /\
  idx < LENGTH block_chunks /\ EL idx block_chunks = c /\ fn_inst_ids_distinct g ==>
  (!m. MEM m c ==> MEM m (fn_insts g)) /\
  ALL_DISTINCT (MAP (\m. m.inst_id) c)
Proof
  strip_tac >>
  `MEM b g.fn_blocks /\ MEM c block_chunks` by metis_tac[venomExecProofsTheory.lookup_block_MEM, EL_MEM] >>
  conj_tac >- metis_tac[MEM_fn_insts, MEM_FLAT] >>
  `ALL_DISTINCT (MAP (\m. m.inst_id) b.bb_instructions)` by
    (mp_tac (Q.ISPECL [`\bb:basic_block. MAP (\i. i.inst_id) bb.bb_instructions`,
       `g.fn_blocks`, `b:basic_block`] venomFnInstsProofsTheory.all_distinct_flat_map_member) >>
     fs[fn_inst_ids_distinct_def]) >>
  irule venomFnInstsProofsTheory.all_distinct_flat_mem >>
  qexists_tac `MAP (MAP (\m. m.inst_id)) block_chunks` >>
  conj_tac >- (PURE_REWRITE_TAC [GSYM MAP_FLAT] >>
    qpat_assum `b.bb_instructions = FLAT block_chunks` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
    first_assum ACCEPT_TAC) >>
  simp[MEM_MAP] >> qexists_tac `c` >> simp[]
QED

Triviality ao_pull_chunk_before_last:
  ALL_DISTINCT (MAP (\m. m.inst_id) (front ++ m::post)) /\
  (LAST (front ++ m::post)).inst_id = id ==>
  EVERY (\j. j.inst_id <> id) front /\ (m.inst_id <> id ==> post <> [])
Proof
  strip_tac >> Cases_on `post`
  >- (fs[ALL_DISTINCT_APPEND, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `MEM (LAST (h::t):instruction) (h::t)` by simp[MEM_LAST] >>
  fs[LAST_APPEND, ALL_DISTINCT_APPEND, EVERY_MEM, MEM_MAP] >> metis_tac[]
QED

Triviality ao_pull_inserted_outputs:
  ao_place C (ao_offset_function fn) s0 R bb (ao_handle_offset_inst i) c /\
  (!m. MEM m c ==> MEM m (fn_insts g)) /\
  ssa_form g /\ MEM m c /\ m.inst_id <> i.inst_id ==>
  !x. MEM x m.inst_outputs ==> ~MEM x (fn_ir_vars (ao_offset_function fn))
Proof
  strip_tac >> rpt strip_tac >>
  qpat_x_assum `algebraicOptFoldStepScratch$ao_place _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_def]) >>
  `MEM x (ao_handle_offset_inst i).inst_outputs` by metis_tac[] >>
  rename1 `j.inst_id = (ao_handle_offset_inst i).inst_id` >>
  `m = j` by (irule ssa_unique_output >> simp[] >> metis_tac[]) >>
  fs[algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape]
QED

Triviality ao_pull_plain_step_frame:
  MEM i.inst_opcode [NOT; XOR; ISZERO; ASSIGN] /\
  step_inst fuel C i s = OK u ==> ao_same_frame s u
Proof
  simp[MEM] >> strip_tac >> gvs[step_inst_non_invoke, step_inst_base_opcode_eqs,
    exec_pure1_def, exec_pure2_def, exec_read1_def,
    AllCaseEqs(), algebraicOptFoldStepScratchTheory.ao_same_frame_def,
    state_equiv_def, execution_equiv_def, execution_frame_def, update_var_def]
QED

Triviality ao_pull_plain_taint_frame:
  MEM i.inst_opcode [NOT; XOR; ISZERO; ASSIGN] /\
  u.vs_fmp = s.vs_fmp /\ u.vs_allocas = s.vs_allocas ==>
  (step_taint i s u tn) with t_var := FEMPTY = tn with t_var := FEMPTY
Proof
  strip_tac >>
  `new_site_bytes s u = {}` by
    (simp[new_site_bytes_def, EXTENSION, FLOOKUP_DEF] >> metis_tac[]) >>
  fs[MEM] >> gvs[step_taint_def, mem_taint_def,
    step_writes_def, codegenRelTheory.source_memory_write_ranges_def,
    written_taint_def, store_taint_def, imm_taint_def, adopt_reset_def,
    range_bytes_def, EXTENSION, FLOOKUP_DEF] >>
  rpt CASE_TAC >> gvs[ptrDisciplineTheory.taint_component_equality, EXTENSION, GSYM CONJ_ASSOC]
QED

Triviality ao_pull_plain_ghosts:
  keep2_ghosts fn fn' G tn G' tn' /\
  (!v. MEM v i.inst_outputs ==> ~MEM v (fn_ir_vars fn) /\
       MEM v (fn_ir_vars fn') /\ FLOOKUP G v = NONE) /\
  out_prov PG' G' i u = NONE /\ out_taint tn' i s = {} /\
  (step_taint i s u tn') with t_var := FEMPTY = tn' with t_var := FEMPTY ==>
  keep2_ghosts fn fn' G tn (step_prov PG' G' i u) (step_taint i s u tn')
Proof
  simp[o2RunKeepBoundaryTheory.keep2_ghosts_def, step_prov_def, FLOOKUP_set_prov] >>
  strip_tac >> rpt conj_tac >> rpt gen_tac >>
  Cases_on `MEM v i.inst_outputs` >>
  fs[op_taint_def, step_taint_def, var_taint_set, o2Keep2StepTheory.FLOOKUP_set_var_taint] >> CASE_TAC >> simp[]
QED

Triviality ao_pull_inserted_ghosts:
  ^ao_in /\ frame_reachable F vs C stk PG G tn fn i s /\
  keep2_ghosts fn fn' G tn G' tn' /\ MEM i' (fn_insts fn') /\
  (!x. MEM x i'.inst_outputs ==> ~MEM x (fn_ir_vars fn)) /\
  (MEM i'.inst_opcode [NOT; XOR; ISZERO] \/
   i'.inst_opcode = ASSIGN /\
   ?x d. i'.inst_operands = [Var x] /\ MEM d (fn_insts fn) /\
     is_comparator d.inst_opcode /\ MEM x d.inst_outputs) /\
  step_inst fuel C' i' t = OK t' ==>
  keep2_ghosts fn fn' G tn (step_prov PG' G' i' t') (mode_step_taint F i' t t' tn')
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM i'.inst_opcode [NOT; XOR; ISZERO; ASSIGN]` by fs[MEM] >>
  `ao_same_frame t t'` by (irule ao_pull_plain_step_frame >> metis_tac[]) >>
  `(step_taint i' t t' tn') with t_var := FEMPTY = tn' with t_var := FEMPTY` by
    (irule ao_pull_plain_taint_frame >> simp[] >>
     fs[algebraicOptFoldStepScratchTheory.ao_same_frame_def, state_equiv_def,
        execution_equiv_def, execution_frame_def, venom_state_component_equality]) >>
  `EVERY ssa_form C.ctx_functions` by
    (Cases_on `j = 4` >> fs[o2_fn_row_djmp_inv_def, o2_fn_row_def, wf_ssa_def, EVERY_MEM]) >>
  simp[mode_step_taint_false] >> irule ao_pull_plain_ghosts >> simp[] >>
  `FDOM G SUBSET set (fn_ir_vars fn)` by
    (qpat_assum `src_inv_of _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [src_inv_of_def, ptr_discipline_of_run_ok]) >>
     `EVERY (o2_ptr_ok P) C.ctx_functions` by fs[EVERY_MEM] >>
     drule o2PtrProvenanceTheory.o2_frame_reachable_prov_support >>
     disch_then (qspec_then `P` (strip_assume_tac o UNDISCH)) >>
     irule SUBSET_TRANS >> qexists_tac `fn_pv P fn` >>
     simp[lowerDloadPtrStaticTheory.fn_pv_ir_vars]) >>
  conj_tac >-
    (gen_tac >> disch_tac >> conj_tac >- metis_tac[fn_ir_vars_member, fn_insts_def, MEM_fn_insts_blocks_iff] >>
     fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
  Cases_on `i'.inst_opcode = ASSIGN`
  >- (gvs[MEM] >>
     `op_taint tn (Var x) = {} /\ op_prov G (Var x) = NONE` by
       (irule ao_reachable_plain_output >> simp[] >>
        qexistsl_tac [`C`, `PG`, `d`, `fn`, `i`, `s`, `stk`, `vs`] >>
        fs[is_comparator_def]) >>
     `MEM x (fn_ir_vars fn) /\ MEM x (fn_ir_vars fn')` by
       metis_tac[fn_ir_vars_member, fn_insts_def, MEM_fn_insts_blocks_iff, lowerDloadPtrStaticTheory.fn_ir_vars_operand, MEM] >>
     `op_taint tn' (Var x) = {} /\ op_prov G' (Var x) = NONE` by
       fs[o2RunKeepBoundaryTheory.keep2_ghosts_def, op_taint_def, op_prov_def] >>
     Cases_on `eval_operand (Var x) t` >> simp[out_taint_def,out_prov_def,first_prov_def]) >>
  fs[MEM] >> simp[out_prov_def] >>
  Cases_on `i'.inst_operands` >> simp[out_taint_def] >>
  rename1 `i'.inst_operands = a::ops` >> Cases_on `ops` >>
  simp[out_taint_def] >> rpt CASE_TAC >> simp[]
QED

Triviality ao_pull_replay_frame:
  !front start finish.
    EVERY (\i. !u v. step_inst k C i u = OK v ==> ao_same_frame u v) front /\
    ao_cmp_exec_chunk k C front start = OK finish ==> ao_same_frame start finish
Proof
  Induct >- simp[algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_def,
    algebraicOptFoldStepScratchTheory.ao_same_frame_def, stateEquivProofsTheory.state_equiv_refl] >>
  simp[algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_def] >>
  rpt gen_tac >> strip_tac >> qpat_x_assum `(case _ of _ => _ | _ => _ | _ => _ | _ => _ | _ => _) = _`
    mp_tac >> CASE_TAC >> simp[] >> strip_tac >>
  irule algebraicOptEntryScratchTheory.ao_entry_frame_trans >>
  qexists_tac `v with vs_inst_idx := SUC start.vs_inst_idx` >> simp[] >>
  first_x_assum drule >> simp[algebraicOptFoldStepScratchTheory.ao_same_frame_def,
    venom_state_fupdfupds]
QED

(* The target steps inside the chunk; the source waits. *)
Theorem ao_pull_inserted_step:
  ^ao_in /\ ^ao_pull_at /\ i'.inst_id <> i.inst_id /\
  step_inst fuel C' i' t = OK t' /\
  active_inst fn' j' (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
  keep2_ghosts fn fn' G tn (step_prov PG' G' i' t')
    (mode_step_taint F i' t t' tn') /\
  (keep2_ghosts fn fn' G tn (step_prov PG' G' i' t')
     (mode_step_taint F i' t t' tn') ==>
   ao_pull_pair C C' stk PG G tn fn i s
     stk' PG' (step_prov PG' G' i' t') (mode_step_taint F i' t t' tn')
     fn' j' (t' with vs_inst_idx := SUC t.vs_inst_idx))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_pull_pair_def]) >>
  qabbrev_tac `c = front ++ m::post` >>
  `(?b. lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
        b.bb_instructions = FLAT (cs s.vs_current_bb)) /\
    ao_place C (ao_offset_function fn) s0 (ao_value_rel truthy flipped)
      bb (ao_handle_offset_inst i) c /\
    s.vs_inst_idx < LENGTH (cs s.vs_current_bb) /\
    EVERY (\m. m.inst_id <> i.inst_id ==>
      ~MEM m.inst_id (MAP (\j. j.inst_id) (fn_insts (ao_offset_function fn)))) c` by
    (mp_tac (SIMP_RULE (srw_ss()) [] (Q.INST [`lbl` |-> `s.vs_current_bb`,
       `idx` |-> `s.vs_inst_idx`, `c` |-> `c`] ao_pull_current_chunk)) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `c`])) >> simp[]) >>
  `fn_inst_ids_distinct g /\ ssa_form g` by fs[algebraicOptFoldStepScratchTheory.ao_place_inv_def] >>
  `(!m. MEM m c ==> MEM m (fn_insts g)) /\ ALL_DISTINCT (MAP (\m. m.inst_id) c)` by
    (mp_tac (Q.INST [`lbl` |-> `s.vs_current_bb`, `idx` |-> `s.vs_inst_idx`,
        `block_chunks` |-> `cs s.vs_current_bb`, `c` |-> `c`] ao_pull_chunk_members) >>
     impl_tac >- simp[Abbr `c`] >> disch_then ACCEPT_TAC) >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (drule o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_lookup >>
     strip_tac >> drule lookup_function_selected_name >> simp[]) >>
  `MAP (\i. i.inst_id) (fn_insts (ao_offset_function fn)) = MAP (\i. i.inst_id) (fn_insts fn)` by
    simp[algebraicOptMainShapeProofsTheory.ao_offset_function_ids_outputs] >>
  `fn_ir_vars (ao_offset_function fn) = fn_ir_vars fn` by
    (simp[fn_ir_vars_def, MAP_MAP_o, combinTheory.o_DEF] >> AP_TERM_TAC >>
     simp[MAP_EQ_f, block_ir_vars_def, inst_ir_vars_def, MAP_MAP_o, combinTheory.o_DEF,
          algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >>
     rpt strip_tac >> AP_TERM_TAC >> simp[MAP_EQ_f, inst_ir_vars_def]) >>
  `m.inst_id <> i.inst_id` by fs[algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape] >>
  `MEM m c` by simp[Abbr `c`, MEM_APPEND] >>
  `!x. MEM x i'.inst_outputs ==> ~MEM x (fn_ir_vars fn)` by
    (qpat_assum `i' = algebraicOptDefs$ao_post_flip_cmp_inst m` SUBST1_TAC >>
     simp[algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape] >>
     qpat_assum `fn_ir_vars (ao_offset_function fn) = _` (SUBST1_TAC o SYM) >>
     mp_tac (Q.INST [`R` |-> `ao_value_rel truthy flipped`] ao_pull_inserted_outputs) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  `!u. MEM u c /\ u.inst_id <> i.inst_id ==>
     MEM (ao_post_flip_cmp_inst u) (fn_insts fn') /\
     (MEM (ao_post_flip_cmp_inst u).inst_opcode [NOT; XOR; ISZERO] \/
      (ao_post_flip_cmp_inst u).inst_opcode = ASSIGN /\
      ?x d. (ao_post_flip_cmp_inst u).inst_operands = [Var x] /\
        MEM d (fn_insts fn) /\ is_comparator d.inst_opcode /\ MEM x d.inst_outputs)` by
    (gen_tac >> strip_tac >>
     `MEM u (fn_insts g)` by (first_x_assum irule >> simp[]) >>
     `MEM (ao_post_flip_cmp_inst u) (fn_insts fn')` by
       (simp[algebraicOptSsaCmpProofsTheory.ao_post_cmp_function_insts, MEM_MAP] >> metis_tac[]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     match_mp_tac (Q.INST [`u` |-> `ao_post_flip_cmp_inst u`, `name` |-> `fn.fn_name`] ao_inserted_opcodes) >>
     fs[EVERY_MEM, algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape]) >>
  `keep2_ghosts fn fn' G tn G' tn'` by
    fs[o2RunKeepBoundaryTheory.keep2_ghosts_def, op_taint_def] >>
  conj_tac >-
    (`frame_reachable F vs C stk PG G tn fn i s` by
       (irule frame_reachable_while_unrestricted >> goal_assum drule) >>
     qpat_assum `!u. MEM u c /\ _ ==> _`
       (qspec_then `m` mp_tac) >> impl_tac >- simp[] >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_x_assum `i' = algebraicOptDefs$ao_post_flip_cmp_inst m` SUBST_ALL_TAC >>
     mp_tac (Q.INST [`i'` |-> `ao_post_flip_cmp_inst m`] ao_pull_inserted_ghosts) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (SIMP_TAC bool_ss [MEM] >> first_assum ACCEPT_TAC))) >>
     disch_then ACCEPT_TAC) >>
  disch_tac >>
  `(LAST c).inst_id = i.inst_id` by
    (qpat_assum `!lbl bb b. lookup_block lbl _ = SOME bb /\ _ ==> _`
       (drule_all_then strip_assume_tac) >>
     qpat_assum `LIST_REL _ bb.bb_instructions _`
       (mp_tac o SIMP_RULE bool_ss [LIST_REL_EL_EQN]) >> strip_tac >>
     qpat_x_assum `get_instruction bb _ = _` mp_tac >>
     simp[get_instruction_def, AllCaseEqs()] >> strip_tac >>
     qpat_assum `!n. n < LENGTH bb.bb_instructions ==> _` (qspec_then `s.vs_inst_idx` mp_tac) >>
     impl_tac >- simp[] >>
     qpat_assum `EL s.vs_inst_idx bb.bb_instructions = _` (fn src_eq =>
       qpat_assum `EL s.vs_inst_idx (cs s.vs_current_bb) = _` (fn chunk_eq =>
         disch_then (mp_tac o PURE_REWRITE_RULE [src_eq, chunk_eq] o CONJUNCT2))) >>
     simp[Abbr `c`, algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >>
     SIMP_TAC bool_ss [GSYM APPEND_ASSOC, APPEND, LAST_APPEND_CONS]) >>
  `EVERY (\u. u.inst_id <> i.inst_id) front /\ post <> []` by
    (mp_tac (Q.INST [`id` |-> `i.inst_id`] ao_pull_chunk_before_last) >> fs[Abbr `c`]) >>
  `!u. MEM u (front ++ [m]) ==>
      MEM (ao_post_flip_cmp_inst u).inst_opcode [NOT; XOR; ISZERO; ASSIGN] /\
      !v. step_inst k C u v = step_inst fuel C' (ao_post_flip_cmp_inst u) v` by
    (gen_tac >> disch_tac >>
     `MEM u c /\ u.inst_id <> i.inst_id` by fs[Abbr `c`, EVERY_MEM, MEM_APPEND] >>
     `MEM u (fn_insts g) /\ ~MEM u.inst_id (MAP (\j. j.inst_id) (fn_insts (ao_offset_function fn)))` by
       fs[EVERY_MEM] >>
     qpat_assum `!u. MEM u c /\ _ ==> _` (qspec_then `u` mp_tac) >>
     impl_tac >- simp[] >> strip_tac >>
     `u.inst_opcode <> INVOKE` by
       (qpat_assum `!u. MEM u (fn_insts g) /\ ~MEM u.inst_id _ ==> _`
          (qspec_then `u` mp_tac) >> simp[]) >>
     fs[MEM, step_inst_non_invoke, algebraicOptComposeProofsTheory.ao_post_flip_cmp_base]) >>
  `ao_same_frame t0 t /\ ao_same_frame t t'` by
    (conj_tac >-
       (irule ao_pull_replay_frame >> goal_assum drule >> simp[EVERY_MEM] >>
        gen_tac >> disch_tac >> rename1 `MEM q front` >>
        qpat_assum `!u. MEM u (front ++ [m]) ==> _` (qspec_then `q` mp_tac) >>
        simp[MEM_APPEND] >> strip_tac >> rpt strip_tac >>
        irule ao_pull_plain_step_frame >>
        qexistsl_tac [`C'`, `fuel`, `ao_post_flip_cmp_inst q`] >> simp[]) >>
     irule ao_pull_plain_step_frame >>
     qexistsl_tac [`C'`, `fuel`, `i'`] >>
     qpat_assum `!u. MEM u (front ++ [m]) ==> _` (qspec_then `m` mp_tac) >>
     impl_tac >- simp[MEM_APPEND] >> disch_then (mp_tac o CONJUNCT1) >>
     qpat_assum `i' = algebraicOptDefs$ao_post_flip_cmp_inst m` (SUBST1_TAC o SYM) >> simp[]) >>
  `t'.vs_current_bb = s.vs_current_bb` by
    fs[algebraicOptFoldStepScratchTheory.ao_same_frame_def, state_equiv_def] >>
  `ALL_DISTINCT (fn_labels fn')` by
    (`wf_function fn` by
       (drule lookup_function_MEM >> fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM]) >>
     `fn_labels fn = fn_labels g` by
       (qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
          (strip_assume_tac o PURE_REWRITE_RULE
            [algebraicOptFoldStepScratchTheory.ao_place_inv_def,
             algebraicOptFoldStepScratchTheory.ao_fold_shape_def]) >>
        qpat_x_assum `LIST_REL (\b0 b. b.bb_label = b0.bb_label) _ g.fn_blocks` mp_tac >>
        SIMP_TAC (srw_ss()) [fn_labels_def, MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_LIST_REL, LIST_REL_EL_EQN] >>
        strip_tac >> simp[] >> rpt strip_tac >> fs[EL_MAP]) >>
     fs[algebraicOptDefsTheory.ao_post_flip_cmp_function_def, fn_labels_def, MAP_MAP_o,
        combinTheory.o_DEF, wf_function_def]) >>
  Cases_on `post` >> fs[] >>
  rename1 `c = front ++ m::h::rest` >>
  `?target_block. lookup_block s.vs_current_bb fn'.fn_blocks = SOME target_block /\
      get_instruction target_block (SUC t.vs_inst_idx) = SOME j'` by
    (mp_tac (Q.INST [`fn` |-> `fn'`, `inst` |-> `j'`,
      `s` |-> `t' with vs_inst_idx := SUC t.vs_inst_idx`]
       lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >> simp[]) >>
  rename1 `get_instruction bb' (SUC t.vs_inst_idx) = SOME j'` >>
  `j' = ao_post_flip_cmp_inst h` by
    (qabbrev_tac `prefix = FLAT (TAKE s.vs_inst_idx (cs s.vs_current_bb)) ++ front ++ [m]` >>
     qabbrev_tac `suffix = rest ++ FLAT (DROP (SUC s.vs_inst_idx) (cs s.vs_current_bb))` >>
     `b.bb_instructions = prefix ++ h::suffix` by
       (mp_tac (Q.ISPECL [`s.vs_inst_idx`, `cs s.vs_current_bb : instruction list list`] TAKE_DROP_SUC) >>
        impl_tac >- simp[] >>
        disch_then (mp_tac o AP_TERM ``FLAT :instruction list list -> instruction list`` o SYM) >>
        simp[Abbr `prefix`, Abbr `suffix`, FLAT_APPEND, APPEND_ASSOC]) >>
     `t.vs_inst_idx = t0.vs_inst_idx + LENGTH front` by
       (drule algebraicOptCmpBlockProofsTheory.ao_cmp_exec_chunk_index >> simp[]) >>
     `SUC t.vs_inst_idx = LENGTH prefix` by
       (asm_simp_tac (srw_ss() ++ ARITH_ss) [Abbr `prefix`, LENGTH_APPEND]) >>
     `bb' = b with bb_instructions := MAP ao_post_flip_cmp_inst b.bb_instructions` by
       (qpat_x_assum `lookup_block _ fn'.fn_blocks = SOME bb'` mp_tac >>
        mp_tac (Q.SPECL [`s.vs_current_bb`, `g.fn_blocks`,
          `\bb:basic_block. bb with bb_instructions := MAP ao_post_flip_cmp_inst bb.bb_instructions`]
          passSimulationPropsTheory.lookup_block_map) >>
        simp[algebraicOptDefsTheory.ao_post_flip_cmp_function_def]) >>
     qpat_x_assum `get_instruction bb' _ = SOME j'` mp_tac >>
     simp[get_instruction_def, AllCaseEqs(), MAP_APPEND, rich_listTheory.EL_LENGTH_APPEND_rwt]) >>
  `ao_cmp_exec_chunk k C (front ++ [m]) t0 = OK (t' with vs_inst_idx := SUC t.vs_inst_idx)` by
    (qpat_assum `!u. (MEM u front \/ u = m) ==> _` (qspec_then `m` mp_tac) >>
     impl_tac >- simp[] >> disch_then (qspec_then `t` mp_tac o CONJUNCT2) >>
     simp[algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_append,
          algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_single]) >>
  qpat_x_assum `i' = ao_post_flip_cmp_inst m` SUBST_ALL_TAC >>
  qpat_x_assum `j' = ao_post_flip_cmp_inst h` SUBST_ALL_TAC >>
  qpat_x_assum `PG' = PG` SUBST_ALL_TAC >>
  qpat_x_assum `fn' = ao_post_flip_cmp_function g` SUBST_ALL_TAC >>
  `step_taint (ao_post_flip_cmp_inst m) t t' tn' with t_var := FEMPTY = tn with t_var := FEMPTY /\
   keep2_ghosts fn (ao_post_flip_cmp_function g) G (entry_taint with t_var := tn.t_var)
     (step_prov PG G' (ao_post_flip_cmp_inst m) t')
     (entry_taint with t_var := (step_taint (ao_post_flip_cmp_inst m) t t' tn').t_var)` by
    fs[o2RunKeepBoundaryTheory.keep2_ghosts_def, op_taint_def] >>
  PURE_REWRITE_TAC [ao_pull_pair_def, ZIP, LIST_REL_def] >>
  simp[] >>
  qexistsl_tac [`rs`, `s0`] >> simp[] >>
  qexistsl_tac [`truthy`, `flipped`, `g`, `supply`, `cs`, `k`,
    `front ++ [m]`, `h`, `rest`, `t0`] >>
  simp[APPEND_ASSOC] >> first_assum ACCEPT_TAC
QED

Triviality ao_same_frame_params:
  ao_same_frame s t ==> t.vs_params = s.vs_params
Proof
  rw[algebraicOptFoldStepScratchTheory.ao_same_frame_def,state_equiv_frame] >>
  qpat_x_assum `state_frame _ = state_frame _`
    (mp_tac o AP_TERM ``\u:venom_state. u.vs_params``) >>
  simp[state_frame_def]
QED

Triviality ao_param_step_bound:
  MEM i.inst_opcode [PARAM; FMP_PARAM] /\
  i.inst_operands = [Lit idx] /\ step_inst fuel C i s = OK u ==>
  w2n idx < LENGTH s.vs_params
Proof
  simp[] >> strip_tac >>
  gvs[step_inst_non_invoke,step_inst_base_def,AllCaseEqs()]
QED

Triviality ao_matched_chunk_geometry:
  ao_fn_image C fn s0 fn' truthy flipped g supply cs /\
  lookup_block s.vs_current_bb (ao_offset_function fn).fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (ao_handle_offset_inst i) /\
  EL s.vs_inst_idx (cs s.vs_current_bb) = front ++ m::post /\
  m.inst_id = i.inst_id ==>
  ?b. lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
    b.bb_instructions = FLAT (cs s.vs_current_bb) /\
    LIST_REL (\i c. ao_place C (ao_offset_function fn) s0
      (ao_value_rel truthy flipped) bb i c /\ (LAST c).inst_id = i.inst_id)
      bb.bb_instructions (cs s.vs_current_bb) /\
    post = [] /\ ao_place C (ao_offset_function fn) s0
      (ao_value_rel truthy flipped) bb (ao_handle_offset_inst i) (front ++ [m])
Proof
  strip_tac >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_inv_def]) >>
  qpat_assum `ao_fold_shape _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_fold_shape_def]) >>
  `MAP (\b. b.bb_label) (ao_offset_function fn).fn_blocks = MAP (\b. b.bb_label) g.fn_blocks` by
    (PURE_REWRITE_TAC [MAP_EQ_LIST_REL] >> conj_tac
     >- (qpat_assum `LIST_REL (\b0 b. b.bb_label = b0.bb_label) _ _`
          (ACCEPT_TAC o MATCH_MP LIST_REL_LENGTH)) >>
     irule LIST_REL_mono >> qexists_tac `\b0 b. b.bb_label = b0.bb_label` >>
     asm_rewrite_tac[] >> simp[]) >>
  `?b. lookup_block s.vs_current_bb g.fn_blocks = SOME b` by
    (drule lookup_block_labels_agree >>
     disch_then (qspec_then `s.vs_current_bb` mp_tac) >> simp[IS_SOME_EXISTS]) >>
  qexists_tac `b` >> simp[] >>
  qpat_x_assum `!lbl bb b. lookup_block _ _ = SOME _ /\ _ ==> _`
    (qspecl_then [`s.vs_current_bb`,`bb`,`b`] mp_tac) >>
  simp[] >> strip_tac >> simp[] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = ao_handle_offset_inst i` by
      fs[get_instruction_def,AllCaseEqs()] >>
  qpat_assum `LIST_REL (\i c. ao_place _ _ _ _ _ i c /\ _) _ _`
    (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  `s.vs_inst_idx < LENGTH (cs s.vs_current_bb)` by fs[] >>
  qpat_x_assum `!n. n < LENGTH bb.bb_instructions ==> _`
    (qspec_then `s.vs_inst_idx` mp_tac) >> simp[] >> strip_tac >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) b.bb_instructions)` by
    (irule fn_inst_ids_block_distinct >> qexists_tac `g` >>
     simp[] >> drule lookup_block_MEM >> simp[]) >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) (front ++ m::post))` by
    (irule all_distinct_flat_map_member >>
     qexists_tac `cs s.vs_current_bb` >> simp[GSYM MAP_FLAT] >>
     metis_tac[EL_MEM]) >>
  `(LAST (m::post)).inst_id = m.inst_id` by
    fs[algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >>
  Cases_on `post` >> fs[] >>
  `MEM (LAST (h::t)).inst_id (MAP (\j. j.inst_id) (h::t))` by
    (PURE_REWRITE_TAC [MEM_MAP] >> qexists_tac `LAST (h::t)` >> simp[LAST_MEM]) >>
  gvs[ALL_DISTINCT_APPEND]
QED

Triviality ao_chunk_params_labels_fuel:
  !xs k l C s t.
    ao_cmp_exec_chunk k C xs s = OK t /\ k <= l /\
    EVERY (\i. ~is_terminator i.inst_opcode) xs ==>
    ao_cmp_exec_chunk l C xs s = OK t /\
    t.vs_params = s.vs_params /\ t.vs_labels = s.vs_labels
Proof
  Induct >> simp[algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_def] >>
  rpt gen_tac >> Cases_on `step_inst k C h s` >> simp[] >> strip_tac >>
  `step_inst l C h s = OK v` by
    (irule (CONJUNCT1 venomExecPropsTheory.fuel_mono) >> simp[] >> qexists_tac `k` >> simp[]) >>
  simp[] >> first_x_assum drule_all >> simp[] >> strip_tac >>
  drule_all venomInstProofsTheory.step_preserves_params >>
  drule_all venomInstProofsTheory.step_preserves_labels >> simp[]
QED

Triviality ao_label_copy_step_defined:
  MEM i.inst_opcode [OFFSET; CODECOPY] /\
  step_inst fuel C i s = OK u /\ MEM op i.inst_operands ==>
  IS_SOME (eval_operand op s)
Proof
  simp[] >> strip_tac >>
  gvs[step_inst_non_invoke,step_inst_base_def,exec_pure2_def,AllCaseEqs()] >>
  gvs[]
QED

Triviality ao_same_frame_labels:
  ao_same_frame s t ==> t.vs_labels = s.vs_labels
Proof
  rw[algebraicOptFoldStepScratchTheory.ao_same_frame_def,state_equiv_frame] >>
  qpat_x_assum `state_frame _ = state_frame _`
    (mp_tac o AP_TERM ``\u:venom_state. u.vs_labels``) >>
  simp[state_frame_def]
QED

Triviality ao_matched_nonerror:
  inst_wf i /\ o2_label_positions_ok i /\ ~is_terminator i.inst_opcode /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
  (i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l]) /\
  (!idx. MEM i.inst_opcode [PARAM; FMP_PARAM] /\ i.inst_operands = [Lit idx] ==>
     w2n idx < LENGTH s.vs_params) /\
  (!op. MEM op i.inst_operands ==> IS_SOME (eval_operand op s)) ==>
  step_inst fuel C i s <> Error err
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = OFFSET`
  >- (gvs[o2_label_positions_ok_def,AllCaseEqs()] >>
      gvs[inst_wf_def] >>
      qpat_x_assum `!op. _ ==> IS_SOME (eval_operand op s)` mp_tac >>
      simp[DISJ_IMP_THM,FORALL_AND_THM] >> strip_tac >>
      gvs[optionTheory.IS_SOME_EXISTS,LENGTH_EQ_NUM_compute] >>
      simp[step_inst_non_invoke] >>
      simp[step_inst_base_def] >> simp[exec_pure2_def]) >>
  Cases_on `i.inst_opcode = CODECOPY /\ ?dst l sz. i.inst_operands = [dst; Label l; sz]`
  >- (irule codecopy_label_noerror >> simp[] >> metis_tac[]) >>
  irule requestCutPrimitiveReadyTheory.cover_noninvoke_noerror >> simp[] >>
  `i.inst_opcode <> RET /\ i.inst_opcode <> DJMP /\ i.inst_opcode <> DRET` by
    (Cases_on `i.inst_opcode` >> fs[is_terminator_def]) >>
  simp[] >>
  Cases_on `i.inst_opcode` >> fs[o2_label_positions_ok_def] >>
  gvs[inst_wf_def,LENGTH_EQ_NUM_compute] >>
  rename1 `i.inst_operands = a::b::rest` >>
  Cases_on `b` >> gvs[]
QED

Triviality ao_matched_residual_image:
  ao_fn_image C fn s0 fn' truthy flipped g supply cs /\
  MEM (ao_handle_offset_inst i) (fn_insts (ao_offset_function fn)) /\
  MEM m (fn_insts g) /\ m.inst_id = i.inst_id /\
  MEM i.inst_opcode [INVOKE; PARAM; FMP_PARAM; OFFSET; CODECOPY] ==>
  ao_post_flip_cmp_inst m = i \/
  ?targets. ao_post_flip_cmp_inst m = ao_resolve_iszero_inst targets i
Proof
  strip_tac >>
  `ao_handle_offset_inst i = i` by
    fs[algebraicOptDefsTheory.ao_handle_offset_inst_def] >>
  qpat_x_assum `!i j. MEM i _ /\ MEM j _ /\ j.inst_id = i.inst_id /\
     ~MEM i.inst_opcode _ ==> _` (qspecl_then [`i`,`m`] mp_tac) >>
  impl_tac >- fs[] >> strip_tac >>
  `m.inst_opcode = i.inst_opcode` by
    fs[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields] >>
  `~is_comparator m.inst_opcode` by fs[passSharedDefsTheory.is_comparator_def] >>
  drule (cj 2 o2AlgebraicAlignmentScratchTheory.ao_post_flip_cmp_inst_operands) >>
  simp[] >> metis_tac[]
QED

Triviality ao_matched_visit_image:
  ^ao_in /\ ^ao_pull_at /\ i'.inst_id = i.inst_id /\
  ~is_terminator i'.inst_opcode /\ i'.inst_opcode <> INVOKE /\
  EVERY (o2_ptr_ok P) C.ctx_functions ==>
  ao_image fn (fn_pv P fn) i i'
Proof
  strip_tac >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  drule o1LowerDloadGhostTheory.frame_reachable_active_inst >> strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule functionInlinerSiteShapeTheory.ctx_wf_lookup_function_self >>
     fs[o1_ctx_shape_at_def]) >>
  `lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
   active_inst fn' i' t` by
    (qpat_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_pull_pair_def]) >>
     asm_rewrite_tac[]) >>
  `o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row_djmp_inv j fn /\
   o2_ptr_ok P fn` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\ ssa_form fn` by
    (fs[o1_fn_shape_at_def, o2_fn_row_djmp_inv_def, o2_fn_row_def, wf_ssa_def] >>
     simp[]) >>
  `?observed sp out.
      fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed sp fn out /\
      ir_supply_inst_ok sp /\ out.fpo_function = fn'` by
    (drule ao_image_lookup_step >> disch_then (qspecl_then [`fn.fn_name`,`fn`,`fn'`] mp_tac) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  drule fn_pass_step_input_covers_fn >> strip_tac >>
  drule ao_pass_step_function >> strip_tac >>
  `fn' = FST (ao_transform_function_supply sp fn)` by metis_tac[] >>
  `position_alignment (ao_image fn) (ao_inserted fn) (ao_pairing fn fn')
       (fn_pv P fn) fn fn'` by
    (mp_tac (Q.INST [`s` |-> `sp`, `g` |-> `fn'`,
       `roots` |-> `ptr_roots P fn`, `D` |-> `fn_pv P fn`]
       o2AlgebraicAlignmentScratchTheory.ao_position_alignment) >>
     impl_tac >-
       (asm_rewrite_tac[fn_pv_def, lowerDloadPtrStaticTheory.FINITE_ptr_roots, SUBSET_REFL] >>
        irule o2AlgebraicAlignmentScratchTheory.ao_comparator_arm_aligned_window >>
        asm_rewrite_tac[] >> qexistsl_tac [`P`,`ptr_roots P fn`] >>
        asm_rewrite_tac[lowerDloadPtrStaticTheory.FINITE_ptr_roots, SUBSET_REFL]) >>
     simp[]) >>
  Cases_on `ao_transform_function_supply sp fn` >>
  `EVERY o2_label_positions_ok (fn_insts fn)` by metis_tac[o1_fn_shape_at_o2_label_positions_ok] >>
  drule_all_then strip_assume_tac o2WalkAlgebraicBlocksTheory.ao_transform_function_supply_blocks >>
  `wf_function fn' /\ fn_labels fn' = fn_labels fn` by
    (conj_tac >- fs[] >>
     qpat_assum `MAP _ _.fn_blocks = MAP _ fn.fn_blocks`
       (mp_tac o AP_TERM ``MAP (FST:string # string list -> string)``) >>
     simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF] >> fs[]) >>
  `ALL_DISTINCT (fn_labels fn')` by fs[wf_function_def] >>
  mp_tac (Q.INST [`fn` |-> `fn'`, `inst` |-> `i'`, `s` |-> `t`]
    lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_assum `get_instruction _ _ = SOME i'`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [get_instruction_def, AllCaseEqs()]) >>
  `?b. lookup_block t.vs_current_bb fn.fn_blocks = SOME b` by
    (mp_tac (Q.SPECL [`fn'.fn_blocks`,`fn.fn_blocks`]
       venomExecProofsTheory.lookup_block_labels_agree) >>
     fs[fn_labels_def] >> metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  pop_assum strip_assume_tac >>
  `EL t.vs_inst_idx bb.bb_instructions = i'` by fs[] >>
  qpat_assum `position_alignment _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [position_alignment_def]) >>
  disch_then (qspecl_then [`t.vs_current_bb`,`b`,`bb`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  Cases_on `?n. n < LENGTH b.bb_instructions /\
    ao_pairing fn fn' t.vs_current_bb n = t.vs_inst_idx`
  >- (pop_assum strip_assume_tac >>
      qpat_assum `!i. i < LENGTH b.bb_instructions ==> _`
        (qspec_then `n` (strip_assume_tac o UNDISCH)) >>
      `MEM (EL n b.bb_instructions) (fn_insts fn)` by
        (irule MEM_fn_insts >> qexists_tac `b` >>
         metis_tac[lookup_block_MEM, EL_MEM]) >>
      `(EL n b.bb_instructions).inst_id = i.inst_id` by
        (qpat_assum `ao_image _ _ _ _`
           (mp_tac o CONJUNCT1 o REWRITE_RULE [o2AlgebraicAlignmentScratchTheory.ao_image_def]) >> simp[]) >>
      `EL n b.bb_instructions = i` by
        (irule venomFnInstsProofsTheory.fn_insts_id_unique >> asm_rewrite_tac[] >> qexists_tac `fn` >>
         qpat_assum `wf_function fn` (strip_assume_tac o REWRITE_RULE [wf_function_def]) >>
         asm_rewrite_tac[]) >>
      qpat_assum `ao_image _ _ _ _` (ACCEPT_TAC o PURE_REWRITE_RULE
        [ASSUME ``ao_pairing fn fn' t.vs_current_bb n = t.vs_inst_idx``,
         ASSUME ``EL t.vs_inst_idx bb.bb_instructions = i'``,
         ASSUME ``EL n b.bb_instructions = i``])) >>
  `ao_inserted fn (fn_pv P fn) i'` by
    (qpat_assum `!k. k < LENGTH bb.bb_instructions /\ _ ==> _`
       (qspec_then `t.vs_inst_idx` mp_tac) >>
     impl_tac >- (asm_rewrite_tac[] >> rpt strip_tac >>
       `fn' = q` by fs[] >> metis_tac[]) >>
     disch_then (ACCEPT_TAC o PURE_REWRITE_RULE [ASSUME ``EL t.vs_inst_idx bb.bb_instructions = i'``])) >>
  `MEM i.inst_id (fn_ir_inst_ids fn)` by
    (drule venomFnInstsProofsTheory.fn_insts_mem_block >> strip_tac >>
     rename1 `MEM i b0.bb_instructions` >>
     simp[fn_ir_inst_ids_def, MEM_FLAT, MEM_MAP] >>
     qexists_tac `block_ir_inst_ids b0` >>
     conj_tac >- (qexists_tac `b0` >> simp[]) >>
     simp[block_ir_inst_ids_def, MEM_MAP] >> qexists_tac `i` >> simp[]) >>
  qpat_x_assum `ao_inserted _ _ _` mp_tac >>
  simp[o2AlgebraicAlignmentScratchTheory.ao_inserted_def]
QED

Triviality ao_matched_label_kind:
  inst_wf i /\ o2_label_positions_ok i /\ ~is_terminator i.inst_opcode /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\ MEM (Label l) i.inst_operands ==>
  l = "code_end" \/ MEM i.inst_opcode [OFFSET; CODECOPY]
Proof
  strip_tac >>
  qpat_x_assum `o2_label_positions_ok i` mp_tac >>
  qpat_x_assum `~is_terminator i.inst_opcode` mp_tac >>
  Cases_on `i.inst_opcode` >>
  simp_tac (srw_ss()) [is_terminator_def] >>
  asm_simp_tac (srw_ss()) [Once o2_label_positions_ok_def] >>
  asm_simp_tac (srw_ss()) [Once label_positions_ok_def] >>
  simp_tac (srw_ss()) [EVERY_MEM,stackPlanTypesTheory.is_label_operand_def] >>
  rpt strip_tac
  >- (`?a b. i.inst_operands = [a;b]` by fs[inst_wf_def,LENGTH_EQ_NUM_compute] >>
      Cases_on `a` >> Cases_on `b` >>
      gvs[label_positions_ok_def,opcode_case_def,stackPlanTypesTheory.is_label_operand_def]) >>
  rpt (qpat_x_assum `!op. MEM op i.inst_operands ==> ~is_label_operand op`
    (qspec_then `Label l` mp_tac)) >>
  fs[stackPlanTypesTheory.is_label_operand_def]
QED

Triviality ao_matched_mul_output_ghosts:
  i.inst_opcode = MUL /\
  (i.inst_operands = [a;b] \/ i.inst_operands = [b;a]) /\
  q.inst_opcode = MUL /\ q.inst_operands = [x;y] /\
  j = ao_post_flip_inst (HD (ao_opt_muldiv q)) /\
  (!w. x = Lit w ==> a = Lit w) /\ (!w. y = Lit w ==> b = Lit w) /\
  (j.inst_opcode = MUL ==>
    eval_operand x t = eval_operand a s /\ eval_operand y t = eval_operand b s) /\
  (MEM x j.inst_operands ==> op_taint tn' x = op_taint tn a) /\
  (MEM y j.inst_operands ==> op_taint tn' y = op_taint tn b) /\
  (!op. MEM op j.inst_operands ==>
    IS_SOME (eval_operand op t) /\ op_prov G' op = NONE) /\
  taint_ok fn tn i s ==>
  out_taint tn' j t = out_taint tn i s /\
  out_prov PG' G' j t' = out_prov PG G i s'
Proof
  strip_tac >>
  (`!op w. lit_eq op w <=> op = Lit w` by (Cases >> simp[lit_eq_def]) >>
    Cases_on `x = Lit 0w \/ y = Lit 0w` >-
      (`j = q with <|inst_opcode := ASSIGN; inst_operands := [Lit 0w]|>` by
         (qpat_assum `j = _` mp_tac >> simp[algebraicOptDefsTheory.ao_opt_muldiv_def,
          algebraicOptDefsTheory.ao_post_flip_inst_def]) >>
       qpat_x_assum `j = ao_post_flip_inst _` (K ALL_TAC) >>
       qpat_x_assum `j = q with <|inst_opcode := _; inst_operands := _|>` SUBST_ALL_TAC >>
       gvs[out_taint_def, out_prov_def, first_prov_def, op_prov_def, op_taint_def, eval_operand_def]) >>
    `x <> Lit 0w /\ y <> Lit 0w` by
      (qpat_assum `~(_ \/ _)` mp_tac >> simp[DE_MORGAN_THM]) >>
    Cases_on `y = Lit 1w` >-
      (`j = q with <|inst_opcode := ASSIGN; inst_operands := [x]|>` by
         (qpat_assum `j = _` mp_tac >> simp[algebraicOptDefsTheory.ao_opt_muldiv_def,
          algebraicOptDefsTheory.ao_post_flip_inst_def]) >>
       qpat_x_assum `j = ao_post_flip_inst _` (K ALL_TAC) >>
       qpat_x_assum `j = q with <|inst_opcode := _; inst_operands := _|>` SUBST_ALL_TAC >>
       fs[MEM] >> Cases_on `eval_operand x t` >>
       fs[out_taint_def, out_prov_def, first_prov_def, op_taint_def, eval_operand_def]) >>
    Cases_on `?w. y = Lit w /\ is_power_of_two w` >-
      (qpat_x_assum `?w. y = Lit w /\ is_power_of_two w` strip_assume_tac >>
       `w <> 0w /\ w <> 1w /\ b = Lit w` by fs[] >>
       `j = q with <|inst_opcode := SHL; inst_operands := [Lit (word_log2 w); x]|>` by
         (qpat_assum `j = _` mp_tac >> simp[algebraicOptDefsTheory.ao_opt_muldiv_def,
          algebraicOptDefsTheory.ao_post_flip_inst_def]) >>
       qpat_x_assum `j = ao_post_flip_inst _` (K ALL_TAC) >>
       qpat_x_assum `j = q with <|inst_opcode := _; inst_operands := _|>` SUBST_ALL_TAC >>
       `op_taint tn a = {}` by
         (qpat_assum `taint_ok _ _ _ _` (mp_tac o cj 1 o PURE_REWRITE_RULE [taint_ok_def]) >>
          disch_then (qspec_then `a` mp_tac) >>
          fs[MEM, RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM, op_taint_def, eval_operand_def]) >>
       fs[MEM, out_taint_def, out_prov_def, op_taint_def, eval_operand_def,
          ptrDisciplineEmptyTaintTheory.shift_taint_empty]) >>
    `ao_opt_muldiv q = [q]` by
      (Cases_on `y` >> fs[algebraicOptDefsTheory.ao_opt_muldiv_def]) >>
    qpat_x_assum `j = _` SUBST_ALL_TAC >>
    Cases_on `~is_lit_op x /\ is_lit_op y` >>
    fs[algebraicOptDefsTheory.ao_post_flip_inst_def, out_prov_def, out_taint_def, UNION_COMM])
QED

Triviality ao_matched_shift_output_ghosts:
  (opc = SHL \/ opc = SHR \/ opc = SAR) /\
  i.inst_opcode = opc /\ q.inst_opcode = opc /\
  i.inst_operands = [a;b] /\ q.inst_operands = [x;y] /\ j = HD (ao_opt_shift q) /\
  (x = Lit 0w ==> a = Lit 0w) /\
  (MEM x j.inst_operands ==> eval_operand x t = eval_operand a s) /\
  op_taint tn' y = op_taint tn b /\
  IS_SOME (eval_operand y t) /\ op_prov G' y = NONE /\
  op_taint tn b SUBSET {k | k < 32} ==>
  out_taint tn' j t = out_taint tn i s /\
  out_prov PG' G' j t' = out_prov PG G i s'
Proof
  strip_tac >>
  (`!op. lit_eq op 0w <=> op = Lit 0w` by (Cases >> simp[lit_eq_def]) >>
   Cases_on `x = Lit 0w` >-
     (`a = Lit 0w` by res_tac >>
      qpat_x_assum `j = HD _` mp_tac >>
      simp[algebraicOptDefsTheory.ao_opt_shift_def] >> disch_then SUBST_ALL_TAC >>
      `!n. n < 32 /\ (?u v. u IN op_taint tn b /\ v < 8 /\
        n = u + v DIV 8) <=> n IN op_taint tn b` by
        (gen_tac >> eq_tac >> strip_tac >- fs[arithmeticTheory.LESS_DIV_EQ_ZERO] >>
         `n < 32` by (qpat_assum `_ SUBSET _`
           (qspec_then `n` mp_tac o REWRITE_RULE [SUBSET_DEF]) >> simp[]) >>
         simp[] >> qexistsl_tac [`n`, `0`] >> simp[]) >>
      `shift_taint opc 0 (op_taint tn b) = op_taint tn b` by
        simp[shift_taint_def, EXTENSION] >>
      Cases_on `eval_operand y t` >> gvs[out_taint_def, out_prov_def, first_prov_def, eval_operand_def]) >>
   qpat_x_assum `j = HD _` mp_tac >>
   simp[algebraicOptDefsTheory.ao_opt_shift_def] >> disch_then SUBST_ALL_TAC >>
   fs[out_taint_def, out_prov_def])
QED

Triviality ao_matched_shl_output_ghosts:
  i.inst_opcode = SHL /\ q.inst_opcode = SHL /\
  i.inst_operands = [a;b] /\ q.inst_operands = [x;y] /\ j = HD (ao_opt_shift q) /\
  (x = Lit 0w ==> a = Lit 0w) /\
  (MEM x j.inst_operands ==> eval_operand x t = eval_operand a s) /\
  op_taint tn' y = op_taint tn b /\
  IS_SOME (eval_operand y t) /\ op_prov G' y = NONE /\
  op_taint tn b SUBSET {k | k < 32} ==>
  out_taint tn' j t = out_taint tn i s /\
  out_prov PG' G' j t' = out_prov PG G i s'
Proof
  strip_tac >> irule ao_matched_shift_output_ghosts >> simp[] >>
  qexistsl_tac [`q`, `x`, `y`] >> simp[]
QED

Triviality ao_matched_shr_output_ghosts:
  i.inst_opcode = SHR /\ q.inst_opcode = SHR /\
  i.inst_operands = [a;b] /\ q.inst_operands = [x;y] /\ j = HD (ao_opt_shift q) /\
  (x = Lit 0w ==> a = Lit 0w) /\
  (MEM x j.inst_operands ==> eval_operand x t = eval_operand a s) /\
  op_taint tn' y = op_taint tn b /\
  IS_SOME (eval_operand y t) /\ op_prov G' y = NONE /\
  op_taint tn b SUBSET {k | k < 32} ==>
  out_taint tn' j t = out_taint tn i s /\
  out_prov PG' G' j t' = out_prov PG G i s'
Proof
  strip_tac >> irule ao_matched_shift_output_ghosts >> simp[] >>
  qexistsl_tac [`q`, `x`, `y`] >> simp[]
QED

Triviality ao_matched_sar_output_ghosts:
  i.inst_opcode = SAR /\ q.inst_opcode = SAR /\
  i.inst_operands = [a;b] /\ q.inst_operands = [x;y] /\ j = HD (ao_opt_shift q) /\
  (x = Lit 0w ==> a = Lit 0w) /\
  (MEM x j.inst_operands ==> eval_operand x t = eval_operand a s) /\
  op_taint tn' y = op_taint tn b /\
  IS_SOME (eval_operand y t) /\ op_prov G' y = NONE /\
  op_taint tn b SUBSET {k | k < 32} ==>
  out_taint tn' j t = out_taint tn i s /\
  out_prov PG' G' j t' = out_prov PG G i s'
Proof
  strip_tac >> irule ao_matched_shift_output_ghosts >> simp[] >>
  qexistsl_tac [`q`, `x`, `y`] >> simp[]
QED

Theorem ao_matched_comparator_ghosts[local]:
  ^ao_in /\ ^ao_pull_at /\ i'.inst_id = i.inst_id /\
  ~is_terminator i'.inst_opcode /\ i'.inst_opcode <> INVOKE /\
  step_inst fuel C' i' t = OK t' /\
  active_inst fn' j' (t' with vs_inst_idx := SUC t.vs_inst_idx) /\
  step_inst fuel0 C i s = OK s' /\ is_comparator i.inst_opcode ==>
  keep2_ghosts fn fn' (step_prov PG G i s') (mode_step_taint F i s s' tn)
    (step_prov PG' G' i' t') (mode_step_taint F i' t t' tn')
Proof
  cheat
QED

Triviality ao_retained_operand_ghosts:
  EVERY ssa_form C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn i s /\
  keep2_ghosts fn fn' G tn G' tn' /\
  MEM i (fn_insts fn) /\ MEM op i.inst_operands /\
  MEM j (fn_insts fn') /\ MEM op' j.inst_operands /\
  (op' = op \/
   ?live. set live SUBSET set (ao_compute_fn_iszero_targets (ao_offset_function fn)) /\
          ~MEM i.inst_opcode [JNZ; ASSERT; ASSERT_UNREACHABLE] /\
          op' = ao_resolve_iszero_op live i.inst_opcode op) ==>
  op_taint tn' op' = op_taint tn op /\ op_prov G' op' = op_prov G op
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> Cases_on `op' = op`
  >- (gvs[] >> Cases_on `op` >> simp[op_taint_def, op_prov_def] >>
      rename1 `MEM (Var x) i.inst_operands` >>
      `MEM x (fn_ir_vars fn) /\ MEM x (fn_ir_vars fn')` by
        (rpt conj_tac >> irule lowerDloadPtrStaticTheory.fn_ir_vars_operand >>
         goal_assum drule >> simp[]) >>
      fs[o2RunKeepBoundaryTheory.keep2_ghosts_def, var_taint_def]) >>
  qpat_x_assum `op' = op \/ _` strip_assume_tac >>
  `ssa_form fn` by
    (drule_then strip_assume_tac frame_reachable_functions_member >> fs[EVERY_MEM]) >>
  `ssa_form (ao_offset_function fn)` by
    (mp_tac (Q.INST [`fn0` |-> `ao_offset_function fn`]
       algebraicOptMainShapeProofsTheory.ao_offset_function_ids_outputs) >>
     fs[ssa_form_def]) >>
  mp_tac (Q.INST [`fn` |-> `ao_offset_function fn`, `opc` |-> `i.inst_opcode`]
    (SPEC_ALL ao_pull_resolved_read_origins)) >>
  impl_tac >- fs[] >> strip_tac >>
  `!d v. MEM d (fn_insts (ao_offset_function fn)) /\
         d.inst_opcode = ISZERO /\ MEM v d.inst_outputs ==>
         MEM v (fn_ir_vars fn) /\
         op_taint tn (Var v) = {} /\ op_prov G (Var v) = NONE` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_x_assum `MEM d (fn_insts (ao_offset_function fn))` mp_tac >>
     mp_tac (Q.INST [`fn0` |-> `ao_offset_function fn`]
       algebraicOptMainShapeProofsTheory.ao_offset_function_insts) >>
     simp[] >> disch_then SUBST1_TAC >> simp[MEM_MAP] >>
     disch_then (qx_choose_then `src` strip_assume_tac) >> gvs[] >>
     `src.inst_opcode = ISZERO` by
       (qpat_x_assum `(ao_handle_offset_inst src).inst_opcode = ISZERO` mp_tac >>
        simp[algebraicOptDefsTheory.ao_handle_offset_inst_def] >>
        BasicProvers.EVERY_CASE_TAC >> gvs[]) >>
     `MEM v src.inst_outputs` by
       fs[algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >>
     conj_tac
     >- (qpat_assum `MEM src (fn_insts fn)` (qx_choose_then `bb` strip_assume_tac o
           REWRITE_RULE [unitLabelMapIdentityTheory.fn_insts_MEM]) >>
         simp[fn_ir_vars_member] >> qexistsl_tac [`bb`,`src`] >> simp[]) >>
     mp_tac (Q.INST [`d` |-> `src`] (SPEC_ALL ao_reachable_plain_output)) >> simp[]) >>
  qpat_assum `!d v. MEM d _ /\ _ ==> _` (qspecl_then [`dx`,`x`] mp_tac) >>
  qpat_assum `!d v. MEM d _ /\ _ ==> _` (qspecl_then [`dy`,`y`] mp_tac) >>
  simp[] >> rpt strip_tac >> gvs[] >>
  rename1 `MEM (Var y) j.inst_operands` >>
  `MEM y (fn_ir_vars fn')` by
    (irule lowerDloadPtrStaticTheory.fn_ir_vars_operand >> goal_assum drule >> simp[]) >>
  fs[o2RunKeepBoundaryTheory.keep2_ghosts_def, op_taint_def, op_prov_def, var_taint_def]
QED

Triviality ao_exact_operand_agreement:
  EVERY ssa_form C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn i s /\
  keep2_ghosts fn fn' G tn G' tn' /\
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  f0 = ao_offset_function fn /\
  ao_place_inv C f0 s0 truthy flipped [] g supply /\
  ao_source_prefix C f0 s0 n k F s /\ lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  MEM i (fn_insts fn) /\ MEM op i.inst_operands /\ IS_SOME (eval_operand op s) /\
  MEM j (fn_insts fn') /\ MEM op' j.inst_operands /\
  i.inst_opcode <> PHI /\ ~is_truthy_inst i.inst_opcode /\
  (op' = op \/
   op' = ao_resolve_iszero_op (ao_live_targets dfg (ao_compute_fn_iszero_targets f0))
           i.inst_opcode op) /\
  ao_same_frame s t /\
  (!v. op' = Var v ==> v NOTIN truthy UNION flipped /\
       ao_value_rel truthy flipped v (lookup_var v s) (lookup_var v t0) /\
       lookup_var v t = lookup_var v t0) ==>
  eval_operand op' t = eval_operand op s /\
  op_taint tn' op' = op_taint tn op /\ op_prov G' op' = op_prov G op /\
  execution_frame s = execution_frame t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `op_taint tn' op' = op_taint tn op /\ op_prov G' op' = op_prov G op` by
    (irule ao_retained_operand_ghosts >>
     qexistsl_tac [`C`,`PG`,`fn`,`fn'`,`i`,`j`,`s`,`stk`,`vs`] >>
     qpat_assum `op' = op \/ _` strip_assume_tac >>
     gvs[algebraicOptDefsTheory.is_truthy_inst_def] >>
     disj2_tac >> qexists_tac `ao_live_targets dfg (ao_compute_fn_iszero_targets (ao_offset_function fn))` >>
     simp[algebraicOptChainProofsTheory.ao_live_targets_subset]) >>
  `execution_frame s = execution_frame t` by
    (qpat_assum `ao_same_frame s t` (mp_tac o REWRITE_RULE
       [algebraicOptFoldStepScratchTheory.ao_same_frame_def, state_equiv_frame]) >>
     strip_tac >> qpat_assum `state_frame _ = state_frame _`
       (mp_tac o AP_TERM ``execution_frame``) >> simp_tac bool_ss [execution_frame_state_frame, execution_frame_updates]) >>
  `eval_operand op' t = eval_operand op' s` by
    (drule_then assume_tac ao_same_frame_labels >>
     Cases_on `op'` >> fs[eval_operand_def] >>
     rename1 `lookup_var v t = _` >>
     qpat_x_assum `ao_value_rel _ _ v _ _` mp_tac >>
     simp[algebraicOptFoldStepScratchTheory.ao_value_rel_def,
          algebraicOptRelationProofsTheory.ao_main_lookup_def]) >>
  qsuff_tac `eval_operand op' s = eval_operand op s` >- (disch_tac >> asm_rewrite_tac[]) >>
  qpat_x_assum `op' = op \/ _` strip_assume_tac >- simp[] >>
  Cases_on `op`
  >- gvs[algebraicOptDefsTheory.ao_resolve_iszero_op_def]
  >~ [`eval_operand (Label _) _`] >-
    simp[algebraicOptDefsTheory.ao_resolve_iszero_op_def] >>
  rename1 `MEM (Var x) i.inst_operands` >>
  Cases_on `lookup_var x s` >- fs[eval_operand_def] >>
  rename1 `lookup_var x s = SOME a` >>
  mp_tac (Q.INST [`ctx` |-> `C`, `op` |-> `op'`]
    (SPEC_ALL algebraicOptFoldStepScratchTheory.ao_resolve_value)) >>
  impl_tac >- (gvs[algebraicOptFoldStepScratchTheory.ao_place_inv_def,
                   algebraicOptFoldStepScratchTheory.ao_fold_shape_def] >> first_assum ACCEPT_TAC) >>
  simp[eval_operand_def]
QED

Triviality ao_matched_iszero_assign_effects:
  EVERY (\f. wf_ssa f /\ wf_function f /\ fn_inst_wf f) C.ctx_functions /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\
  ptr_discipline_of F o2_ptr_ok lo C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    stk PG G tn fn i s /\ ~decode_stop G tn fn s /\
  keep2_ghosts fn fn' G tn G' tn' /\ MEM i' (fn_insts fn') /\
  ao_image fn (fn_pv P fn) i i' /\
  i.inst_opcode = ISZERO /\ i'.inst_opcode = ASSIGN /\
  step_inst fuel0 C i s = OK s' /\ step_inst fuel C' i' t = OK t' ==>
  out_taint tn' i' t = out_taint tn i s /\
  out_prov PG' G' i' t' = out_prov PG G i s' /\
  step_taint i' t t' tn' with t_var := FEMPTY =
    step_taint i s s' tn with t_var := FEMPTY
Proof
  strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_then assume_tac frame_reachable_functions_member >>
  drule_then assume_tac o1LowerDloadGhostTheory.frame_reachable_active_inst >>
  drule_then assume_tac contextActiveInstPropsTheory.active_inst_mem_fn_insts >>
  `wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ ssa_form fn` by
    fs[EVERY_MEM, wf_ssa_def] >>
  `EVERY ssa_form C.ctx_functions` by fs[EVERY_MEM, wf_ssa_def] >>
  drule_all_then assume_tac o2AlgebraicAlignmentScratchTheory.ao_image_iszero_assign_operands >>
  `inst_wf i` by (irule mem2varProofsTheory.fn_inst_wf_MEM >> qexists_tac `fn` >> simp[]) >>
  `(?op. i.inst_operands = [op]) /\ (?v. i.inst_outputs = [v])` by
    (qpat_x_assum `inst_wf i` mp_tac >> asm_simp_tac (srw_ss()) [inst_wf_def, LENGTH_EQ_1]) >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by simp[is_terminator_def] >>
  drule_all_then strip_assume_tac fnFrameRequestPrefixTheory.active_inst_next_nonterminator >>
  rename1 `active_inst fn ni (s' with vs_inst_idx := _)` >>
  qabbrev_tac `u = s' with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `tn1 = step_taint i s s' tn` >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    stk PG (step_prov PG G i s') tn1 fn ni u` by
    (simp[Abbr `u`, Abbr `tn1`] >>
     irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
     simp[] >> qexists_tac `fuel0` >> simp[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME i` by
    (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> simp[]) >>
  `s'.vs_current_bb = s.vs_current_bb` by
    (drule_all_then (ACCEPT_TAC o cj 1) venomInstProofsTheory.step_preserves_control_flow) >>
  `fn_avail fn v u` by
    (simp[fn_avail_def, Abbr `u`] >> disj2_tac >> qexists_tac `s.vs_inst_idx` >>
     fs[get_instruction_def, AllCaseEqs()]) >>
  `fn_boundary fn (ao_iszero_operand_clean fn tn1) u` by
    (irule ao_iszero_operand_taint >> simp[] >>
     qexistsl_tac [`C`, `step_prov PG G i s'`, `PG`, `ni`, `lo`, `stk`, `vs`] >> simp[]) >>
  `op_taint tn1 op = {}` by
    (qpat_x_assum `fn_boundary _ _ _`
       (mp_tac o Q.SPEC `v` o REWRITE_RULE [fn_boundary_avail]) >>
     simp[] >> disch_then (qspecl_then [`i`, `op`] mp_tac) >> simp[]) >>
  `op_prov G op = NONE` by
    (mp_tac (Q.INST [`op` |-> `op`] (SPEC_ALL ao_scalar_operand_prov)) >> simp[]) >>
  `op_taint tn op = {}` by
    (Cases_on `op` >> fs[op_taint_def] >> rename1 `i.inst_operands = [Var x]` >>
     `x <> v` by (irule algebraicOptFreshnessProofsTheory.ao_ssa_iszero_not_self >>
       qexistsl_tac [`bb`, `fn`, `i`, `s.vs_inst_idx`] >> simp[] >> drule lookup_block_MEM >> simp[]) >>
     gvs[Abbr `tn1`, step_taint_def, o2Keep2StepTheory.FLOOKUP_set_var_taint]) >>
  `op_prov G' op = NONE /\ op_taint tn' op = {}` by
    (mp_tac (Q.INST [`op'` |-> `op`, `j` |-> `i'`]
       (SPEC_ALL ao_retained_operand_ghosts)) >> simp[]) >>
  `ao_same_frame s s' /\ ao_same_frame t t'` by
    (conj_tac >> irule ao_pull_plain_step_frame >> goal_assum drule >> simp[]) >>
  `step_taint i s s' tn with t_var := FEMPTY = tn with t_var := FEMPTY /\
   step_taint i' t t' tn' with t_var := FEMPTY = tn' with t_var := FEMPTY` by
    (conj_tac >> irule ao_pull_plain_taint_frame >> simp[] >>
     fs[algebraicOptFoldStepScratchTheory.ao_same_frame_def, state_equiv_def,
        execution_equiv_def, execution_frame_def, venom_state_component_equality]) >>
  fs[o2RunKeepBoundaryTheory.keep2_ghosts_def, Abbr `tn1`] >>
  simp[out_taint_def, out_prov_def, first_prov_def] >>
  Cases_on `eval_operand op t` >> Cases_on `eval_operand op s` >> simp[]
QED

Triviality ao_matched_guard_effects:
  MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  i'.inst_opcode = i.inst_opcode /\
  step_inst fuel0 C i s = OK s' /\ step_inst fuel C' i' t = OK t' /\
  tn' with t_var := FEMPTY = tn with t_var := FEMPTY ==>
  out_taint tn' i' t = out_taint tn i s /\
  out_prov PG' G' i' t' = out_prov PG G i s' /\
  step_taint i' t t' tn' with t_var := FEMPTY =
    step_taint i s s' tn with t_var := FEMPTY
Proof
  strip_tac >>
  `s' = s /\ t' = t` by
    (fs[MEM] >> metis_tac[venomInstProofs1Theory.step_assert_identity,
      venomInstProofs1Theory.step_assert_unreachable_identity]) >>
  `step_taint i s s tn = tn with t_var := set_var_taint tn.t_var i.inst_outputs {} /\
   step_taint i' t t tn' = tn' with t_var := set_var_taint tn'.t_var i'.inst_outputs {}` by
    (fs[MEM] >> gvs[lowerDloadGuardProducerTheory.ld_guard_taint, MEM]) >>
  gvs[out_prov_def, MEM] >>
  simp[lowerDloadPtrScalarTheory.out_taint_opcode_exclusion]
QED

Triviality ao_matched_same_assign_effects:
  i.inst_opcode = ASSIGN /\ i'.inst_opcode = ASSIGN /\
  i'.inst_operands = i.inst_operands /\
  (!op. MEM op i.inst_operands ==>
    op_taint tn' op = op_taint tn op /\ op_prov G' op = op_prov G op) /\
  step_inst fuel0 C i s = OK s' /\ step_inst fuel C' i' t = OK t' /\
  tn' with t_var := FEMPTY = tn with t_var := FEMPTY ==>
  out_taint tn' i' t = out_taint tn i s /\
  out_prov PG' G' i' t' = out_prov PG G i s' /\
  step_taint i' t t' tn' with t_var := FEMPTY =
    step_taint i s s' tn with t_var := FEMPTY
Proof
  strip_tac >>
  qpat_assum `step_inst fuel0 C i s = OK s'` mp_tac >>
  qpat_assum `step_inst fuel C' i' t = OK t'` mp_tac >>
  simp[lowerDloadPtrOrdinaryTheory.assign_step_success] >> rpt strip_tac >> gvs[] >>
  `!q u x a un. q.inst_opcode = ASSIGN ==>
     step_taint q u (update_var x a u) un with t_var := FEMPTY =
       un with t_var := FEMPTY` by
    (rpt strip_tac >> irule ao_pull_plain_taint_frame >> simp[update_var_def]) >>
  simp[out_taint_def, out_prov_def, first_prov_def]
QED

Triviality ao_matched_operand_map_effects:
  EVERY ssa_form C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn i s /\
  keep2_ghosts fn fn' G tn G' tn' /\
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  f0 = ao_offset_function fn /\
  ao_place_inv C f0 s0 truthy flipped [] g supply /\
  ao_place C f0 s0 (ao_value_rel truthy flipped) bb i (front ++ [m]) /\
  ao_source_prefix C f0 s0 n k F s /\
  lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  ao_same_frame s t0 /\ ao_same_frame s t /\
  (!x. MEM x (fn_ir_vars f0) ==>
    ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t0) /\
    EVERY (\q. ~MEM x q.inst_outputs) front) /\
  ao_cmp_exec_chunk k C front t0 = OK t /\
  MEM i (fn_insts fn) /\ MEM j (fn_insts fn') /\
  i.inst_opcode <> INVOKE /\ m.inst_opcode <> INVOKE /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\
  ~is_truthy_inst i.inst_opcode /\
  j = ao_post_flip_cmp_inst m /\ j = i with inst_operands := MAP f i.inst_operands /\
  (i.inst_opcode = PARAM ==> j.inst_operands = i.inst_operands) /\
  (!op. MEM op i.inst_operands ==>
    IS_SOME (eval_operand op s) /\
    (f op = op \/ f op =
      ao_resolve_iszero_op (ao_live_targets dfg (ao_compute_fn_iszero_targets f0))
        i.inst_opcode op) /\
    (!v. f op = Var v ==> MEM v (fn_ir_vars f0) /\ v NOTIN truthy UNION flipped)) /\
  step_inst k C i s = OK s' /\ step_inst fuel C' j t = OK t' ==>
  out_taint tn' j t = out_taint tn i s /\
  out_prov PG G' j t' = out_prov PG G i s' /\
  step_taint j t t' tn' with t_var := FEMPTY =
    step_taint i s s' tn with t_var := FEMPTY
Proof
  strip_tac >>
  `j.inst_opcode = i.inst_opcode` by simp[] >>
  `j.inst_opcode <> INVOKE` by simp[] >>
  `step_inst k C m t = OK t'` by
    (qpat_assum `step_inst fuel C' j t = OK t'` mp_tac >>
     simp_tac bool_ss [step_inst_non_invoke, ASSUME ``j.inst_opcode <> INVOKE``,
       ASSUME ``m.inst_opcode <> INVOKE``] >>
     qpat_assum `j = ao_post_flip_cmp_inst m` (fn th =>
       REWRITE_TAC [th, algebraicOptComposeProofsTheory.ao_post_flip_cmp_base])) >>
  `ao_cmp_exec_chunk k C (front ++ [m]) t0 = OK
     (t' with vs_inst_idx := SUC t.vs_inst_idx)` by
    simp[algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_append,
         algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_single] >>
  `ao_same_frame s' (t' with vs_inst_idx := SUC t.vs_inst_idx)` by
    (qpat_assum `ao_place _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_def]) >>
     qpat_assum `!n k s t. lookup_block _ _ = SOME _ /\ _ ==> _`
       (qspecl_then [`n`,`k`,`s`,`t0`] mp_tac) >>
     impl_tac >- (simp[] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
     simp[stateEquivTheory.lift_result_def]) >>
  `execution_frame s = execution_frame t /\ execution_frame s' = execution_frame t'` by
    ((conj_tac >| [qpat_assum `ao_same_frame s t` mp_tac,
                   qpat_assum `ao_same_frame s' _` mp_tac]) >>
     simp_tac bool_ss [algebraicOptFoldStepScratchTheory.ao_same_frame_def, state_equiv_frame] >>
     disch_then (mp_tac o AP_TERM ``execution_frame`` o cj 2) >>
     simp_tac bool_ss [execution_frame_state_frame, execution_frame_updates]) >>
  `tn' with t_var := FEMPTY = tn with t_var := FEMPTY` by
    fs[o2RunKeepBoundaryTheory.keep2_ghosts_def] >>
  `!op. MEM op i.inst_operands ==>
      eval_operand (f op) t = eval_operand op s /\
      op_taint tn' (f op) = op_taint tn op /\ op_prov G' (f op) = op_prov G op` by
    (gen_tac >> disch_tac >>
     `MEM (f op) j.inst_operands` by (simp[MEM_MAP] >> qexists_tac `op` >> simp[]) >>
     qpat_assum `!op. MEM op i.inst_operands ==> _`
       (map_every assume_tac o CONJUNCTS o C MATCH_MP (ASSUME ``MEM op i.inst_operands``)) >>
     `!v. f op = Var v ==> v NOTIN truthy UNION flipped /\
       ao_value_rel truthy flipped v (lookup_var v s) (lookup_var v t0) /\
       lookup_var v t = lookup_var v t0` by
       (gen_tac >> disch_tac >>
        qpat_assum `!v. _ ==> MEM v (fn_ir_vars f0) /\ _` (qspec_then `v` mp_tac) >>
        impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
        qpat_assum `!x. MEM x (fn_ir_vars f0) ==> _` (qspec_then `v` mp_tac) >>
        impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
        mp_tac (Q.INST [`x` |-> `v`] (Q.SPECL [`front`, `k`, `C`, `t0`, `t`]
          algebraicOptFoldStepScratchTheory.ao_chunk_lookup_frame)) >> simp[]) >>
     mp_tac (Q.INST [`op'` |-> `f op`] (SPEC_ALL ao_exact_operand_agreement)) >>
     asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`s1` |-> `s'`, `t1` |-> `t'`] (SPEC_ALL o2Keep2StepTheory.keep2_taint_step)) >>
  impl_tac >- (asm_rewrite_tac[] >> gen_tac >> disch_tac >>
    qpat_assum `!op. _ ==> eval_operand _ _ = _ /\ _` (qspec_then `op`
      (fn th => let val agrees = MATCH_MP th (ASSUME ``MEM op i.inst_operands``)
                in ACCEPT_TAC (CONJ (cj 1 agrees) (cj 2 agrees)) end))) >> strip_tac >>
  `!op. MEM op i.inst_operands ==> op_prov G' (f op) = op_prov G op` by
    (gen_tac >> disch_tac >> qpat_assum `!op. _ ==> eval_operand _ _ = _ /\ _`
       (qspec_then `op` (ACCEPT_TAC o cj 3 o C MATCH_MP (ASSUME ``MEM op i.inst_operands``)))) >>
  asm_rewrite_tac[] >>
  Cases_on `i.inst_opcode = DALLOCA`
  >- (`!v. MEM v i.inst_outputs ==> lookup_var v s' = lookup_var v t'` by
        (qpat_assum `step_inst k C i s = OK s'` mp_tac >>
         qpat_assum `step_inst fuel C' j t = OK t'` mp_tac >>
         simp[lowerDloadPtrDallocaTheory.dalloca_step_success] >>
         rpt strip_tac >> gvs[] >>
         imp_res_tac o1FrameLockstepTheory.execution_frame_fields >>
         simp[blockPrefixEquivTheory.lookup_var_update_var_same]) >>
      mp_tac (Q.INST [`s1` |-> `s'`, `t1` |-> `t'`]
        (SPEC_ALL o2Keep2StepTheory.keep2_out_prov)) >> asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`s1` |-> `s'`, `t1` |-> `t' with vs_vars := s'.vs_vars`]
    (SPEC_ALL o2Keep2StepTheory.keep2_out_prov)) >>
  asm_rewrite_tac[execution_frame_updates] >> simp[lookup_var_def] >>
  simp[out_prov_def]
QED

Triviality ao_matched_offset_effects:
  i.inst_opcode = ADD /\ i.inst_operands = [Label l; Lit d] /\
  j = ao_handle_offset_inst i /\
  tn' with t_var := FEMPTY = tn with t_var := FEMPTY /\
  step_inst fuel C i s = OK s' /\ step_inst fuel' C' j t = OK t' ==>
  out_taint tn' j t = out_taint tn i s /\
  out_prov PG' G' j t' = out_prov PG G i s' /\
  step_taint j t t' tn' with t_var := FEMPTY =
    step_taint i s s' tn with t_var := FEMPTY
Proof
  strip_tac >>
  `j.inst_opcode = OFFSET /\ j.inst_operands = [Lit d; Label l]` by
    fs[algebraicOptDefsTheory.ao_handle_offset_inst_def] >>
  `step_inst fuel' C' i t = OK t'` by
    (qpat_assum `step_inst fuel' C' j t = OK t'` mp_tac >>
     qpat_assum `j = ao_handle_offset_inst i` (fn th =>
       REWRITE_TAC [th, algebraicOptOffsetProofsTheory.ao_offset_step])) >>
  `s'.vs_allocas = s.vs_allocas /\ s'.vs_fmp = s.vs_fmp /\
   t'.vs_allocas = t.vs_allocas /\ t'.vs_fmp = t.vs_fmp` by
    (qpat_x_assum `step_inst fuel C i s = OK s'` mp_tac >>
     qpat_x_assum `step_inst fuel' C' i t = OK t'` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
     simp[exec_pure2_def, eval_operand_def, AllCaseEqs()] >>
     Cases_on `FLOOKUP s.vs_labels l` >> Cases_on `FLOOKUP t.vs_labels l` >>
     simp[AllCaseEqs()] >> rpt strip_tac >> gvs[update_var_def]) >>
  qpat_assum `tn' with t_var := FEMPTY = _` mp_tac >>
  simp[lowerDloadPtrScalarTheory.out_taint_opcode_exclusion,
       out_prov_def, first_prov_def, op_prov_def,
       step_taint_def, mem_taint_def, step_writes_def, codegenRelTheory.source_memory_write_ranges_def,
       range_bytes_def, new_site_bytes_def, written_taint_def, adopt_reset_def,
       store_taint_def, imm_taint_def, FLOOKUP_DEF, EXTENSION, taint_component_equality] >>
  simp[SF CONJ_ss]
QED

Triviality ao_matched_rewrite_taint_frame:
  MEM i.inst_opcode
    [ADD; SUB; MUL; SHL; SHR; SAR; ASSIGN; SIGNEXTEND; Exp; XOR; AND; OR;
     Div; SDIV; Mod; SMOD; EQ; NOT; ISZERO; BALANCE; SELFBALANCE] /\
  u.vs_allocas = s.vs_allocas /\ u.vs_fmp = s.vs_fmp ==>
  step_taint i s u tn with t_var := FEMPTY = tn with t_var := FEMPTY
Proof
  strip_tac >>
  `new_site_bytes s u = {}` by
    simp[new_site_bytes_def, EXTENSION, FLOOKUP_DEF, SF CONJ_ss] >>
  `step_writes i s u = [] /\
   store_taint SSTORE tn i s tn.t_stor = tn.t_stor /\
   store_taint TSTORE tn i s tn.t_trans = tn.t_trans /\
   imm_taint tn i s = tn.t_imm /\
   ~MEM i.inst_opcode [CALL; DELEGATECALL; CREATE; CREATE2]` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     simp[step_writes_def, codegenRelTheory.source_memory_write_ranges_def,
          store_taint_def, imm_taint_def]) >>
  `written_taint tn i s = {}` by
    (`~MEM i.inst_opcode [MSTORE; ISTORE; MCOPY]` by fs[MEM] >>
     qpat_x_assum `MEM i.inst_opcode _` (K ALL_TAC) >>
     fs[MEM] >> simp[written_taint_def] >>
     rpt CASE_TAC >> simp[]) >>
  simp[step_taint_def, mem_taint_def, range_bytes_def, adopt_reset_def,
       taint_component_equality]
QED

Triviality ao_matched_affine_rewrite_effects:
  MEM i.inst_opcode [ADD; SUB] /\ i.inst_operands = [a;b] /\
  ((j.inst_opcode = ASSIGN /\ j.inst_operands = [op] /\
    op_taint tn' op = {} /\ op_prov G' op = first_prov G [a;b]) \/
   (i.inst_opcode = ADD /\ j.inst_opcode = ADD /\ j.inst_operands = [y;x] /\
    op_prov G' x = op_prov G a /\ op_prov G' y = op_prov G b /\
    (op_prov G a = NONE \/ op_prov G b = NONE)) \/
   (i.inst_opcode = SUB /\ j.inst_opcode = NOT /\
    op_prov G a = NONE /\ op_prov G b = NONE)) /\
  s'.vs_allocas = s.vs_allocas /\ s'.vs_fmp = s.vs_fmp /\
  t'.vs_allocas = t.vs_allocas /\ t'.vs_fmp = t.vs_fmp /\
  tn' with t_var := FEMPTY = tn with t_var := FEMPTY ==>
  out_taint tn' j t = out_taint tn i s /\
  out_prov PG' G' j t' = out_prov PG G i s' /\
  step_taint j t t' tn' with t_var := FEMPTY =
    step_taint i s s' tn with t_var := FEMPTY
Proof
  strip_tac >>
  `step_taint i s s' tn with t_var := FEMPTY = tn with t_var := FEMPTY` by
    (irule ao_matched_rewrite_taint_frame >> fs[MEM]) >>
  `step_taint j t t' tn' with t_var := FEMPTY = tn' with t_var := FEMPTY` by
    (irule ao_matched_rewrite_taint_frame >> fs[MEM]) >>
  simp[lowerDloadPtrScalarTheory.out_taint_opcode_exclusion] >>
  fs[MEM, out_prov_def, first_prov_def] >>
  simp[lowerDloadPtrScalarTheory.out_taint_opcode_exclusion, out_taint_def] >>
  rpt CASE_TAC >> gvs[]
QED

Triviality ao_matched_scalar_rewrite_effects:
  MEM i.inst_opcode [Exp; AND; OR; XOR; EQ; Div; SDIV; Mod; SMOD;
                     SIGNEXTEND; BALANCE; ISZERO] /\
  MEM j.inst_opcode [ASSIGN; NOT; ISZERO; AND; SHR; SELFBALANCE] /\
  (MEM j.inst_opcode [ASSIGN; SHR] ==>
    !op. MEM op j.inst_operands ==> op_taint tn' op = {} /\ op_prov G' op = NONE) /\
  s'.vs_allocas = s.vs_allocas /\ s'.vs_fmp = s.vs_fmp /\
  t'.vs_allocas = t.vs_allocas /\ t'.vs_fmp = t.vs_fmp /\
  tn' with t_var := FEMPTY = tn with t_var := FEMPTY ==>
  out_taint tn' j t = out_taint tn i s /\
  out_prov PG' G' j t' = out_prov PG G i s' /\
  step_taint j t t' tn' with t_var := FEMPTY =
    step_taint i s s' tn with t_var := FEMPTY
Proof
  strip_tac >>
  `out_taint tn i s = {} /\ out_prov PG G i s' = NONE` by
    (fs[MEM] >> simp[lowerDloadPtrScalarTheory.out_taint_opcode_exclusion, out_prov_def]) >>
  `step_taint i s s' tn with t_var := FEMPTY = tn with t_var := FEMPTY` by
    (irule ao_matched_rewrite_taint_frame >> fs[MEM]) >>
  `step_taint j t t' tn' with t_var := FEMPTY = tn' with t_var := FEMPTY` by
    (irule ao_matched_rewrite_taint_frame >> fs[MEM]) >>
  `!ops. (!op. MEM op ops ==> op_prov G' op = NONE) ==>
         first_prov G' ops = NONE` by
    (Induct >> simp[first_prov_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  asm_rewrite_tac[] >>
  qpat_x_assum `MEM i.inst_opcode _` (K ALL_TAC) >>
  qpat_x_assum `MEM j.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
  simp[lowerDloadPtrScalarTheory.out_taint_opcode_exclusion, out_prov_def] >>
  fs[MEM] >> simp[out_taint_def] >> rpt CASE_TAC >>
  gvs[MEM, DISJ_IMP_THM, FORALL_AND_THM,
      ptrDisciplineEmptyTaintTheory.shift_taint_empty]
QED

Triviality ao_call_front_opcode:
  ^ao_in /\ lookup_function name C.ctx_functions = SOME fn /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  fn' = ao_post_flip_cmp_function g /\ MEM q (fn_insts g) /\
  ~MEM q.inst_id (MAP (\i. i.inst_id) (fn_insts (ao_offset_function fn))) ==>
  MEM q.inst_opcode [NOT; XOR; ISZERO; ASSIGN]
Proof
  strip_tac >>
  `MEM (ao_post_flip_cmp_inst q) (fn_insts fn')` by
    (qpat_x_assum `MEM q (fn_insts g)` mp_tac >>
     simp[unitLabelMapIdentityTheory.fn_insts_MEM] >> strip_tac >>
     simp[algebraicOptDefsTheory.ao_post_flip_cmp_function_def,
          unitLabelMapIdentityTheory.fn_insts_MEM,MEM_MAP] >>
     qexists_tac `bb with bb_instructions := MAP ao_post_flip_cmp_inst bb.bb_instructions` >>
     simp[] >> conj_tac >- (qexists_tac `bb` >> simp[]) >> simp[MEM_MAP] >> qexists_tac `q` >> simp[]) >>
  `MAP (\i. i.inst_id) (fn_insts (ao_offset_function fn)) =
     MAP (\i. i.inst_id) (fn_insts fn)` by
    simp[algebraicOptMainShapeProofsTheory.ao_offset_function_ids_outputs] >>
  mp_tac (Q.INST [`u` |-> `ao_post_flip_cmp_inst q`] (SPEC_ALL ao_inserted_opcodes)) >>
  impl_tac >- (fs[algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape]) >>
  strip_tac >>
  `~is_comparator (ao_post_flip_cmp_inst q).inst_opcode` by
    fs[passSharedDefsTheory.is_comparator_def] >>
  mp_tac (Q.INST [`i` |-> `q`] (SPEC_ALL o2AlgebraicAlignmentScratchTheory.ao_post_flip_cmp_inst_operands)) >> strip_tac >>
  `~is_comparator q.inst_opcode` by metis_tac[] >>
  `ao_post_flip_cmp_inst q = q` by metis_tac[] >> fs[]
QED

Triviality ao_call_front_agreement:
  ^ao_in /\ lookup_function name C.ctx_functions = SOME fn /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  ao_fn_image C fn s0 fn' truthy flipped g supply cs /\
  lookup_block s.vs_current_bb (ao_offset_function fn).fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (ao_handle_offset_inst i) /\
  EL s.vs_inst_idx (cs s.vs_current_bb) = front ++ m::post /\
  ao_same_frame s t0 /\ ao_cmp_exec_chunk k C front t0 = OK t ==>
  ao_same_frame s t /\
  (!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==>
       lookup_var x t = lookup_var x t0) /\
  MEM m (fn_insts g) /\
  (m.inst_id <> i.inst_id ==> MEM m.inst_opcode [NOT; XOR; ISZERO; ASSIGN])
Proof
  strip_tac >>
  mp_tac (Q.INST [`c` |-> `front ++ m::post`,`lbl` |-> `s.vs_current_bb`,
    `idx` |-> `s.vs_inst_idx`] (SPEC_ALL ao_pull_current_chunk)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `fn_inst_ids_distinct g /\ ssa_form g` by fs[algebraicOptFoldStepScratchTheory.ao_place_inv_def] >>
  mp_tac (Q.INST [`c` |-> `front ++ m::post`,`lbl` |-> `s.vs_current_bb`,
    `idx` |-> `s.vs_inst_idx`,`block_chunks` |-> `cs s.vs_current_bb`] (SPEC_ALL ao_pull_chunk_members)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `EVERY (\j. j.inst_id <> i.inst_id) front` by
    (mp_tac (Q.INST [`id` |-> `i.inst_id`] (SPEC_ALL ao_pull_chunk_before_last)) >>
     impl_tac >- fs[algebraicOptFoldStepScratchTheory.ao_place_def,
        algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >> simp[]) >>
  `!q. MEM q front \/ q = m /\ m.inst_id <> i.inst_id ==>
       MEM q.inst_opcode [NOT; XOR; ISZERO; ASSIGN]` by
    (rpt strip_tac >> irule ao_call_front_opcode >> simp[] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  conj_tac >- (irule algebraicOptEntryScratchTheory.ao_entry_frame_trans >> qexists_tac `t0` >> simp[] >>
    irule ao_pull_replay_frame >> qexistsl_tac [`C`,`front`,`k`] >>
    simp[EVERY_MEM] >> metis_tac[ao_pull_plain_step_frame]) >>
  conj_tac >- (rpt strip_tac >>
    irule algebraicOptFoldStepScratchTheory.ao_chunk_lookup_frame >>
    qexistsl_tac [`C`,`k`,`front`] >> simp[EVERY_MEM] >>
    rpt strip_tac >>
    mp_tac (Q.INST [`R` |-> `ao_value_rel truthy flipped`,`m` |-> `i'`,
      `c` |-> `front ++ m::post`] (SPEC_ALL ao_pull_inserted_outputs)) >>
    impl_tac >- (simp[EVERY_MEM] >> fs[EVERY_MEM]) >>
    disch_then (qspec_then `x` mp_tac) >> simp[]) >>
  simp[] >> metis_tac[]
QED

Triviality ao_matched_resolved_var:
  wf_ssa f0 /\ MEM i (fn_insts f0) /\ MEM op i.inst_operands /\
  ~is_truthy_inst i.inst_opcode /\
  (Var v = op \/ Var v = ao_resolve_iszero_op
    (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) i.inst_opcode op) ==>
  MEM v (fn_ir_vars f0)
Proof
  strip_tac >-
    (fs[fn_ir_vars_member, unitLabelMapIdentityTheory.fn_insts_MEM, inst_uses_def,
        MEM_operand_vars_eq_Var] >> qexistsl_tac [`bb`, `i`] >> simp[]) >>
  mp_tac (Q.INST [`live` |-> `ao_live_targets dfg (ao_compute_fn_iszero_targets f0)`,
    `opc` |-> `i.inst_opcode`] (SPEC_ALL ao_resolved_operand)) >>
  impl_tac >- fs[wf_ssa_def, algebraicOptDefsTheory.is_truthy_inst_def,
                 algebraicOptChainProofsTheory.ao_live_targets_subset] >>
  qpat_x_assum `Var v = ao_resolve_iszero_op _ _ _` (PURE_REWRITE_TAC o single o SYM) >>
  strip_tac >> gvs[fn_ir_vars_member, unitLabelMapIdentityTheory.fn_insts_MEM,
                  inst_uses_def, MEM_operand_vars_eq_Var]
  >- (qexistsl_tac [`bb`, `i`] >> simp[]) >>
  rename1 `MEM d bb1.bb_instructions` >> qexistsl_tac [`bb1`, `d`] >> simp[]
QED

Triviality ao_matched_residual_map:
  ^ao_in /\ lookup_function name C.ctx_functions = SOME fn /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  EVERY ssa_form C.ctx_functions /\ frame_reachable F vs C stk PG G tn fn i s /\
  keep2_ghosts fn fn' G tn G' tn' /\
  wf_function (ao_offset_function fn) /\ wf_ssa (ao_offset_function fn) /\
  fn_inst_wf (ao_offset_function fn) /\ all_reachable (ao_offset_function fn) /\
  ao_fn_image C fn s0 fn' truthy flipped g supply cs /\
  lookup_block s.vs_current_bb (ao_offset_function fn).fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\ ao_handle_offset_inst i = i /\
  EL s.vs_inst_idx (cs s.vs_current_bb) = front ++ [m] /\
  m.inst_id = i.inst_id /\
  ao_source_prefix C (ao_offset_function fn) s0 n k F s /\ ao_same_frame s t0 /\
  (!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==>
     ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t0)) /\
  ao_cmp_exec_chunk k C front t0 = OK t /\
  MEM i (fn_insts fn) /\ MEM i (fn_insts (ao_offset_function fn)) /\ MEM i' (fn_insts fn') /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\
  ~is_comparator i.inst_opcode /\ ~is_truthy_inst i.inst_opcode /\
  i.inst_opcode <> ASSIGN /\
  i' = ao_post_flip_cmp_inst m /\
  (m = i \/ ?dfg. m = ao_resolve_iszero_inst
      (ao_live_targets dfg (ao_compute_fn_iszero_targets (ao_offset_function fn))) i) /\
  (i.inst_opcode = PARAM ==> m.inst_operands = i.inst_operands) /\
  (!op. MEM op i.inst_operands ==> IS_SOME (eval_operand op s)) /\
  step_inst fuel0 C i s = OK s' /\ step_inst fuel C' i' t = OK t' ==>
  out_taint tn' i' t = out_taint tn i s /\
  out_prov PG G' i' t' = out_prov PG G i s' /\
  step_taint i' t t' tn' with t_var := FEMPTY =
    step_taint i s s' tn with t_var := FEMPTY
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ao_same_frame s t /\ MEM m (fn_insts g)` by
    (mp_tac (Q.INST [`post` |-> `[]:instruction list`] (SPEC_ALL ao_call_front_agreement)) >>
     impl_tac >- (gvs[DISJ_ASSOC] >> first_assum ACCEPT_TAC) >> simp[]) >>
  `ao_place C (ao_offset_function fn) s0 (ao_value_rel truthy flipped) bb i (front ++ [m]) /\
   s.vs_inst_idx < LENGTH (cs s.vs_current_bb) /\
   ?b. lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
       b.bb_instructions = FLAT (cs s.vs_current_bb)` by
    (mp_tac (Q.INST [`lbl` |-> `s.vs_current_bb`, `idx` |-> `s.vs_inst_idx`,
       `c` |-> `front ++ [m]`] (SPEC_ALL ao_pull_current_chunk)) >>
     impl_tac >- (gvs[DISJ_ASSOC] >> first_assum ACCEPT_TAC) >>
     disch_then (strip_assume_tac o REWRITE_RULE [ASSUME ``ao_handle_offset_inst i = i``]) >> gvs[]) >>
  `fn_inst_ids_distinct g /\ ssa_form g` by fs[algebraicOptFoldStepScratchTheory.ao_place_inv_def] >>
  `(!q. MEM q (front ++ [m]) ==> MEM q (fn_insts g)) /\
    ALL_DISTINCT (MAP (\q. q.inst_id) (front ++ [m]))` by
    (mp_tac (Q.INST [`lbl` |-> `s.vs_current_bb`, `idx` |-> `s.vs_inst_idx`,
       `c` |-> `front ++ [m]`, `block_chunks` |-> `cs s.vs_current_bb`] (SPEC_ALL ao_pull_chunk_members)) >> impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  `!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==> EVERY (\q. ~MEM x q.inst_outputs) front` by
    (rpt strip_tac >> simp[EVERY_MEM] >> rpt strip_tac >>
     rename1 `MEM q front` >>
     `q.inst_id <> i.inst_id` by
       (mp_tac (Q.INST [`post` |-> `[]:instruction list`, `id` |-> `i.inst_id`]
          (SPEC_ALL ao_pull_chunk_before_last)) >> simp[EVERY_MEM, LAST_APPEND]) >>
     mp_tac (Q.INST [`R` |-> `ao_value_rel truthy flipped`, `m` |-> `q`,
       `c` |-> `front ++ [m]`] (SPEC_ALL ao_pull_inserted_outputs)) >>
     impl_tac >- (asm_rewrite_tac[MEM_APPEND, MEM] >> first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `x` mp_tac) >> simp[]) >>
  `m.inst_opcode = i.inst_opcode` by
    (qpat_assum `m = i \/ _` strip_assume_tac >>
     simp[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields]) >>
  `i' = m` by simp[o2AlgebraicAlignmentScratchTheory.ao_post_flip_cmp_inst_operands] >>
  `!v. MEM (Var v) m.inst_operands ==> v NOTIN truthy UNION flipped` by
    (gen_tac >> disch_tac >>
     qpat_assum `ao_place_inv C (ao_offset_function fn) s0 truthy flipped [] g supply`
       (strip_assume_tac o PURE_REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_inv_def,
          algebraicOptFoldStepScratchTheory.ao_fold_shape_def]) >>
     qpat_assum `!i v. MEM i (fn_insts g) /\ v IN truthy UNION flipped /\ _ ==> _`
       (qspecl_then [`m`, `v`] mp_tac) >> simp[]) >>
  `step_inst k C i s = OK s'` by metis_tac[ptrSafeRunTheory.step_inst_non_invoke_fuel] >>
  `?f dfg. i' = i with inst_operands := MAP f i.inst_operands /\
      !op. f op = op \/ f op = ao_resolve_iszero_op
         (ao_live_targets dfg (ao_compute_fn_iszero_targets (ao_offset_function fn))) i.inst_opcode op` by
    (qpat_assum `m = i \/ _` strip_assume_tac
     >- (qexists_tac `I` >> simp[]) >>
     qexistsl_tac [`ao_resolve_iszero_op (ao_live_targets dfg
       (ao_compute_fn_iszero_targets (ao_offset_function fn))) i.inst_opcode`, `dfg`] >>
     fs[algebraicOptDefsTheory.ao_resolve_iszero_inst_def]) >>
  qpat_assum `i' = m` (fn eq => qpat_assum `i' = i with inst_operands := _`
    (fn upd => assume_tac (TRANS (SYM eq) upd))) >>
  `m.inst_operands = MAP f i.inst_operands` by simp[] >>
  mp_tac (Q.INST [`j` |-> `i'`, `f0` |-> `ao_offset_function fn`] (SPEC_ALL ao_matched_operand_map_effects)) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[o2AlgebraicAlignmentScratchTheory.ao_post_flip_cmp_inst_operands] >>
    conj_tac >- (qpat_assum `i.inst_opcode = PARAM ==> _` mp_tac >> simp[]) >> rpt strip_tac >>
    `MEM (Var v) m.inst_operands` by
      (PURE_ONCE_REWRITE_TAC [ASSUME ``m.inst_operands = MAP f i.inst_operands``] >>
       simp[MEM_MAP] >> qexists_tac `op` >> simp[]) >>
    qpat_assum `!v. MEM (Var v) m.inst_operands ==> _` (qspec_then `v` (fn th =>
      assume_tac (MATCH_MP th (ASSUME ``MEM (Var v) m.inst_operands``)))) >>
    simp[] >> qpat_assum `!op. f op = op \/ _` (qspec_then `op` strip_assume_tac) >>
    mp_tac (Q.INST [`f0` |-> `ao_offset_function fn`] (SPEC_ALL ao_matched_resolved_var)) >> fs[]) >> simp[]
QED

Theorem ao_matched_step_ghosts[local]:
  ^ao_in /\ ^ao_pull_at /\ i'.inst_id = i.inst_id /\
  ~is_terminator i'.inst_opcode /\ i'.inst_opcode <> INVOKE /\
  step_inst fuel C' i' t = OK t' /\
  active_inst fn' j' (t' with vs_inst_idx := SUC t.vs_inst_idx) /\
  step_inst fuel0 C i s = OK s' ==>
  keep2_ghosts fn fn' (step_prov PG G i s') (mode_step_taint F i s s' tn)
    (step_prov PG' G' i' t') (mode_step_taint F i' t t' tn')
Proof
  strip_tac >> Cases_on `is_comparator i.inst_opcode` >-
    (mp_tac (SPEC_ALL ao_matched_comparator_ghosts) >> asm_rewrite_tac[]) >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o PURE_REWRITE_RULE [src_inv_of_def]) >>
  `?P. EVERY (o2_ptr_ok P) C.ctx_functions` by
    (qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs` mp_tac >>
     simp_tac (srw_ss()) [ptr_discipline_of_run_ok, EVERY_MEM] >>
     strip_tac >> qexists_tac `P` >> simp[]) >>
  `ao_image fn (fn_pv P fn) i i'` by
    (mp_tac (SPEC_ALL ao_matched_visit_image) >> asm_rewrite_tac[]) >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_then assume_tac frame_reachable_functions_member >>
  drule_then assume_tac o1LowerDloadGhostTheory.frame_reachable_active_inst >>
  drule_then assume_tac contextActiveInstPropsTheory.active_inst_mem_fn_insts >>
  `EVERY (\f. wf_ssa f /\ wf_function f /\ fn_inst_wf f) C.ctx_functions` by
    (Cases_on `j = 4` >> fs[MEM, EVERY_MEM, o2_fn_row_djmp_inv_def, o2_fn_row_def,
        o1_ctx_shape_at_def, o1_fn_shape_at_def]) >>
  `wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ ssa_form fn` by fs[EVERY_MEM, wf_ssa_def] >>
  `EVERY ssa_form C.ctx_functions` by fs[EVERY_MEM, wf_ssa_def] >>
  `keep2_ghosts fn fn' G tn G' tn' /\ active_inst fn' i' t` by
    fs[ao_pull_pair_def, o2RunKeepBoundaryTheory.keep2_ghosts_def, op_taint_def] >>
  `i'.inst_outputs = i.inst_outputs` by fs[o2AlgebraicAlignmentScratchTheory.ao_image_def] >>
  `MEM i' (fn_insts fn')` by
    (irule contextActiveInstPropsTheory.active_inst_mem_fn_insts >> qexists_tac `t` >> simp[]) >>
  `!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`MEM i (fn_insts fn)`, `MEM i' (fn_insts fn')`, `i'.inst_outputs = i.inst_outputs`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[fn_ir_vars_member, unitLabelMapIdentityTheory.fn_insts_MEM] >> rpt strip_tac >> metis_tac[]) >>
  qsuff_tac
    `out_taint tn' i' t = out_taint tn i s /\ out_prov PG' G' i' t' = out_prov PG G i s' /\
     step_taint i' t t' tn' with t_var := FEMPTY = step_taint i s s' tn with t_var := FEMPTY`
  >- (fs[o2RunKeepBoundaryTheory.keep2_ghosts_def] >>
      simp[step_prov_def, FLOOKUP_set_prov] >> rpt strip_tac >>
      Cases_on `MEM v i.inst_outputs` >>
      gvs[step_taint_def, o2Keep2StepTheory.FLOOKUP_set_var_taint, op_taint_def]) >>
  `tn' with t_var := FEMPTY = tn with t_var := FEMPTY` by fs[o2RunKeepBoundaryTheory.keep2_ghosts_def] >>
  Cases_on `i.inst_opcode = ISZERO /\ i'.inst_opcode = ASSIGN`
  >- (pop_assum strip_assume_tac >> mp_tac (SPEC_ALL ao_matched_iszero_assign_effects) >> simp[]) >>
  Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\ i'.inst_opcode = i.inst_opcode`
  >- (pop_assum strip_assume_tac >> mp_tac (SPEC_ALL ao_matched_guard_effects) >> simp[]) >>
  Cases_on `i.inst_opcode = ASSIGN /\ i'.inst_opcode = ASSIGN /\ i'.inst_operands = i.inst_operands`
  >- (pop_assum strip_assume_tac >> mp_tac (SPEC_ALL ao_matched_same_assign_effects) >> simp[] >>
      impl_tac >- (rpt strip_tac >> mp_tac (Q.INST [`op'` |-> `op`, `j` |-> `i'`]
        (SPEC_ALL ao_retained_operand_ghosts)) >> simp[]) >> simp[]) >>
  Cases_on `i.inst_opcode = ADD /\ (?l d. i.inst_operands = [Label l; Lit d]) /\
            i' = ao_handle_offset_inst i`
  >- (pop_assum strip_assume_tac >> rename1 `i.inst_operands = [Label l; Lit d]` >>
      mp_tac (Q.INST [`j` |-> `i'`, `fuel` |-> `fuel0`, `fuel'` |-> `fuel`]
        (SPEC_ALL ao_matched_offset_effects)) >> simp[]) >>
  qpat_x_assum `MEM j [4; 15]` mp_tac >>
  qpat_x_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_pull_pair_def]) >>
  gvs[ZIP, LIST_REL_def, call_frame_accfupds, algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape] >>
  mp_tac (Q.INST [`fn'` |-> `ao_post_flip_cmp_function g`, `lbl` |-> `s.vs_current_bb`,
      `idx` |-> `s.vs_inst_idx`, `c` |-> `front ++ m::post`] (SPEC_ALL ao_pull_current_chunk)) >>
  impl_tac >- (fs[DISJ_ASSOC] >> first_assum ACCEPT_TAC) >> strip_tac >> gvs[] >>
  `fn_inst_ids_distinct g` by fs[algebraicOptFoldStepScratchTheory.ao_place_inv_def] >>
  `post = []` by
    (mp_tac (Q.INST [`fn'` |-> `ao_post_flip_cmp_function g`] (SPEC_ALL ao_matched_chunk_geometry)) >>
     impl_tac >- (fs[DISJ_ASSOC] >> first_assum ACCEPT_TAC) >> simp[]) >>
  gvs[] >> disch_tac >>
  (Cases_on `ao_handle_offset_inst i = i /\ ~is_truthy_inst i.inst_opcode /\ i.inst_opcode <> ASSIGN /\
    (m = i \/ ?dfg. m = ao_resolve_iszero_inst
      (ao_live_targets dfg (ao_compute_fn_iszero_targets (ao_offset_function fn))) i)`
  >- (pop_assum (map_every assume_tac o CONJUNCTS) >>
      drule o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_lookup >> strip_tac >>
      `all_reachable fn` by fs[o2_fn_row_djmp_inv_def,o2_fn_row_def,EVERY_MEM] >>
      `wf_function (ao_offset_function fn) /\ wf_ssa (ao_offset_function fn) /\
        fn_inst_wf (ao_offset_function fn) /\ all_reachable (ao_offset_function fn)` by
        (rpt conj_tac >-
           (irule algebraicOptOffsetProofsTheory.ao_offset_function_well_formed >> qexists_tac `fn` >> simp[])
         >- (irule algebraicOptOffsetProofsTheory.ao_offset_function_ssa >> qexists_tac `fn` >> simp[])
         >- (irule algebraicOptMainShapeProofsTheory.ao_offset_function_inst_wf >> qexists_tac `fn` >> simp[]) >>
         irule algebraicOptOffsetProofsTheory.ao_offset_all_reachable >> qexists_tac `fn` >> simp[]) >>
      `MEM i (fn_insts (ao_offset_function fn))` by
        (mp_tac (Q.INST [`fn0` |-> `ao_offset_function fn`] (SPEC_ALL algebraicOptMainShapeProofsTheory.ao_offset_function_insts)) >>
         simp[] >> disch_then SUBST1_TAC >> simp[MEM_MAP] >>
         qexists_tac `i` >> simp[]) >>
      `m.inst_opcode = i.inst_opcode` by
        (qpat_assum `m = i \/ _` strip_assume_tac >>
         simp[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields]) >>
      `ao_post_flip_cmp_inst m = m` by simp[o2AlgebraicAlignmentScratchTheory.ao_post_flip_cmp_inst_operands] >>
      `EVERY wf_function C.ctx_functions` by fs[EVERY_MEM] >>
      `i.inst_opcode <> PHI` by (drule_all o2FmpFrameInvariantTheory.frame_reachable_no_phi >> simp[]) >>
      `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> DRET` by
        (Cases_on `i.inst_opcode = DRET` >> fs[is_terminator_def]) >>
      `inst_wf i` by
        (qpat_assum `MEM i (fn_insts fn)`
           (strip_assume_tac o REWRITE_RULE [unitLabelMapIdentityTheory.fn_insts_MEM]) >>
         qpat_assum `fn_inst_wf fn` (mp_tac o REWRITE_RULE [fn_inst_wf_def]) >>
         disch_then irule >> rename1 `MEM srcbb fn.fn_blocks` >> qexists_tac `srcbb` >> simp[]) >>
      `i.inst_opcode = PARAM ==> m.inst_operands = i.inst_operands` by
        (strip_tac >> qpat_assum `m = i \/ _` strip_assume_tac >>
         fs[inst_wf_def,algebraicOptDefsTheory.ao_resolve_iszero_inst_def,
            algebraicOptDefsTheory.ao_resolve_iszero_op_def]) >>
      `o1_fn_shape_at ShapeO2 C fn` by fs[o1_ctx_shape_at_def,EVERY_MEM] >>
      `o2_label_positions_ok i` by (drule o1_fn_shape_at_o2_label_positions_ok >> simp[EVERY_MEM]) >>
      drule_then assume_tac o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_entry >>
      `!op. MEM op i.inst_operands ==> IS_SOME (eval_operand op s)` by
        (gen_tac >> disch_tac >> Cases_on `op` >> simp[eval_operand_def]
         >- (drule_all o1ContractSueTheory.sue_frame_reach_operand_defined >> simp[lookup_var_def,FLOOKUP_DEF]) >>
         drule_all ao_matched_label_kind >> simp[] >> strip_tac
         >- (drule frame_reachable_labels >> fs[o1_run_state_ok_def,lowerDloadDefsTheory.code_layout_valid_def]) >>
         rename1 `MEM (Label lbl) i.inst_operands` >>
         mp_tac (Q.INST [`op` |-> `Label lbl`, `u` |-> `s'`, `fuel` |-> `fuel0`]
           (SPEC_ALL ao_label_copy_step_defined)) >> simp[eval_operand_def]) >>
      `?n l. k <= l /\ ao_source_prefix C (ao_offset_function fn) s0 n l F s` by
        (drule_all ao_frame_source_prefix >> simp[algebraicOptFoldStepScratchTheory.ao_offset_source_prefix]) >>
      `ao_cmp_exec_chunk l C front t0 = OK t` by
        (mp_tac (Q.SPECL [`front`,`k`,`l`,`C`,`t0`,`t`] ao_chunk_params_labels_fuel) >>
         impl_tac >- fs[algebraicOptFoldStepScratchTheory.ao_place_def,EVERY_APPEND,EVERY_MEM] >> simp[]) >>
      `fn.fn_name = name` by (drule ctxLookupAgreeHelpersTheory.lookup_function_selected_name >> simp[]) >>
      mp_tac (Q.INST [`fn'` |-> `ao_post_flip_cmp_function g`, `i'` |-> `ao_post_flip_cmp_inst m`,
         `name` |-> `fn.fn_name`, `k` |-> `l`] (SPEC_ALL ao_matched_residual_map)) >>
      impl_tac >- (fs[DISJ_ASSOC] >> gvs[] >> rpt conj_tac >>
        TRY (first_assum ACCEPT_TAC) >> DISJ2_TAC >> qexists_tac `dfg` >> simp[]) >> simp[])) >>
  (Cases_on `MEM i.inst_opcode [Exp; AND; OR; XOR; EQ; Div; SDIV; Mod; SMOD;
      SIGNEXTEND; BALANCE; ISZERO] /\ MEM (ao_post_flip_cmp_inst m).inst_opcode [NOT; ISZERO; AND; SELFBALANCE]`
  >- (pop_assum strip_assume_tac >>
      `i.inst_opcode <> INVOKE /\ allocation_free_opcode i.inst_opcode /\
        allocation_free_opcode (ao_post_flip_cmp_inst m).inst_opcode` by fs[MEM,ptrDisciplineEmptyTaintTheory.allocation_free_opcode_def] >>
      `s'.vs_allocas = s.vs_allocas /\ t'.vs_allocas = t.vs_allocas` by
        (conj_tac >- (mp_tac (Q.INST [`inst` |-> `i`, `ctx` |-> `C`, `fuel` |-> `fuel0`]
           (SPEC_ALL ptrDisciplineEmptyTaintTheory.allocation_free_step_allocas)) >> simp[]) >>
         mp_tac (Q.INST [`inst` |-> `ao_post_flip_cmp_inst m`, `ctx` |-> `C'`, `s` |-> `t`, `s'` |-> `t'`]
           (SPEC_ALL ptrDisciplineEmptyTaintTheory.allocation_free_step_allocas)) >> simp[]) >>
      `s'.vs_fmp = s.vs_fmp /\ t'.vs_fmp = t.vs_fmp` by
        (conj_tac >- (mp_tac (Q.INST [`inst` |-> `i`, `ctx` |-> `C`, `fuel` |-> `fuel0`]
           (SPEC_ALL ptrDisciplineEmptyTaintTheory.allocation_free_step_fmp_ok)) >> simp[]) >>
         mp_tac (Q.INST [`inst` |-> `ao_post_flip_cmp_inst m`, `ctx` |-> `C'`, `s` |-> `t`, `s'` |-> `t'`]
           (SPEC_ALL ptrDisciplineEmptyTaintTheory.allocation_free_step_fmp_ok)) >> simp[]) >>
      mp_tac (Q.INST [`j` |-> `ao_post_flip_cmp_inst m`] (SPEC_ALL ao_matched_scalar_rewrite_effects)) >>
      fs[MEM] >> simp[out_prov_def])) >>
  cheat
QED

Theorem ao_pull_matched_step:
  ^ao_in /\ ^ao_pull_at /\ i'.inst_id = i.inst_id /\
  ~is_terminator i'.inst_opcode /\ i'.inst_opcode <> INVOKE /\
  step_inst fuel C' i' t = OK t' /\
  active_inst fn' j' (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  ?fuel0 s' i1.
    step_inst fuel0 C i s = OK s' /\
    active_inst fn i1 (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
    keep2_ghosts fn fn' (step_prov PG G i s') (mode_step_taint F i s s' tn)
      (step_prov PG' G' i' t') (mode_step_taint F i' t t' tn') /\
    (keep2_ghosts fn fn' (step_prov PG G i s') (mode_step_taint F i s s' tn)
       (step_prov PG' G' i' t') (mode_step_taint F i' t t' tn') ==>
     ao_pull_pair C C'
       stk PG (step_prov PG G i s') (mode_step_taint F i s s' tn)
       fn i1 (s' with vs_inst_idx := SUC s.vs_inst_idx)
       stk' PG' (step_prov PG' G' i' t') (mode_step_taint F i' t t' tn')
       fn' j' (t' with vs_inst_idx := SUC t.vs_inst_idx))
Proof
  strip_tac >>
  `!fuel0 s'. step_inst fuel0 C i s = OK s' ==>
    keep2_ghosts fn fn' (step_prov PG G i s') (mode_step_taint F i s s' tn)
      (step_prov PG' G' i' t') (mode_step_taint F i' t t' tn')` by
    (rpt gen_tac >> strip_tac >> mp_tac (SPEC_ALL ao_matched_step_ghosts) >>
     asm_rewrite_tac[]) >>
  `EVERY (\f. wf_ssa f /\ all_reachable f /\
    EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l]) (fn_insts f)) C.ctx_functions` by
    (simp[EVERY_MEM] >> gen_tac >> disch_tac >>
     qpat_assum `EVERY (o2_fn_row_djmp_inv j) _`
       (drule o REWRITE_RULE [EVERY_MEM]) >>
     fs[o2_fn_row_djmp_inv_def,o2_fn_row_def,EVERY_MEM]) >>
  qpat_x_assum `MEM j [4; 15]` (K ALL_TAC) >>
  qpat_x_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_pull_pair_def]) >>
  gvs[ZIP,LIST_REL_def,call_frame_accfupds] >>
  gvs[algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape] >>
  mp_tac (Q.INST [`fn'` |-> `ao_post_flip_cmp_function g`]
    (SPEC_ALL ao_matched_chunk_geometry)) >>
  impl_tac >- (fs[DISJ_ASSOC] >> first_assum ACCEPT_TAC) >> strip_tac >> gvs[] >>
  drule_then strip_assume_tac (iffLR (SPEC_ALL algebraicOptFoldStepScratchTheory.ao_place_def)) >>
  `~is_terminator i.inst_opcode /\ EVERY (\j. ~is_terminator j.inst_opcode) front` by
    (fs[EVERY_APPEND,algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape,
        algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >>
     qpat_x_assum `EVERY (\j. is_terminator j.inst_opcode <=> _) _` mp_tac >>
     simp[EVERY_MEM]) >>
  `m.inst_opcode <> INVOKE` by
    (strip_tac >> `~is_comparator m.inst_opcode` by
       fs[passSharedDefsTheory.is_comparator_def] >>
     `ao_post_flip_cmp_inst m = m` by
       (irule (cj 2 o2AlgebraicAlignmentScratchTheory.ao_post_flip_cmp_inst_operands) >> simp[]) >>
     gvs[]) >>
  qpat_assum `!lbl bb b. lookup_block _ _ = SOME _ /\ _ ==> _`
    (qspecl_then [`s.vs_current_bb`,`bb`,`b`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `MEM m (fn_insts g)` by
    (simp[unitLabelMapIdentityTheory.fn_insts_MEM] >>
     qexists_tac `b` >> conj_tac >- metis_tac[lookup_block_MEM] >>
     simp[MEM_FLAT] >> qexists_tac `front ++ [m]` >> simp[] >>
     `s.vs_inst_idx < LENGTH (cs s.vs_current_bb)` by
       fs[LIST_REL_EL_EQN,get_instruction_def,AllCaseEqs()] >>
     drule EL_MEM >> simp[]) >>
  `MEM (ao_handle_offset_inst i) (fn_insts (ao_offset_function fn))` by
    (simp[unitLabelMapIdentityTheory.fn_insts_MEM] >>
     qexists_tac `bb` >> conj_tac >- metis_tac[lookup_block_MEM] >>
     fs[get_instruction_def,AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `MEM i.inst_opcode [INVOKE; PARAM; FMP_PARAM; OFFSET; CODECOPY] ==>
   ao_post_flip_cmp_inst m = i \/ ?targets. ao_post_flip_cmp_inst m = ao_resolve_iszero_inst targets i` by
    (strip_tac >> mp_tac (Q.INST [`fn'` |-> `ao_post_flip_cmp_function g`]
      (SPEC_ALL ao_matched_residual_image)) >>
     impl_tac >- (fs[DISJ_ASSOC,algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >>
       first_assum ACCEPT_TAC) >> simp[]) >>
  `i.inst_opcode <> INVOKE` by
    (strip_tac >> qpat_assum `MEM i.inst_opcode _ ==> _` mp_tac >>
     simp[] >> strip_tac >> gvs[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields]) >>
  drule o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_lookup >> strip_tac >>
  drule_then assume_tac lookup_function_MEM >>
  qpat_assum `o1_ctx_shape_at _ _` (strip_assume_tac o REWRITE_RULE
    [fnScheduleContextShapeTheory.o1_ctx_shape_at_components]) >>
  `o1_fn_shape_at ShapeO2 C fn` by fs[EVERY_MEM] >>
  `EVERY wf_function C.ctx_functions` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `EVERY (o1_fn_shape_at _ _) _` (drule o REWRITE_RULE [EVERY_MEM]) >>
     simp[o2PassContractTheory.o1_fn_shape_at_components]) >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ all_reachable fn` by
    fs[o2PassContractTheory.o1_fn_shape_at_components,EVERY_MEM] >>
  drule_then assume_tac o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_entry >>
  drule_then assume_tac frame_reach_active >>
  drule_then assume_tac contextActiveInstPropsTheory.active_inst_mem_fn_insts >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `i.inst_opcode <> PHI` by metis_tac[o2FmpFrameInvariantTheory.frame_reachable_no_phi] >>
  `inst_wf i /\ o2_label_positions_ok i` by
    (conj_tac >- (qpat_assum `MEM i (fn_insts fn)`
       (strip_assume_tac o REWRITE_RULE [unitLabelMapIdentityTheory.fn_insts_MEM]) >>
       qpat_assum `fn_inst_wf fn` (mp_tac o REWRITE_RULE [fn_inst_wf_def]) >>
       disch_then irule >> rename1 `MEM srcbb fn.fn_blocks` >> qexists_tac `srcbb` >> simp[]) >>
     drule o1_fn_shape_at_o2_label_positions_ok >> simp[EVERY_MEM]) >>
  `t.vs_params = s.vs_params /\ t.vs_labels = s.vs_labels` by
    (mp_tac (Q.SPECL [`front`,`k`,`k`,`C`,`t0`,`t`] ao_chunk_params_labels_fuel) >> simp[] >> strip_tac >>
     drule_then assume_tac ao_same_frame_params >> drule_then assume_tac ao_same_frame_labels >> simp[]) >>
  `!idx. MEM i.inst_opcode [PARAM; FMP_PARAM] /\ i.inst_operands = [Lit idx] ==>
     w2n idx < LENGTH s.vs_params` by
    (rpt strip_tac >>
     `ao_post_flip_cmp_inst m = i \/ ?targets. ao_post_flip_cmp_inst m = ao_resolve_iszero_inst targets i` by
       (qpat_assum `MEM i.inst_opcode _ ==> _` irule >> fs[]) >>
     qpat_assum `t.vs_params = s.vs_params` (ONCE_REWRITE_TAC o single o GSYM) >>
     irule ao_param_step_bound >>
     qexistsl_tac [`C'`,`fuel`,`ao_post_flip_cmp_inst m`,`t'`] >>
     fs[algebraicOptDefsTheory.ao_resolve_iszero_inst_def,
        algebraicOptDefsTheory.ao_resolve_iszero_op_def]) >>
  `s.vs_labels = vs.vs_labels` by
    (drule frame_reachable_labels >> simp[]) >>
  `!op. MEM op i.inst_operands ==> IS_SOME (eval_operand op s)` by
    (gen_tac >> disch_tac >> Cases_on `op` >> simp[eval_operand_def]
     >- (drule_all o1ContractSueTheory.sue_frame_reach_operand_defined >>
         simp[lookup_var_def,FLOOKUP_DEF]) >>
     drule_all ao_matched_label_kind >> simp[] >> strip_tac
     >- fs[o1_run_state_ok_def,lowerDloadDefsTheory.code_layout_valid_def] >>
     `ao_post_flip_cmp_inst m = i \/ ?targets. ao_post_flip_cmp_inst m = ao_resolve_iszero_inst targets i` by
       (qpat_assum `MEM i.inst_opcode _ ==> _` irule >> fs[]) >>
     `MEM (Label s') (ao_post_flip_cmp_inst m).inst_operands` by
       (fs[algebraicOptDefsTheory.ao_resolve_iszero_inst_def,MEM_MAP] >>
        qexists_tac `Label s'` >> simp[algebraicOptDefsTheory.ao_resolve_iszero_op_def]) >>
     `MEM (ao_post_flip_cmp_inst m).inst_opcode [OFFSET; CODECOPY]` by
       fs[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields] >>
     `IS_SOME (eval_operand (Label s') t)` by
       (irule ao_label_copy_step_defined >> qexistsl_tac [`C'`,`fuel`,`ao_post_flip_cmp_inst m`,`t'`] >> simp[]) >>
     qpat_x_assum `IS_SOME (eval_operand (Label s') t)` mp_tac >>
     simp[eval_operand_def] >> metis_tac[]) >>
  `(i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])` by
    (qpat_assum `EVERY (\f. wf_ssa f /\ _) _` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `fn` mp_tac) >> simp[] >>
     disch_then (mp_tac o cj 3) >> simp[EVERY_MEM] >> metis_tac[]) >>
  `!l e. step_inst l C i s <> Error e` by
    (rpt gen_tac >> irule ao_matched_nonerror >> asm_rewrite_tac[]) >>
  `?n l. k <= l /\ ao_source_prefix C fn s0 n l F s` by
    (drule_all ao_frame_source_prefix >> disch_then (qspec_then `k` ACCEPT_TAC)) >>
  `ao_cmp_exec_chunk l C front t0 = OK t` by
    (mp_tac (Q.SPECL [`front`,`k`,`l`,`C`,`t0`,`t`] ao_chunk_params_labels_fuel) >> simp[]) >>
  `step_inst l C m t = OK t'` by
    (qpat_x_assum `step_inst fuel C' (ao_post_flip_cmp_inst m) t = OK t'` mp_tac >>
     asm_simp_tac (srw_ss()) [step_inst_non_invoke,algebraicOptComposeProofsTheory.ao_post_flip_cmp_base]) >>
  `ao_cmp_exec_chunk l C (front ++ [m]) t0 = OK (t' with vs_inst_idx := SUC t.vs_inst_idx)` by
    simp[algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_append,
         algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_single] >>
  `ao_source_prefix C (ao_offset_function fn) s0 n l F s` by
    simp[algebraicOptFoldStepScratchTheory.ao_offset_source_prefix] >>
  `?s'. step_inst l C i s = OK s' /\
    ao_same_frame s' (t' with vs_inst_idx := SUC t.vs_inst_idx) /\
    !x. MEM x i.inst_outputs ==>
      ao_value_rel truthy flipped x (lookup_var x s') (lookup_var x t')` by
    (qpat_assum `!n k s t. lookup_block _ _ = SOME _ /\ _ ==> _`
       (qspecl_then [`n`,`l`,`s`,`t0`] mp_tac) >>
     impl_tac >- (simp[] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
     simp[algebraicOptOffsetProofsTheory.ao_offset_step,
          algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape,
          lookup_var_def] >>
     Cases_on `step_inst l C i s` >> simp[stateEquivTheory.lift_result_def]) >>
  `!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==>
    ao_value_rel truthy flipped x (lookup_var x s') (lookup_var x t')` by
    (gen_tac >> disch_tac >> Cases_on `MEM x i.inst_outputs` >> simp[] >>
     `lookup_var x s' = lookup_var x s` by
       (irule step_preserves_non_output_vars >> qexistsl_tac [`C`,`l`,`i`] >> simp[]) >>
     `EVERY (\j. ~MEM x j.inst_outputs) (front ++ [m])` by
       (PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >> rpt strip_tac >>
        qpat_assum `!j x. MEM j _ /\ MEM x j.inst_outputs ==> _` drule_all >>
        fs[algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape]) >>
     `lookup_var x t' = lookup_var x t0` by
       (mp_tac (Q.SPECL [`front ++ [m]`,`l`,`C`,`t0`,
          `t' with vs_inst_idx := SUC t.vs_inst_idx`] algebraicOptFoldStepScratchTheory.ao_chunk_lookup_frame) >>
        simp[lookup_var_def]) >> simp[]) >>
  `s'.vs_current_bb = s.vs_current_bb` by
    (drule_all venomInstPropsTheory.step_preserves_control_flow >> simp[]) >>
  `?i1. active_inst fn i1 (s' with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule o1LowerDloadReadinessTheory.ld_nonterminator_successor >> simp[] >> qexists_tac `i` >> simp[]) >>
  `frame_reach C fn s0 i1 (s' with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule (cj 2 frame_reach_rules) >> simp[] >> qexistsl_tac [`l`,`i`] >> simp[]) >>
  `ao_same_frame (s' with vs_inst_idx := SUC s.vs_inst_idx)
                 (t' with vs_inst_idx := SUC t.vs_inst_idx) /\
   t'.vs_current_bb = s.vs_current_bb` by
    (qpat_x_assum `ao_same_frame s' _` mp_tac >>
     simp[algebraicOptFoldStepScratchTheory.ao_same_frame_def,state_equiv_frame,state_frame_def,venom_state_component_equality] >>
     strip_tac >> simp[]) >>
  `s.vs_inst_idx < LENGTH (cs s.vs_current_bb)` by
    (qpat_assum `LIST_REL _ bb.bb_instructions (cs s.vs_current_bb)`
       (mp_tac o MATCH_MP LIST_REL_LENGTH) >>
     qpat_assum `get_instruction bb s.vs_inst_idx = SOME _`
       (mp_tac o PURE_REWRITE_RULE [get_instruction_def]) >>
     Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions` >> simp[]) >>
  `TAKE (SUC s.vs_inst_idx) (cs s.vs_current_bb) =
    TAKE s.vs_inst_idx (cs s.vs_current_bb) ++ [front ++ [m]]` by
    (simp_tac bool_ss [arithmeticTheory.ADD1] >> metis_tac[TAKE_EL_SNOC,SNOC_APPEND]) >>
  `SUC t.vs_inst_idx = LENGTH (FLAT (TAKE (SUC s.vs_inst_idx) (cs s.vs_current_bb)))` by
    (drule algebraicOptCmpBlockProofsTheory.ao_cmp_exec_chunk_index >> simp[]) >>
  `?bb0. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb0 /\
    get_instruction bb0 (SUC s.vs_inst_idx) = SOME i1` by
    (mp_tac (Q.INST [`s` |-> `s' with vs_inst_idx := SUC s.vs_inst_idx`,
       `inst` |-> `i1`] (SPEC_ALL lowerDloadPtrRawReachableTheory.active_inst_block_lookup)) >>
     fs[wf_function_def]) >>
  `get_instruction bb (SUC s.vs_inst_idx) = SOME (ao_handle_offset_inst i1)` by
    (qpat_x_assum `lookup_block s.vs_current_bb (MAP _ _) = SOME bb` mp_tac >>
     simp[algebraicOptOffsetProofsTheory.ao_offset_lookup_block] >>
     disch_then (SUBST1_TAC o GSYM) >> simp[algebraicOptOffsetProofsTheory.ao_offset_get_instruction]) >>
  `SUC s.vs_inst_idx < LENGTH (cs s.vs_current_bb)` by
    (qpat_assum `LIST_REL _ bb.bb_instructions (cs s.vs_current_bb)`
       (mp_tac o MATCH_MP LIST_REL_LENGTH) >>
     qpat_assum `get_instruction bb (SUC s.vs_inst_idx) = SOME _`
       (mp_tac o PURE_REWRITE_RULE [get_instruction_def]) >>
     Cases_on `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` >> simp[]) >>
  `?m1 post1. EL (SUC s.vs_inst_idx) (cs s.vs_current_bb) = m1::post1` by
    (qpat_assum `LIST_REL (\i c. ao_place _ _ _ _ _ i c /\ _) _ _`
       (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
     qpat_assum `!n. n < LENGTH bb.bb_instructions ==> _`
       (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
     impl_tac >- fs[] >> BETA_TAC >> strip_tac >>
     qpat_x_assum `ao_place _ _ _ _ _ _ (EL (SUC s.vs_inst_idx) _)`
       (strip_assume_tac o REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_def]) >>
     Cases_on `EL (SUC s.vs_inst_idx) (cs s.vs_current_bb)` >> fs[]) >>
  `DROP (SUC s.vs_inst_idx) (cs s.vs_current_bb) =
    (m1::post1)::DROP (SUC (SUC s.vs_inst_idx)) (cs s.vs_current_bb)` by
    (mp_tac (Q.ISPECL [`cs s.vs_current_bb:instruction list list`,`SUC s.vs_inst_idx`] DROP_EL_CONS) >>
     simp[GSYM arithmeticTheory.ADD1]) >>
  `b.bb_instructions = FLAT (TAKE (SUC s.vs_inst_idx) (cs s.vs_current_bb)) ++
    m1::(post1 ++ FLAT (DROP (SUC (SUC s.vs_inst_idx)) (cs s.vs_current_bb)))` by
    (qpat_assum `b.bb_instructions = FLAT _` (ONCE_REWRITE_TAC o single) >>
     CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV (GSYM (Q.ISPECL
       [`SUC s.vs_inst_idx`,`cs s.vs_current_bb:instruction list list`] TAKE_DROP))))) >> simp[]) >>
  `ALL_DISTINCT (fn_labels (ao_post_flip_cmp_function g))` by
    (qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_inv_def]) >>
     qpat_assum `ao_fold_shape _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_fold_shape_def]) >>
     `MAP (\b. b.bb_label) (ao_offset_function fn).fn_blocks = MAP (\b. b.bb_label) g.fn_blocks` by
       (PURE_REWRITE_TAC [MAP_EQ_LIST_REL] >> conj_tac
        >- (qpat_assum `LIST_REL (\b0 b. b.bb_label = b0.bb_label) _ _`
             (ACCEPT_TAC o MATCH_MP LIST_REL_LENGTH)) >>
        irule LIST_REL_mono >> qexists_tac `\b0 b. b.bb_label = b0.bb_label` >>
        asm_rewrite_tac[] >> simp[]) >>
     fs[fn_labels_def,wf_function_def,algebraicOptDefsTheory.ao_post_flip_cmp_function_def,MAP_MAP_o,combinTheory.o_DEF]) >>
  `lookup_block s.vs_current_bb (ao_post_flip_cmp_function g).fn_blocks =
    SOME (b with bb_instructions := MAP ao_post_flip_cmp_inst b.bb_instructions)` by
    simp[algebraicOptDefsTheory.ao_post_flip_cmp_function_def,lookup_block_map] >>
  `get_instruction (b with bb_instructions := MAP ao_post_flip_cmp_inst b.bb_instructions)
    (SUC t.vs_inst_idx) = SOME j'` by
    (mp_tac (Q.INST [`s` |-> `t' with vs_inst_idx := SUC t.vs_inst_idx`,
       `fn` |-> `ao_post_flip_cmp_function g`,`inst` |-> `j'`]
       (SPEC_ALL lowerDloadPtrRawReachableTheory.active_inst_block_lookup)) >> simp[]) >>
  `j' = ao_post_flip_cmp_inst m1` by
    (qpat_x_assum `get_instruction (b with bb_instructions := _) _ = SOME j'` mp_tac >>
     qpat_assum `SUC t.vs_inst_idx = LENGTH _` (ONCE_REWRITE_TAC o single) >>
     qpat_assum `b.bb_instructions = FLAT (TAKE _ _) ++ _` (ONCE_REWRITE_TAC o single) >>
     simp[get_instruction_def,EL_APPEND_EQN]) >>
  `keep2_ghosts fn (ao_post_flip_cmp_function g) (step_prov PG G i s')
     (mode_step_taint F i s s' tn) (step_prov PG G' (ao_post_flip_cmp_inst m) t')
     (mode_step_taint F (ao_post_flip_cmp_inst m) t t' tn')` by
    (qpat_x_assum `!fuel0 s'. step_inst fuel0 C i s = OK s' ==> _`
      (qspecl_then [`l`,`s'`] mp_tac) >> simp[]) >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  qpat_x_assum `keep2_ghosts fn _ (step_prov _ _ _ _) _ _ _`
    (assume_tac o REWRITE_RULE [mode_step_taint_false]) >>
  qexistsl_tac [`l`,`s'`,`i1`] >> asm_rewrite_tac[mode_step_taint_false] >>
  `step_taint (ao_post_flip_cmp_inst m) t t' tn' with t_var := FEMPTY =
   step_taint i s s' tn with t_var := FEMPTY` by
    (qpat_assum `keep2_ghosts fn _ (step_prov _ _ _ _) _ _ _`
       (ACCEPT_TAC o cj 5 o REWRITE_RULE [o2RunKeepBoundaryTheory.keep2_ghosts_def,mode_step_taint_false])) >>
  simp[ao_pull_pair_def] >>
  qexistsl_tac [`rs`,`s0`] >> simp[ZIP,LIST_REL_def,call_frame_accfupds] >>
  conj_tac >-
    (qpat_x_assum `active_inst (ao_post_flip_cmp_function g) j' _` mp_tac >> simp[]) >>
  conj_tac >-
    (qpat_x_assum `keep2_ghosts fn _ (step_prov _ _ _ _) _ _ _` mp_tac >>
     simp[o2RunKeepBoundaryTheory.keep2_ghosts_def,op_taint_def]) >>
  qexistsl_tac [`truthy`,`flipped`,`g`,`supply`,`cs`,`l`,`[]`,`m1`,`post1`,
    `t' with vs_inst_idx := SUC t.vs_inst_idx`] >>
  simp[algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_def,lookup_var_def] >>
  conj_tac >-
    (qpat_x_assum `!i j. MEM i _ /\ MEM j _ /\ j.inst_id = i.inst_id /\
       ((i.inst_opcode = GAS \/ _) \/ _) ==> _` mp_tac >> simp[]) >>
  qpat_x_assum `!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==> ao_value_rel _ _ _ (lookup_var x s') _`
    mp_tac >> simp[lookup_var_def]
QED

Triviality ao_pull_djmp_image:
  ^ao_in /\ ^ao_pull_at /\ i'.inst_id = i.inst_id /\ i.inst_opcode = DJMP ==>
  ?s0 f0 bb truthy flipped g supply m sel tgts w.
    f0 = ao_offset_function fn /\ wf_function fn /\ fn_inst_wf fn /\
    wf_ssa fn /\ all_reachable fn /\ frame_reach C fn s0 i s /\
    ao_fold_shape f0 s0 (truthy UNION flipped) [] g supply /\
    lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i /\
    ao_place C f0 s0 (ao_value_rel truthy flipped) bb i [m] /\
    MEM m (fn_insts g) /\ m.inst_opcode = DJMP /\
    i' = ao_post_flip_cmp_inst m /\
    (!x. MEM x (fn_ir_vars f0) ==>
         ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t)) /\
    s.vs_labels = t.vs_labels /\ i.inst_operands = sel :: MAP Label tgts /\
    ~is_label_operand sel /\ eval_operand sel s = SOME w /\
    (m = i \/ ?dfg. m = ao_resolve_iszero_inst
       (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) i)
Proof
  strip_tac >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `EVERY (\f. wf_ssa f) C.ctx_functions /\ all_reachable fn` by
    (Cases_on `j = 4` >> fs[MEM, EVERY_MEM, o2_fn_row_djmp_inv_def, o2_fn_row_def]) >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn` by
    fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components,
       o1_fn_shape_at_components, EVERY_MEM] >>
  fs[ao_pull_pair_def] >> qpat_x_assum `LIST_REL _ (ZIP (stk,rs)) stk'` kall_tac >>
  drule frame_reach_active >> disch_then (assume_tac o MATCH_MP active_inst_mem_fn_insts) >>
  `inst_wf i /\ inst_shape_ok_at ShapeO2 i` by
    fs[fmpStepStructuralTheory.fn_inst_wf_fn_insts, o2UnitShapePropsTheory.fn_shape_ok_at_components, EVERY_MEM] >>
  drule_all djmpStepFactsTheory.inst_shape_ok_at_djmp >> strip_tac >>
  qabbrev_tac `f0 = ao_offset_function fn` >>
  fs[algebraicOptDefsTheory.ao_handle_offset_inst_def] >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_inv_def]) >>
  qpat_assum `ao_fold_shape _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_fold_shape_def]) >>
  `?b. lookup_block s.vs_current_bb g.fn_blocks = SOME b /\ MEM b g.fn_blocks` by
    (drule_then (qspec_then `s.vs_current_bb` mp_tac) branchOptCheckProofsTheory.lookup_block_LIST_REL >>
     simp[] >> disch_then (qspecl_then [`bb`] mp_tac o cj 2) >> fs[Abbr `f0`] >>
     disch_then (qx_choose_then `b` strip_assume_tac) >> qexists_tac `b` >> simp[]) >>
  qpat_x_assum `!lbl bb b. _` (qspecl_then [`s.vs_current_bb`, `bb`, `b`] mp_tac) >>
  simp[] >> strip_tac >>
  `lookup_block s.vs_current_bb f0.fn_blocks = SOME bb` by simp[Abbr `f0`] >>
  `ao_place C f0 s0 (ao_value_rel truthy flipped) bb i ((front ++ [m]) ++ post) /\
   MEM i (fn_insts f0) /\ MEM m (fn_insts g)` by
    (fs[get_instruction_def, LIST_REL_EL_EQN, AllCaseEqs(), Abbr `f0`] >>
     conj_tac
     >- (qpat_x_assum `!n. n < LENGTH bb.bb_instructions ==> _ /\ _`
           (qspec_then `s.vs_inst_idx` mp_tac) >> simp[]) >>
     conj_tac
     >- (irule MEM_fn_insts >> qexists_tac `bb` >> simp[] >>
         conj_tac >- (irule lookup_block_MEM >> qexists_tac `s.vs_current_bb` >> simp[]) >>
         qspecl_then [`s.vs_inst_idx`, `bb.bb_instructions`] mp_tac EL_MEM >> simp[])
     >- (irule MEM_fn_insts >> qexists_tac `b` >> simp[MEM_FLAT] >>
         qexists_tac `(front ++ [m]) ++ post` >>
         qspecl_then [`s.vs_inst_idx`, `cs s.vs_current_bb`] mp_tac EL_MEM >>
         simp[])) >>
  `front = [] /\ post = []` by
    (qpat_assum `ao_place _ _ _ _ _ i _` (mp_tac o cj 5 o REWRITE_RULE
       [algebraicOptFoldStepScratchTheory.ao_place_def]) >>
     Cases_on `front` >> Cases_on `post` >> simp[is_terminator_def]) >>
  gvs[algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_def] >>
  `s.vs_labels = t.vs_labels` by
    fs[algebraicOptFoldStepScratchTheory.ao_same_frame_def, state_equiv_def,
       execution_equiv_def, execution_frame_def] >>
  `?w. eval_operand sel s = SOME w` by
    (Cases_on `sel` >> fs[eval_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
     rename1 `lookup_var v s` >>
     `MEM (Var v) i.inst_operands` by simp[] >>
     drule_all ru_frame_var_defined >> strip_tac >>
     simp[lookup_var_def, FLOOKUP_DEF]) >>
  `m.inst_id = i.inst_id` by fs[algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape] >>
  `m = i \/ ?dfg. m = ao_resolve_iszero_inst
       (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) i` by
    (qpat_x_assum `!i j. MEM i _ /\ MEM j _ /\ _ /\ (_ \/ _) ==> _`
       (qspecl_then [`i`, `m`] mp_tac) >> simp[]) >>
  `m.inst_opcode = DJMP` by fs[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields] >>
  qexistsl_tac [`s0`, `truthy`, `flipped`, `g`, `supply`, `m`,
                `get_successors i`, `w`] >>
  fs[EVERY_MEM] >> goal_assum ACCEPT_TAC
QED

(* The premise of ao_pull_matched_block, from the target's step. *)
Theorem ao_pull_djmp_source:
  ^ao_in /\ ^ao_pull_at /\ i'.inst_id = i.inst_id /\
  step_inst fuel C' i' t = OK t' ==>
  ao_djmp_source_steps C i s
Proof
  strip_tac >> strip_tac >> rpt gen_tac >>
  drule_all_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) ao_pull_djmp_image >>
  qpat_x_assum `MEM j [4;15]` kall_tac >>
  `ao_post_flip_cmp_inst m = m` by
    simp[o2AlgebraicAlignmentScratchTheory.ao_post_flip_cmp_inst_operands, is_comparator_def] >>
  `!op. MEM op m.inst_operands ==> eval_operand op s = eval_operand op t` by
    (Cases >> simp[eval_operand_def] >> strip_tac >>
     rename1 `lookup_var v s = lookup_var v t` >> `MEM (Var v) m.inst_operands` by simp[] >>
     `v NOTIN truthy /\ v NOTIN flipped` by
       (qpat_assum `ao_fold_shape _ _ _ _ _ _` (mp_tac o cj 13 o REWRITE_RULE
          [algebraicOptFoldStepScratchTheory.ao_fold_shape_def]) >>
        disch_then (qspecl_then [`m`, `v`] mp_tac) >> simp[algebraicOptDefsTheory.is_truthy_inst_def]) >>
     `MEM v (fn_ir_vars f0)` by
       (qpat_assum `ao_place _ _ _ _ _ _ _` (qspec_then `0` mp_tac o cj 9 o REWRITE_RULE
          [algebraicOptFoldStepScratchTheory.ao_place_def]) >>
        simp[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields] >> disch_then (qspec_then `v` mp_tac) >>
        simp[def_available_at_def, fn_ir_vars_member] >> strip_tac >>
        rename1 `MEM d db.bb_instructions` >> qexistsl_tac [`db`, `d`] >> simp[]) >>
     qpat_x_assum `!x. MEM x (fn_ir_vars f0) ==> _` (qspec_then `v` mp_tac) >>
     simp[algebraicOptFoldStepScratchTheory.ao_value_rel_def,
          algebraicOptRelationProofsTheory.ao_main_lookup_def]) >>
  `?a. m.inst_operands = a :: MAP Label tgts /\ eval_operand a s = SOME w` by
    (Cases_on `m = i` >- simp[] >>
     qpat_x_assum `m = i \/ _` mp_tac >> simp[] >> strip_tac >>
     rename1 `m = ao_resolve_iszero_inst (ao_live_targets dfg _) i` >>
     qabbrev_tac `live = ao_live_targets dfg (ao_compute_fn_iszero_targets f0)` >>
     qexists_tac `ao_resolve_iszero_op live i.inst_opcode sel` >>
     conj_tac >- simp[algebraicOptDefsTheory.ao_resolve_iszero_inst_def, MAP_MAP_o, combinTheory.o_DEF,
                      algebraicOptDefsTheory.ao_resolve_iszero_op_def, ETA_AX, Abbr `live`] >>
     Cases_on `sel` >> fs[eval_operand_def, stackPlanTypesTheory.is_label_operand_def]
     >- simp[algebraicOptDefsTheory.ao_resolve_iszero_op_def, eval_operand_def] >>
     rename1 `lookup_var v s = SOME w` >>
     `wf_function f0 /\ fn_inst_wf f0 /\ wf_ssa f0 /\ all_reachable f0` by
       (rpt conj_tac >> FIRST
          [irule algebraicOptOffsetProofsTheory.ao_offset_function_well_formed,
           irule algebraicOptMainShapeProofsTheory.ao_offset_function_inst_wf,
           irule algebraicOptOffsetProofsTheory.ao_offset_function_ssa,
           irule algebraicOptOffsetProofsTheory.ao_offset_all_reachable] >>
        qexists_tac `fn` >> simp[]) >>
     drule_all ao_frame_source_prefix >> disch_then (qspec_then `0` strip_assume_tac) >>
     qpat_assum `ao_fold_shape _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_fold_shape_def]) >>
     `?z. eval_operand (ao_resolve_iszero_op live i.inst_opcode (Var v)) s = SOME z /\
          (if is_truthy_inst i.inst_opcode then (z = 0w <=> w = 0w) else z = w)` by
       (irule algebraicOptFoldStepScratchTheory.ao_resolve_value >> simp[Abbr `live`] >>
        qexistsl_tac [`bb`, `C`, `dfg`, `f0`, `k`, `n`, `s0`, `v`] >>
        qpat_x_assum `f0 = ao_offset_function fn` SUBST_ALL_TAC >>
        fs[algebraicOptFoldStepScratchTheory.ao_offset_source_prefix] >> first_assum ACCEPT_TAC) >>
     gvs[algebraicOptDefsTheory.is_truthy_inst_def]) >>
  `eval_operand a t = SOME w` by (qpat_x_assum `!op. MEM op m.inst_operands ==> _` (qspec_then `a` mp_tac) >> simp[]) >>
  `step_inst fuel C' m t = OK t'` by fs[] >>
  mp_tac (Q.INST [`inst` |-> `m`, `sel` |-> `a`, `ls` |-> `tgts`, `ctx` |-> `C'`,
                  `s` |-> `t`, `t` |-> `t'`] djmpStepFactsTheory.step_inst_djmp_ok) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `ls` |-> `tgts`, `fuel` |-> `fuel'`,
                  `ctx` |-> `C`, `t` |-> `jump_to l s`] djmpStepFactsTheory.step_inst_djmp_ok) >>
  simp[] >> strip_tac >> simp[]
QED

Triviality ao_pull_source_jump:
  is_terminator i.inst_opcode /\ inst_wf i /\ o2_label_positions_ok i /\
  MEM l (get_successors i) /\ ao_djmp_source_steps C i s /\
  (!v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars) ==>
  step_inst fuel C i s <> Error err
Proof
  strip_tac >> Cases_on `i.inst_opcode = DJMP` >- simp[] >>
  `label_positions_ok i` by
    (drule_all_then (mp_tac o REWRITE_RULE [cfgNormSupplySimTheory.terminator_labels_ok_def])
       o1ContractCfgNormTheory.o2_label_positions_ok_terminator_labels_ok >> simp[]) >>
  `i.inst_opcode = JMP \/ i.inst_opcode = JNZ` by
    (qpat_assum `MEM l (get_successors i)`
       (strip_assume_tac o REWRITE_RULE [simplifyCfgStructTheory.get_successors_mem_label]) >>
     drule_then strip_assume_tac terminator_opcode_cases >>
     fs[label_positions_ok_def, EVERY_MEM,
        stackPlanTypesTheory.is_label_operand_def] >>
     qpat_assum `!op. MEM op i.inst_operands ==> ~is_label_operand op`
       (qspec_then `Label l` mp_tac) >> simp[stackPlanTypesTheory.is_label_operand_def]) >>
  irule requestCutPrimitiveReadyTheory.cover_noninvoke_noerror >>
  simp[] >> gen_tac >> strip_tac >>
  Cases_on `op` >> fs[eval_operand_def, lookup_var_def, FLOOKUP_DEF,
                      stackPlanTypesTheory.is_label_operand_def] >>
  first_x_assum drule >> simp[]
QED

Triviality ao_pull_aligned_jump:
  ao_place C f0 s0 R bb (ao_handle_offset_inst i) [m] /\
  lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (ao_handle_offset_inst i) /\
  ao_source_prefix C f0 s0 n k F s /\ ao_same_frame s t /\
  (!x. MEM x (fn_ir_vars f0) ==> R x (lookup_var x s) (lookup_var x t)) /\
  i' = ao_post_flip_cmp_inst m /\ is_terminator i'.inst_opcode /\
  step_inst fuel C' i' t = OK t' /\ ~t'.vs_halted /\
  inst_wf i /\ o2_label_positions_ok i /\ ao_djmp_source_steps C i s /\
  (!v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars) ==>
  is_terminator i.inst_opcode /\
  ?s'. step_inst k C i s = OK s' /\ ~s'.vs_halted /\
       ao_source_prefix C f0 s0 n k T s' /\ ao_same_frame s' t' /\
       (!x. MEM x (fn_ir_vars f0) ==> R x (lookup_var x s') (lookup_var x t'))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `is_terminator m.inst_opcode /\ is_terminator i.inst_opcode /\
   get_successors m = get_successors i` by
    (qpat_x_assum `i' = ao_post_flip_cmp_inst m` SUBST_ALL_TAC >>
     fs[algebraicOptFoldStepScratchTheory.ao_place_def,
       algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape,
        algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >>
     first_x_assum irule >> first_assum ACCEPT_TAC) >>
  `i'.inst_opcode <> INVOKE /\ m.inst_opcode <> INVOKE` by
    (rpt conj_tac >> CCONTR_TAC >> fs[is_terminator_def]) >>
  qpat_x_assum `i' = ao_post_flip_cmp_inst m` SUBST_ALL_TAC >>
  `step_inst_base m t = OK t'` by
    fs[step_inst_non_invoke, algebraicOptComposeProofsTheory.ao_post_flip_cmp_base] >>
  `MEM t'.vs_current_bb (get_successors m)` by
    (irule venomExecProofsTheory.step_inst_base_term_succs >>
     simp[] >> qexists_tac `t` >> simp[]) >>
  `!e. step_inst k C (ao_handle_offset_inst i) s <> Error e` by
    (simp[algebraicOptOffsetProofsTheory.ao_offset_step] >> gen_tac >>
     irule ao_pull_source_jump >> simp[] >> qexists_tac `t'.vs_current_bb` >>
     qpat_assum `get_successors m = get_successors i` (fn succ_eq =>
       qpat_assum `MEM t'.vs_current_bb (get_successors m)`
         (ACCEPT_TAC o PURE_REWRITE_RULE [succ_eq]))) >>
  `step_inst k C m t = OK t'` by fs[step_inst_non_invoke] >>
  `lift_result (\u v. ao_same_frame u v /\
      !x. MEM x (ao_handle_offset_inst i).inst_outputs ==> R x (lookup_var x u) (lookup_var x v))
     (execution_equiv UNIV) (execution_equiv UNIV)
     (step_inst k C (ao_handle_offset_inst i) s) (ao_cmp_exec_chunk k C [m] t)` by
    (qpat_assum `ao_place _ _ _ _ _ _ _`
       (mp_tac o last o CONJUNCTS o PURE_REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_def]) >>
     disch_then (qspecl_then [`n`, `k`, `s`, `t`] mp_tac) >> simp[]) >>
  qpat_assum `step_inst k C m t = OK t'` (fn jump_eq =>
    qpat_x_assum `lift_result _ _ _ _ _`
      (assume_tac o PURE_REWRITE_RULE
        [algebraicOptOffsetProofsTheory.ao_offset_step,
         algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_single, jump_eq])) >>
  Cases_on `step_inst k C i s` >> fs[lift_result_def] >>
  rename1 `step_inst k C i s = OK s'` >>
  `ao_same_frame s' t' /\ ~s'.vs_halted` by
    fs[algebraicOptFoldStepScratchTheory.ao_same_frame_def, state_equiv_def,
       execution_equiv_def, execution_frame_def] >>
  simp[] >> rpt conj_tac
  >- (match_mp_tac (Q.SPECL [`C`, `f0`, `s0`, `n`, `k`, `s`, `bb`,
        `ao_handle_offset_inst i`, `s'`] (cj 4 algebraicOptReachabilityProofsTheory.ao_source_prefix_rules)) >>
      simp[algebraicOptOffsetProofsTheory.ao_offset_step,
           algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape]) >>
  gen_tac >> disch_tac >>
  `!v. lookup_var v s' = lookup_var v s` by
    (mp_tac (Q.SPECL [`k`, `C`, `i`, `s`, `s'`] venomExecProofsTheory.step_terminator_preserves_vars) >>
     simp[]) >>
  `!v. lookup_var v t' = lookup_var v t` by
    (mp_tac (Q.SPECL [`k`, `C`, `m`, `t`, `t'`] venomExecProofsTheory.step_terminator_preserves_vars) >>
     simp[]) >>
  simp[]
QED

Triviality ao_pull_block_jump:
  ^ao_in /\ ^ao_pull_at /\
  is_terminator i'.inst_opcode /\ step_inst fuel C' i' t = OK t' /\
  ~t'.vs_halted /\ ao_djmp_source_steps C i s /\
  o1ContractSimplifyCfgSrcFrame$scfg_root_history C stk rs fn s0 /\ frame_reach C fn s0 i s /\
  ao_fn_image C fn s0 fn' truthy flipped g supply cs /\
  lookup_block s.vs_current_bb (ao_offset_function fn).fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (ao_handle_offset_inst i) /\
  EL s.vs_inst_idx (cs s.vs_current_bb) = front ++ m::post /\
  i' = ao_post_flip_cmp_inst m /\ ao_same_frame s t0 /\
  (!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==>
    ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t0)) /\
  ao_cmp_exec_chunk k C front t0 = OK t ==>
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ all_reachable fn /\
  is_terminator i.inst_opcode /\
  fn_entry_state fn s0 /\
  ?n fuel0 s'.
    step_inst fuel0 C i s = OK s' /\ ~s'.vs_halted /\ 1 <= fuel0 /\
    ao_source_prefix C (ao_offset_function fn) s0 n fuel0 T s' /\
    ao_same_frame s' t' /\
    (!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==>
      ao_value_rel truthy flipped x (lookup_var x s') (lookup_var x t'))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `f0 = ao_offset_function fn` >>
  qabbrev_tac `c = front ++ m::post` >>
  `(?b. lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
        b.bb_instructions = FLAT (cs s.vs_current_bb)) /\
    ao_place C f0 s0 (ao_value_rel truthy flipped) bb (ao_handle_offset_inst i) c` by
    (mp_tac (BETA_RULE (Q.INST [`lbl` |-> `s.vs_current_bb`,
       `idx` |-> `s.vs_inst_idx`, `c` |-> `c`, `fn` |-> `fn`, `i` |-> `i`,
       `s0` |-> `s0`, `truthy` |-> `truthy`, `flipped` |-> `flipped`,
       `g` |-> `g`, `supply` |-> `supply`, `cs` |-> `cs`, `bb` |-> `bb`, `fn'` |-> `fn'`]
       ao_pull_current_chunk)) >>
     impl_tac >-
       (qpat_assum `Abbrev (f0 = _)`
          (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `c`])) >>
     simp[Abbr `f0`]) >>
  `is_terminator m.inst_opcode` by
    (qpat_assum `i' = ao_post_flip_cmp_inst m` SUBST_ALL_TAC >>
     fs[algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape]) >>
  `front = [] /\ post = []` by
    (qpat_assum `ao_place C f0 _ _ _ _ _`
       (fn place => let
          val facts = PURE_REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_def] place
        in mp_tac (cj 5 facts) >> mp_tac (cj 4 facts) end) >>
     Cases_on `front` >> simp[Abbr `c`, EVERY_MEM]) >>
  `c = [m] /\ t = t0` by fs[Abbr `c`, algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_def] >>
  `MEM fn C.ctx_functions /\ active_inst fn i s` by
    (drule frame_reachable_while_unrestricted >> strip_tac >>
     drule frame_reachable_functions_member >> strip_tac >>
     drule o1LowerDloadGhostTheory.frame_reachable_active_inst >> simp[]) >>
  `o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row_djmp_inv j fn` by
    (qpat_assum `o1_ctx_shape_at ShapeO2 C`
       (mp_tac o Q.SPEC `fn` o cj 3 o PURE_REWRITE_RULE [o1_ctx_shape_at_def, EVERY_MEM]) >>
     qpat_assum `EVERY (o2_fn_row_djmp_inv j) C.ctx_functions`
       (mp_tac o Q.SPEC `fn` o PURE_REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ all_reachable fn /\
   EVERY o2_label_positions_ok (fn_insts fn)` by
    (qpat_x_assum `MEM j [4;15]`
       (strip_assume_tac o SIMP_RULE bool_ss [MEM]) >>
     drule o1_fn_shape_at_o2_label_positions_ok >>
     qpat_assum `o1_fn_shape_at ShapeO2 C fn`
       (mp_tac o PURE_REWRITE_RULE [o1_fn_shape_at_def]) >>
     qpat_assum `o2_fn_row_djmp_inv j fn`
       (mp_tac o PURE_REWRITE_RULE [o2_fn_row_djmp_inv_def, o2_fn_row_def]) >> simp[]) >>
  `MEM i (fn_insts fn)` by (drule active_inst_mem_fn_insts >> simp[]) >>
  `is_terminator i.inst_opcode /\ inst_wf i /\ o2_label_positions_ok i` by
    (conj_tac >-
       (qpat_assum `ao_place C f0 _ _ _ _ _`
          (mp_tac o cj 4 o PURE_REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_def]) >>
        simp[algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape]) >>
     drule venomFnInstsProofsTheory.fn_insts_mem_block >> strip_tac >>
     qpat_assum `fn_inst_wf fn` (mp_tac o PURE_REWRITE_RULE [fn_inst_wf_def]) >>
     qpat_assum `EVERY o2_label_positions_ok (fn_insts fn)`
       (mp_tac o Q.SPEC `i` o PURE_REWRITE_RULE [EVERY_MEM]) >>
     simp[] >> metis_tac[]) >>
  `fn_entry_state fn s0` by
    (qpat_assum `scfg_root_history C stk rs fn s0`
       (mp_tac o MATCH_MP o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_entry) >> simp[]) >>
  `!v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars` by
    (gen_tac >> disch_tac >>
     mp_tac (Q.INST [`ctx` |-> `C`, `inst` |-> `i`, `st` |-> `s`]
       o1ContractSueTheory.sue_frame_reach_operand_defined) >>
     simp[is_terminator_not_phi]) >>
  drule_all ao_frame_source_prefix >> disch_then (qspec_then `1` mp_tac) >>
  disch_then (qx_choosel_then [`n`, `fuel0`] strip_assume_tac) >>
  `ao_source_prefix C f0 s0 n fuel0 F s` by
    simp[Abbr `f0`, algebraicOptFoldStepScratchTheory.ao_offset_source_prefix] >>
  mp_tac (Q.INST [`k` |-> `fuel0`, `R` |-> `ao_value_rel truthy flipped`]
      ao_pull_aligned_jump) >>
  impl_tac >- (qpat_assum `c = [m]` (SUBST1_TAC o SYM) >> simp[Abbr `f0`]) >>
  disch_then strip_assume_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`n`, `fuel0`, `s'`] >> simp[Abbr `f0`]
QED

Triviality ao_pull_post_flip_phis:
  !insts. eval_phis t (MAP ao_post_flip_cmp_inst insts) = eval_phis t insts /\
          phi_prefix_length (MAP ao_post_flip_cmp_inst insts) = phi_prefix_length insts
Proof
  Induct >> simp[eval_phis_def, phi_prefix_length_def,
    algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape,
    algebraicOptEntryScratchTheory.ao_post_flip_event_opcodes]
QED

Triviality ao_pull_enter_aligned:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ all_reachable fn /\
  ao_fn_image C fn s0 fn' truthy flipped g supply cs /\
  ao_source_prefix C (ao_offset_function fn) s0 n (SUC k) T s' /\
  ao_same_frame s' t' /\
  (!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==>
    ao_value_rel truthy flipped x (lookup_var x s') (lookup_var x t')) /\
  fn_entry_state fn s0 /\ frame_reach C fn s0 i s /\
  is_terminator i.inst_opcode /\ step_inst (SUC k) C i s = OK s' /\
  ~s'.vs_halted /\ enters_block fn' t' t1 ==>
  ALL_DISTINCT (fn_labels fn') /\
  ?b0 b bs p q.
    lookup_block s'.vs_current_bb fn.fn_blocks = SOME bs /\
    lookup_block s'.vs_current_bb (ao_offset_function fn).fn_blocks = SOME b0 /\
    lookup_block s'.vs_current_bb g.fn_blocks = SOME b /\
    b0.bb_instructions = MAP ao_handle_offset_inst bs.bb_instructions /\
    b.bb_instructions = FLAT (cs s'.vs_current_bb) /\
    lookup_block t1.vs_current_bb fn'.fn_blocks =
      SOME (b with bb_instructions := MAP ao_post_flip_cmp_inst b.bb_instructions) /\
    eval_phis s' bs.bb_instructions = OK p /\
    t1 = q with vs_inst_idx := phi_prefix_length bs.bb_instructions /\
    ao_same_frame p q /\
    (!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==>
      ao_value_rel truthy flipped x (lookup_var x p) (lookup_var x q))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `f0 = ao_offset_function fn` >>
  `wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0` by
    (rpt conj_tac >> simp[Abbr `f0`] >>
     metis_tac[algebraicOptOffsetProofsTheory.ao_offset_function_well_formed,
               algebraicOptOffsetProofsTheory.ao_offset_function_ssa,
               algebraicOptMainShapeProofsTheory.ao_offset_function_inst_wf,
               algebraicOptOffsetProofsTheory.ao_offset_all_reachable]) >>
  `s'.vs_current_bb = t'.vs_current_bb` by
    (qpat_assum `ao_same_frame s' t'`
       (mp_tac o cj 2 o PURE_REWRITE_RULE
          [algebraicOptFoldStepScratchTheory.ao_same_frame_def, state_equiv_def]) >> simp[]) >>
  qpat_x_assum `enters_block fn' t' t1`
    (strip_assume_tac o PURE_REWRITE_RULE [enters_block_def]) >>
  rename1 `lookup_block t'.vs_current_bb fn'.fn_blocks = SOME bt` >>
  `?b. lookup_block s'.vs_current_bb g.fn_blocks = SOME b /\
       bt = b with bb_instructions := MAP ao_post_flip_cmp_inst b.bb_instructions` by
    (qpat_x_assum `lookup_block _ fn'.fn_blocks = SOME bt` mp_tac >>
     Cases_on `lookup_block t'.vs_current_bb g.fn_blocks` >>
     simp[algebraicOptDefsTheory.ao_post_flip_cmp_function_def,
          passSimulationPropsTheory.lookup_block_map]) >>
  `?b0. lookup_block s'.vs_current_bb f0.fn_blocks = SOME b0` by
    (mp_tac (Q.SPECL [`f0.fn_blocks`, `g.fn_blocks`,
       `\(b0:basic_block) (b:basic_block). b.bb_label = b0.bb_label`, `s'.vs_current_bb`]
       branchOptCheckProofsTheory.lookup_block_LIST_REL) >>
     impl_tac >-
       (qpat_assum `ao_place_inv C f0 s0 truthy flipped [] g supply`
          (strip_assume_tac o PURE_REWRITE_RULE
            [algebraicOptFoldStepScratchTheory.ao_place_inv_def,
             algebraicOptFoldStepScratchTheory.ao_fold_shape_def]) >> simp[]) >>
     Cases_on `lookup_block s'.vs_current_bb f0.fn_blocks` >> simp[]) >>
  `?bs. lookup_block s'.vs_current_bb fn.fn_blocks = SOME bs /\
        b0 = bs with bb_instructions := MAP ao_handle_offset_inst bs.bb_instructions` by
    (qpat_x_assum `lookup_block _ f0.fn_blocks = SOME b0` mp_tac >>
     Cases_on `lookup_block t'.vs_current_bb fn.fn_blocks` >>
     simp[Abbr `f0`, passSimulationPropsTheory.lookup_block_map]) >>
  mp_tac (Q.INST [`f` |-> `fn`, `fuel` |-> `SUC k`, `bb` |-> `bs`]
    ao_source_phis_defined) >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `p` assume_tac) >>
  `eval_phis s' b0.bb_instructions = OK p` by
    simp[algebraicOptOffsetProofsTheory.ao_offset_eval_phis] >>
  mp_tac (SIMP_RULE (srw_ss()) [] (Q.INST [`ctx` |-> `C`, `s` |-> `s'`,
      `t` |-> `t'`, `rest` |-> `[]`] algebraicOptFoldStepScratchTheory.ao_place_inv_block_step)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?q. eval_phis t' b.bb_instructions = OK q /\ ao_same_frame p q /\
       (!x. MEM x (fn_ir_vars f0) ==>
         ao_value_rel truthy flipped x (lookup_var x p) (lookup_var x q))` by
    (qpat_assum `!p. eval_phis s' b0.bb_instructions = OK p ==> _`
       (qspec_then `p` mp_tac) >> simp[]) >>
  conj_tac
  >- (`wf_function g` by
        (drule_all algebraicOptFoldStepScratchTheory.ao_place_inv_wf >> simp[]) >>
      fs[fn_labels_def, wf_function_def, algebraicOptDefsTheory.ao_post_flip_cmp_function_def, MAP_MAP_o, combinTheory.o_DEF]) >>
  qexistsl_tac [`b0`, `b`, `bs`, `p`, `q`] >>
  drule venomExecProofsTheory.eval_phis_preserves_current_bb >>
  fs[ao_pull_post_flip_phis, algebraicOptOffsetProofsTheory.ao_offset_phi_prefix,
     algebraicOptDefsTheory.ao_post_flip_cmp_function_def, passSimulationPropsTheory.lookup_block_map] >>
  disch_tac >> qexists_tac `b` >> simp[] >>
  qpat_assum `s'.vs_current_bb = t'.vs_current_bb` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC
QED

Triviality ao_pull_phi_chunk_cursor:
  !xs cs. LIST_REL (\i c.
    i.inst_opcode = PHI ==> LENGTH c = 1) xs cs ==>
    LENGTH (FLAT (TAKE (phi_prefix_length xs) cs)) = phi_prefix_length xs
Proof
  Induct >> simp[LIST_REL_CONS1, phi_prefix_length_def] >>
  rpt strip_tac >> Cases_on `h.inst_opcode = PHI` >> fs[LENGTH_APPEND]
QED

Triviality ao_pull_block_cursor:
  LIST_REL (\i c. ao_place C f0 s0 R b0 i c /\ (LAST c).inst_id = i.inst_id)
    b0.bb_instructions next_chunks /\
  b0.bb_instructions = MAP ao_handle_offset_inst bs.bb_instructions /\
  bb_well_formed bs /\ idx = phi_prefix_length bs.bb_instructions /\
  bt.bb_instructions = MAP ao_post_flip_cmp_inst (FLAT next_chunks) /\
  get_instruction bt idx = SOME j' ==>
  idx < LENGTH bs.bb_instructions /\
  LENGTH (FLAT (TAKE idx next_chunks)) = idx /\
  ?m rest. EL idx next_chunks = m::rest /\ j' = ao_post_flip_cmp_inst m
Proof
  strip_tac >>
  `LENGTH (FLAT (TAKE idx next_chunks)) = idx` by
    (qsuff_tac `LIST_REL (\i c. i.inst_opcode = PHI ==> LENGTH c = 1) b0.bb_instructions next_chunks`
     >- (strip_tac >> drule ao_pull_phi_chunk_cursor >>
         simp[algebraicOptOffsetProofsTheory.ao_offset_phi_prefix]) >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[algebraicOptFoldStepScratchTheory.ao_place_def]) >>
  `idx < LENGTH bs.bb_instructions /\ idx < LENGTH next_chunks` by
    (qpat_assum `LIST_REL _ b0.bb_instructions next_chunks`
       (SUBST1_TAC o SYM o cj 1 o PURE_REWRITE_RULE [LIST_REL_EL_EQN]) >>
     simp[venomExecProofsTheory.phi_prefix_length_lt_wf]) >>
  `?m rest. EL idx next_chunks = m::rest` by
    (Cases_on `EL idx next_chunks` >> simp[] >>
     qpat_assum `LIST_REL _ b0.bb_instructions next_chunks`
       (mp_tac o Q.SPEC `idx` o cj 2 o PURE_REWRITE_RULE [LIST_REL_EL_EQN]) >>
     simp[algebraicOptFoldStepScratchTheory.ao_place_def]) >>
  `FLAT next_chunks = FLAT (TAKE idx next_chunks) ++ m::(rest ++ FLAT (DROP (SUC idx) next_chunks))` by
    (mp_tac (Q.ISPECL [`idx : num`, `next_chunks : instruction list list`] TAKE_DROP_SUC) >>
     impl_tac >- simp[] >>
     disch_then (mp_tac o AP_TERM ``FLAT : instruction list list -> instruction list`` o SYM) >>
     simp[FLAT_APPEND, APPEND_ASSOC]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`m`, `rest`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `idx = phi_prefix_length bs.bb_instructions` (K ALL_TAC) >>
  qpat_x_assum `LENGTH (FLAT (TAKE idx next_chunks)) = idx` (assume_tac o SYM) >>
  qpat_x_assum `get_instruction bt idx = SOME j'` mp_tac >>
  simp[get_instruction_def, AllCaseEqs(), MAP_APPEND, rich_listTheory.EL_LENGTH_APPEND_rwt]
QED

Triviality ao_pull_phi_read_ghosts:
  keep2_ghosts fn fn' G tn G' tn' /\
  (!v. MEM (Var v) h.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) ==>
  phi_prov prev G h = phi_prov prev G' h /\ phi_taint prev tn h = phi_taint prev tn' h
Proof
  strip_tac >> Cases_on `prev` >> simp[phi_prov_def, phi_taint_def] >>
  rename1 `resolve_phi pred h.inst_operands` >>
  Cases_on `resolve_phi pred h.inst_operands` >> simp[] >>
  drule resolve_phi_MEM_el >> strip_tac >>
  rename1 `MEM op h.inst_operands` >>
  Cases_on `op` >> fs[op_prov_def, op_taint_def, o2RunKeepBoundaryTheory.keep2_ghosts_def]
QED

Triviality ao_pull_block_phi_ghosts:
  !xs cs.
    keep2_ghosts fn fn' G tn G' tn' /\
    LIST_REL (\i c.
      c <> [] /\ EVERY (\j. j.inst_opcode = PHI <=> i.inst_opcode = PHI) c /\
      (i.inst_opcode = PHI ==>
        ?j. c = [j] /\ j.inst_outputs = i.inst_outputs /\
            (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
            phi_prov prev G i = phi_prov prev G' j /\
            phi_taint prev tn i = phi_taint prev tn' j)) xs cs ==>
    keep2_ghosts fn fn' (phis_prov prev G xs) (tn with t_var := phis_taint prev tn xs)
      (phis_prov prev G' (FLAT cs)) (tn' with t_var := phis_taint prev tn' (FLAT cs))
Proof
  Induct >> simp[LIST_REL_CONS1, phis_prov_def, phis_taint_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (qpat_assum `h.inst_opcode = PHI ==> _` (drule_then strip_assume_tac) >>
      `j.inst_opcode = PHI` by fs[] >>
      qpat_assum `!ys. keep2_ghosts _ _ _ _ _ _ /\ _ ==> _` (qspec_then `t'` mp_tac) >>
      impl_tac >- simp[] >> disch_then assume_tac >>
      fs[phis_prov_def, phis_taint_def, o2RunKeepBoundaryTheory.keep2_ghosts_def,
         FLOOKUP_set_prov, o2Keep2StepTheory.FLOOKUP_set_var_taint, op_taint_def, var_taint_def] >>
      rpt conj_tac >> gen_tac >>
      qpat_assum `!v. MEM v h.inst_outputs ==> _` (qspec_then `v` mp_tac) >>
      Cases_on `MEM v h.inst_outputs` >> simp[]) >>
  rename1 `EVERY _ c` >>
  Cases_on `c` >> fs[phis_prov_def, phis_taint_def]
QED

Theorem ao_pull_matched_block_entry_ghosts[local]:
  ^ao_in /\ ^ao_pull_at /\ i'.inst_id = i.inst_id /\
  is_terminator i'.inst_opcode /\ step_inst fuel C' i' t = OK t' /\
  ~t'.vs_halted /\ enters_block fn' t' t1 /\ active_inst fn' j' t1 /\
  ao_djmp_source_steps C i s /\ step_inst fuel0 C i s = OK s' ==>
  keep2_ghosts fn fn' (entry_prov fn s' G) (entry_taint_vars fn s' tn)
    (entry_prov fn' t' G') (entry_taint_vars fn' t' tn')
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_pull_pair_def]) >>
  mp_tac (SIMP_RULE (srw_ss()) [] ao_pull_block_jump) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[MEM])) >>
  disch_then (fn th => map_every assume_tac (butlast (CONJUNCTS th)) >>
    qx_choosel_then [`n`, `k1`, `u`] strip_assume_tac (last (CONJUNCTS th))) >>
  `u = s'` by
    (`i.inst_opcode <> INVOKE` by (irule venomExecProofsTheory.is_terminator_not_invoke >> simp[]) >>
     fs[step_inst_non_invoke]) >>
  qpat_assum `u = s'` SUBST_ALL_TAC >> Cases_on `k1` >- fs[] >> rename1 `1 <= SUC k1` >>
  drule_all_then strip_assume_tac
    (SIMP_RULE (srw_ss()) [] (Q.INST [`k` |-> `k1`] ao_pull_enter_aligned)) >>
  `s'.vs_current_bb = t'.vs_current_bb /\ s'.vs_prev_bb = t'.vs_prev_bb` by
    fs[algebraicOptFoldStepScratchTheory.ao_same_frame_def, state_equiv_def] >>
  qabbrev_tac `bt = b with bb_instructions := MAP ao_post_flip_cmp_inst b.bb_instructions` >>
  `lookup_block t'.vs_current_bb fn'.fn_blocks = SOME bt` by
    (simp[algebraicOptDefsTheory.ao_post_flip_cmp_function_def, passSimulationPropsTheory.lookup_block_map,
          Abbr `bt`] >> fs[]) >>
  `MEM bs fn.fn_blocks /\ MEM bt fn'.fn_blocks /\ MEM b g.fn_blocks` by
    rpt (conj_tac ORELSE (irule venomExecProofsTheory.lookup_block_MEM >> goal_assum drule)) >>
  `ssa_form fn /\ fn_phi_operand_defs_assign_or_phi fn` by
    (fs[wf_ssa_def] >>
     drule_then assume_tac frame_reachable_while_unrestricted >>
     drule_then assume_tac frame_reachable_functions_member >>
     qpat_assum `EVERY (o2_fn_row_djmp_inv j) C.ctx_functions`
       (mp_tac o Q.SPEC `fn` o PURE_REWRITE_RULE [EVERY_MEM]) >>
     fs[o2_fn_row_djmp_inv_def, o2_fn_row_def, MEM]) >>
  `keep2_ghosts fn fn' G tn G' tn'` by fs[o2RunKeepBoundaryTheory.keep2_ghosts_def, op_taint_def] >>
  qabbrev_tac `cs1 = cs t'.vs_current_bb` >>
  simp[entry_prov_def, entry_taint_vars_def, Abbr `bt`] >>
  simp[MAP_FLAT] >> irule ao_pull_block_phi_ghosts >> simp[LIST_REL_MAP2] >>
  `LIST_REL (\h c. ao_place C (ao_offset_function fn) s0 (ao_value_rel truthy flipped)
                      b0 (ao_handle_offset_inst h) c /\ (LAST c).inst_id = h.inst_id)
      bs.bb_instructions cs1` by
    (first_x_assum (drule_all_then strip_assume_tac) >>
     qpat_x_assum `LIST_REL _ b0.bb_instructions (cs _)` mp_tac >>
     simp[Abbr `cs1`, LIST_REL_MAP1, combinTheory.o_DEF, algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape]) >>
  conj_tac >| [ALL_TAC, fs[]] >>
  TRY (qpat_assum `fn' = ao_post_flip_cmp_function g`
    (fn eq => qpat_assum `keep2_ghosts fn fn' G tn G' tn'`
      (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
  qpat_assum `LIST_REL _ bs.bb_instructions cs1`
    (strip_assume_tac o PURE_REWRITE_RULE [LIST_REL_EL_EQN]) >>
  simp[LIST_REL_EL_EQN] >> gen_tac >> disch_tac >>
  rename1 `ix < LENGTH cs1` >>
  `ix < LENGTH bs.bb_instructions` by simp[] >>
  qpat_assum `!n. n < LENGTH bs.bb_instructions ==> _`
    (drule_then (strip_assume_tac o BETA_RULE)) >>
  qabbrev_tac `h = EL ix bs.bb_instructions` >> qabbrev_tac `c = EL ix cs1` >>
  `MEM h bs.bb_instructions /\ MEM c cs1` by
    (simp[Abbr `h`, Abbr `c`, MEM_EL] >> metis_tac[]) >>
  `c <> [] /\ EVERY (\j. j.inst_opcode = PHI <=> h.inst_opcode = PHI) c /\
   (h.inst_opcode = PHI ==> LENGTH c = 1)` by
    (qpat_assum `ao_place _ _ _ _ _ (ao_handle_offset_inst h) c`
       (fn th => let val facts = PURE_REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_def] th
                 in map_every mp_tac [cj 2 facts, cj 3 facts, cj 6 facts] end) >>
     Cases_on `c` >> simp[algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape]) >>
  conj_tac >- simp[] >>
  conj_tac >-
    fs[EVERY_MEM, MEM_MAP, PULL_EXISTS, algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape] >>
  strip_tac >> Cases_on `c` >> fs[] >> rename1 `MEM [j0] cs1` >>
  `ao_handle_offset_inst h = h` by simp[algebraicOptOffsetProofsTheory.ao_offset_phi] >>
  `MEM h (fn_insts fn)` by
    (irule venomFnInstsProofsTheory.MEM_fn_insts >> qexists_tac `bs` >> simp[]) >>
  `MEM h (fn_insts (ao_offset_function fn))` by
    (simp[fn_insts_def, algebraicOptMainShapeProofsTheory.ao_offset_blocks_insts, MEM_MAP] >>
     qexists_tac `h` >> fs[fn_insts_def]) >>
  `MEM j0 b.bb_instructions` by
    (simp[MEM_FLAT] >> qexists_tac `[j0]` >> fs[Abbr `cs1`]) >>
  `MEM j0 (fn_insts g)` by
    (irule venomFnInstsProofsTheory.MEM_fn_insts >> qexists_tac `b` >> simp[]) >>
  `MEM j0 (fn_insts fn')` by
    (simp[algebraicOptSsaCmpProofsTheory.ao_post_cmp_function_insts, MEM_MAP] >>
     qexists_tac `j0` >> simp[algebraicOptEntryScratchTheory.ao_post_flip_event_opcodes]) >>
  `j0 = h` by
    (first_x_assum (qspecl_then [`h`, `j0`] mp_tac) >> simp[] >>
     disch_then (DISJ_CASES_THEN2 ACCEPT_TAC (qx_choose_then `dfg` assume_tac)) >>
     qabbrev_tac `live = ao_live_targets dfg (ao_compute_fn_iszero_targets (ao_offset_function fn))` >>
     `set live SUBSET set (ao_compute_fn_iszero_targets fn)` by
       simp[Abbr `live`, algebraicOptDefsTheory.ao_compute_fn_iszero_targets_def, fn_insts_def,
            algebraicOptMainShapeProofsTheory.ao_offset_blocks_insts,
            algebraicOptChainProofsTheory.ao_compute_iszero_targets_offset,
            algebraicOptChainProofsTheory.ao_live_targets_subset] >>
     `MAP (ao_resolve_iszero_op live PHI) h.inst_operands = MAP I h.inst_operands` by
       (PURE_REWRITE_TAC [MAP_EQ_f, combinTheory.I_THM] >> rpt strip_tac >>
        rename1 `MEM op h.inst_operands` >>
        Cases_on `ao_resolve_iszero_op live PHI op = op` >> simp[] >>
        `~MEM PHI [JNZ; ASSERT; ASSERT_UNREACHABLE]` by simp[] >>
        drule_all_then strip_assume_tac ao_pull_resolved_read_origins >>
        qpat_assum `fn_phi_operand_defs_assign_or_phi fn`
          (mp_tac o Q.SPECL [`h`, `x`, `dx`] o
             PURE_REWRITE_RULE [firstRepeatPhiTheory.fn_phi_operand_defs_assign_or_phi_def]) >>
        fs[]) >>
     fs[algebraicOptDefsTheory.ao_resolve_iszero_inst_def, combinTheory.I_THM]) >>
  qpat_assum `j0 = h` SUBST_ALL_TAC >>
  qpat_assum `fn' = ao_post_flip_cmp_function g` (fn eq => PURE_REWRITE_TAC [SYM eq]) >>
  simp[algebraicOptEntryScratchTheory.ao_post_flip_event_opcodes] >>
  (conj_tac >-
    (rpt gen_tac >> disch_tac >> simp[irSupplyTheory.fn_ir_vars_member] >>
      conj_tac >- (qexistsl_tac [`bs`, `h`] >> simp[]) >>
      qexistsl_tac [`b with bb_instructions := MAP ao_post_flip_cmp_inst b.bb_instructions`, `h`] >>
      simp[MEM_MAP] >> conj_tac >-
        (simp[algebraicOptDefsTheory.ao_post_flip_cmp_function_def, MEM_MAP] >> qexists_tac `b` >> fs[]) >>
      qexists_tac `h` >> simp[algebraicOptEntryScratchTheory.ao_post_flip_event_opcodes, MEM_FLAT] >>
      qexists_tac `[h]` >> simp[])) >>
  `!v. MEM (Var v) h.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')` by
    (rpt strip_tac >> irule lowerDloadPtrStaticTheory.fn_ir_vars_operand >> qexists_tac `h` >> simp[]) >>
  mp_tac (Q.INST [`prev` |-> `t'.vs_prev_bb`, `h` |-> `h`] ao_pull_phi_read_ghosts) >>
  simp[]
QED

Theorem ao_pull_matched_block:
  ^ao_in /\ ^ao_pull_at /\ i'.inst_id = i.inst_id /\
  is_terminator i'.inst_opcode /\ step_inst fuel C' i' t = OK t' /\
  ~t'.vs_halted /\ enters_block fn' t' t1 /\ active_inst fn' j' t1 /\
  ao_djmp_source_steps C i s ==>
  is_terminator i.inst_opcode /\
  ?fuel0 s' s1 i1.
    step_inst fuel0 C i s = OK s' /\ ~s'.vs_halted /\
    enters_block fn s' s1 /\ active_inst fn i1 s1 /\
    keep2_ghosts fn fn' (entry_prov fn s' G) (entry_taint_vars fn s' tn)
      (entry_prov fn' t' G') (entry_taint_vars fn' t' tn') /\
    (keep2_ghosts fn fn' (entry_prov fn s' G) (entry_taint_vars fn s' tn)
       (entry_prov fn' t' G') (entry_taint_vars fn' t' tn') ==>
     ao_pull_pair C C'
       stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn) fn i1 s1
       stk' PG' (entry_prov fn' t' G') (entry_taint_vars fn' t' tn') fn' j' t1)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_pull_pair_def]) >>
  mp_tac (SIMP_RULE (srw_ss()) [] ao_pull_block_jump) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[MEM])) >>
  disch_then strip_assume_tac >>
  Cases_on `fuel0` >- fs[] >> rename1 `1 <= SUC fuel0` >>
  drule_all_then strip_assume_tac
    (SIMP_RULE (srw_ss()) [] (Q.INST [`k` |-> `fuel0`] ao_pull_enter_aligned)) >>
  qabbrev_tac `idx = phi_prefix_length bs.bb_instructions` >>
  qabbrev_tac `s1 = p with vs_inst_idx := idx` >>
  qabbrev_tac `next_chunks = cs s'.vs_current_bb` >>
  `LIST_REL (\i c. ao_place C (ao_offset_function fn) s0
    (ao_value_rel truthy flipped) b0 i c /\ (LAST c).inst_id = i.inst_id)
    b0.bb_instructions next_chunks` by
    (simp[Abbr `next_chunks`] >> first_x_assum (drule_all_then strip_assume_tac) >> simp[]) >>
  `MEM bs fn.fn_blocks` by
    (qpat_assum `lookup_block s'.vs_current_bb fn.fn_blocks = SOME bs`
       (mp_tac o MATCH_MP venomExecProofsTheory.lookup_block_MEM) >> simp[]) >>
  `bb_well_formed bs` by
    (qpat_assum `wf_function fn`
       (mp_tac o Q.SPEC `bs` o cj 3 o PURE_REWRITE_RULE [wf_function_def, EVERY_MEM]) >> simp[]) >>
  qabbrev_tac `bt = b with bb_instructions := MAP ao_post_flip_cmp_inst b.bb_instructions` >>
  `get_instruction bt idx = SOME j'` by
    (mp_tac (Q.INST [`fn` |-> `fn'`, `inst` |-> `j'`, `s` |-> `t1`]
       lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
     qpat_x_assum `lookup_block t1.vs_current_bb _.fn_blocks = SOME _` mp_tac >>
     simp[Abbr `bt`, Abbr `idx`]) >>
  mp_tac (Q.INST [`f0` |-> `ao_offset_function fn`, `R` |-> `ao_value_rel truthy flipped`]
    ao_pull_block_cursor) >>
  impl_tac >- (rpt conj_tac >> simp[Abbr `next_chunks`, Abbr `idx`, Abbr `bt`]) >>
  disch_then strip_assume_tac >>
  rename1 `EL idx next_chunks = m1::rest` >>
  qabbrev_tac `i1 = EL idx bs.bb_instructions` >>
  `s1.vs_current_bb = s'.vs_current_bb` by
    (qpat_assum `eval_phis s' bs.bb_instructions = OK p`
       (mp_tac o MATCH_MP venomExecProofsTheory.eval_phis_preserves_current_bb) >>
     simp[Abbr `s1`]) >>
  `enters_block fn s' s1` by simp[enters_block_def, Abbr `s1`, Abbr `idx`] >>
  `active_inst fn i1 s1` by
    (simp[active_inst_def] >> qexists_tac `bs` >>
     simp[Abbr `i1`, Abbr `s1`, Abbr `idx`] >>
     qpat_assum `lookup_block s'.vs_current_bb fn.fn_blocks = SOME bs`
       (mp_tac o MATCH_MP venomExecProofsTheory.lookup_block_label) >> simp[]) >>
  `frame_reach C fn s0 i1 s1` by
    (irule (cj 3 frame_reach_rules) >> conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [`SUC fuel0`, `i`, `s`, `s'`] >> simp[]) >>
  drule_all_then assume_tac ao_pull_matched_block_entry_ghosts >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`SUC fuel0`, `s'`, `s1`, `i1`] >> simp[] >>
  PURE_REWRITE_TAC [ao_pull_pair_def, ZIP, LIST_REL_def] >>
  simp[] >> conj_tac
  >- (qpat_assum `keep2_ghosts fn fn' (entry_prov fn s' G) _ _ _`
        (mp_tac o cj 5 o PURE_REWRITE_RULE [o2RunKeepBoundaryTheory.keep2_ghosts_def]) >> simp[]) >>
  qexistsl_tac [`rs`, `s0`] >> simp[] >> conj_tac >- fs[] >> conj_tac
  >- (qpat_assum `keep2_ghosts fn fn' (entry_prov fn s' G) _ _ _`
        (mp_tac o PURE_REWRITE_RULE [o2RunKeepBoundaryTheory.keep2_ghosts_def, op_taint_def]) >>
      simp[o2RunKeepBoundaryTheory.keep2_ghosts_def, op_taint_def]) >>
  qexistsl_tac [`truthy`, `flipped`, `g`, `supply`, `cs`, `0`, `[]`, `m1`, `rest`, `t1`] >>
  fs[Abbr `s1`, Abbr `next_chunks`, Abbr `i1`, Abbr `idx`, get_instruction_def, EL_MAP,
     algebraicOptFoldStepScratchTheory.ao_same_frame_def, blockPrefixEquivTheory.lookup_var_set_inst_idx,
     algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  fs[state_equiv_def, execution_equiv_def]
QED

Theorem ao_pull_alloc_bound:
  ^ao_in /\
  ao_pull_pair C C' stk PG G tn fn i s stk' PG' G' tn' fn' i' t ==>
  alloc_bound_ok s t
Proof
  strip_tac >>
  qpat_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_pull_pair_def]) >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_lookup,
              ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  `ao_same_frame s t` by
    (mp_tac (Q.INST [`name` |-> `fn.fn_name`] (SPEC_ALL ao_call_front_agreement)) >>
     impl_tac >- (simp[] >> rpt conj_tac >> fs[]) >> simp[]) >>
  qpat_x_assum `ao_same_frame s t` mp_tac >>
  simp_tac (srw_ss()) [algebraicOptFoldStepScratchTheory.ao_same_frame_def,
    state_equiv_frame,state_frame_def,venom_state_component_equality,
    alloc_bound_ok_def,ptrDisciplineTheory.allocas_from_def,
    ptrDisciplineTheory.allocas_below_fmp_def] >>
  strip_tac >> asm_rewrite_tac[] >> simp[] >>
  strip_tac >> first_assum ACCEPT_TAC
QED

Triviality ao_call_matched_site:
  ^ao_in /\ lookup_function name C.ctx_functions = SOME fn /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  ao_fn_image C fn s0 fn' truthy flipped g supply cs /\
  frame_reach C fn s0 i s /\
  lookup_block s.vs_current_bb (ao_offset_function fn).fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (ao_handle_offset_inst i) /\
  EL s.vs_inst_idx (cs s.vs_current_bb) = front ++ m::post /\
  i' = ao_post_flip_cmp_inst m /\ i'.inst_opcode = INVOKE /\
  ao_same_frame s t0 /\ ao_cmp_exec_chunk k C front t0 = OK t ==>
  i.inst_opcode = INVOKE /\ i' = m /\ ao_same_frame s t /\
  (!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==> lookup_var x t = lookup_var x t0) /\
  MEM m (fn_insts g) /\
  (m = i \/ ?dfg. m = ao_resolve_iszero_inst
    (ao_live_targets dfg (ao_compute_fn_iszero_targets (ao_offset_function fn))) i)
Proof
  strip_tac >>
  `ao_same_frame s t /\ MEM m (fn_insts g) /\
   (!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==> lookup_var x t = lookup_var x t0) /\
   (m.inst_id <> i.inst_id ==> MEM m.inst_opcode [NOT; XOR; ISZERO; ASSIGN])` by
    (mp_tac (Q.INST [`name` |-> `name`] (SPEC_ALL ao_call_front_agreement)) >>
     impl_tac >- (simp[] >> rpt conj_tac >> fs[]) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `~is_comparator (ao_post_flip_cmp_inst m).inst_opcode` by
    (qpat_assum `i' = ao_post_flip_cmp_inst m` (fn th => REWRITE_TAC [GSYM th]) >>
     simp[passSharedDefsTheory.is_comparator_def]) >>
  `~is_comparator m.inst_opcode` by
    metis_tac[o2AlgebraicAlignmentScratchTheory.ao_post_flip_cmp_inst_operands] >>
  `ao_post_flip_cmp_inst m = m` by
    metis_tac[o2AlgebraicAlignmentScratchTheory.ao_post_flip_cmp_inst_operands] >>
  `i' = m` by metis_tac[] >>
  `m.inst_opcode = INVOKE` by metis_tac[] >>
  `m.inst_id = i.inst_id` by
    (qpat_x_assum `m.inst_id <> i.inst_id ==> _` mp_tac >> simp[]) >>
  `MEM (ao_handle_offset_inst i) (fn_insts (ao_offset_function fn))` by
    (mp_tac (Q.INST [`fn0` |-> `ao_offset_function fn`] (SPEC_ALL algebraicOptMainShapeProofsTheory.ao_offset_function_insts)) >>
     simp[] >> strip_tac >> drule frame_reach_active >> strip_tac >>
     drule active_inst_mem_fn_insts >> simp[MEM_MAP] >> strip_tac >> qexists_tac `i` >> simp[]) >>
  `m = ao_handle_offset_inst i \/ ?dfg. m = ao_resolve_iszero_inst
      (ao_live_targets dfg (ao_compute_fn_iszero_targets (ao_offset_function fn))) (ao_handle_offset_inst i)` by
    (qpat_assum `!i j. MEM i _ /\ MEM j _ /\ j.inst_id = i.inst_id /\ (_ \/ _) ==> _`
      (qspecl_then [`ao_handle_offset_inst i`,`m`] mp_tac) >>
     impl_tac >- simp[algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >> simp[]) >>
  `(ao_handle_offset_inst i).inst_opcode = INVOKE` by
    metis_tac[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields] >>
  `i.inst_opcode = INVOKE` by
    (qpat_x_assum `(ao_handle_offset_inst i).inst_opcode = INVOKE` mp_tac >>
     Cases_on `i.inst_opcode = ADD` >>
     simp[algebraicOptDefsTheory.ao_handle_offset_inst_def] >>
     rpt CASE_TAC >> simp[]) >>
  `ao_handle_offset_inst i = i` by simp[algebraicOptDefsTheory.ao_handle_offset_inst_def] >>
  fs[]
QED

Triviality ao_call_exact_lookup:
  ao_place_inv C f0 s0 truthy flipped [] g supply /\
  MEM m (fn_insts g) /\ m.inst_opcode = INVOKE /\ MEM (Var x) m.inst_operands /\
  ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t0) /\
  lookup_var x t = lookup_var x t0 ==>
  lookup_var x t = lookup_var x s
Proof
  strip_tac >>
  `x NOTIN truthy UNION flipped` by
    (qpat_x_assum `ao_place_inv _ _ _ _ _ _ _ _` mp_tac >>
     simp[algebraicOptFoldStepScratchTheory.ao_place_inv_def,
          algebraicOptFoldStepScratchTheory.ao_fold_shape_def] >>
     strip_tac >> qpat_assum `!i v. MEM i _ /\ (_ \/ _) /\ MEM (Var v) _ ==> _`
       (qspecl_then [`m`,`x`] mp_tac) >> simp[algebraicOptDefsTheory.is_truthy_inst_def]) >>
  fs[algebraicOptFoldStepScratchTheory.ao_value_rel_def,
     algebraicOptRelationProofsTheory.ao_main_lookup_def]
QED

Triviality ao_call_resolved_read:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv C f0 s0 truthy flipped [] g supply /\
  ao_source_prefix C f0 s0 n k F s /\ lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\ MEM i (fn_insts f0) /\
  i.inst_opcode = INVOKE /\ MEM (Var x) i.inst_operands /\ lookup_var x s = SOME a /\
  m = ao_resolve_iszero_inst (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) i /\
  MEM m (fn_insts g) /\
  (!v. MEM v (fn_ir_vars f0) ==>
    ao_value_rel truthy flipped v (lookup_var v s) (lookup_var v t0) /\ lookup_var v t = lookup_var v t0) ==>
  eval_operand (ao_resolve_iszero_op (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) INVOKE (Var x)) t = SOME a
Proof
  strip_tac >>
  qabbrev_tac `live = ao_live_targets dfg (ao_compute_fn_iszero_targets f0)` >>
  qabbrev_tac `q = ao_resolve_iszero_op live INVOKE (Var x)` >>
  `ssa_form f0` by fs[wf_ssa_def] >>
  `set live SUBSET set (ao_compute_fn_iszero_targets f0)` by
    simp[Abbr `live`,algebraicOptChainProofsTheory.ao_live_targets_subset] >>
  `MEM q m.inst_operands` by
    (qpat_assum `m = ao_resolve_iszero_inst _ _` SUBST1_TAC >>
     simp[algebraicOptDefsTheory.ao_resolve_iszero_inst_def,MEM_MAP] >> qexists_tac `Var x` >> simp[Abbr `q`]) >>
  `?v. q = Var v /\ MEM v (fn_ir_vars f0)` by
    (mp_tac (Q.INST [`opc` |-> `INVOKE`, `op` |-> `Var x`] (SPEC_ALL ao_resolved_operand)) >>
     simp[] >> strip_tac >> fs[Abbr `q`]
     >- (irule lowerDloadPtrStaticTheory.fn_ir_vars_operand >> qexists_tac `i` >> simp[]) >>
     qpat_x_assum `MEM d (fn_insts f0)` mp_tac >>
     simp[fn_ir_vars_member,unitLabelMapIdentityTheory.fn_insts_MEM] >> strip_tac >>
     qexistsl_tac [`bb'`,`d`] >> simp[]) >>
  pop_assum strip_assume_tac >>
  `m.inst_opcode = INVOKE` by fs[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields] >>
  `lookup_var v t = lookup_var v s` by
    (irule ao_call_exact_lookup >> qexistsl_tac [`C`,`f0`,`flipped`,`g`,`m`,`s0`,`supply`,`t0`,`truthy`] >> fs[]) >>
  mp_tac (Q.INST [`ctx` |-> `C`,`op` |-> `q`] (SPEC_ALL algebraicOptFoldStepScratchTheory.ao_resolve_value)) >>
  impl_tac >- (fs[algebraicOptFoldStepScratchTheory.ao_place_inv_def,algebraicOptFoldStepScratchTheory.ao_fold_shape_def,Abbr `live`,Abbr `q`] >>
    qpat_assum `!j z. MEM j (fn_insts f0) /\ MEM z j.inst_outputs ==> _` ACCEPT_TAC) >>
  simp[algebraicOptDefsTheory.is_truthy_inst_def,eval_operand_def] >> metis_tac[]
QED

Triviality ao_call_arguments:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv C f0 s0 truthy flipped [] g supply /\
  ao_source_prefix C f0 s0 n k F s /\ lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\ MEM i (fn_insts f0) /\
  i.inst_opcode = INVOKE /\ o2_label_positions_ok i /\
  (!x. MEM (Var x) i.inst_operands ==> IS_SOME (lookup_var x s)) /\
  MEM m (fn_insts g) /\
  (m = i \/ ?dfg. m = ao_resolve_iszero_inst
    (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) i) /\
  (!v. MEM v (fn_ir_vars f0) ==>
    ao_value_rel truthy flipped v (lookup_var v s) (lookup_var v t0) /\ lookup_var v t = lookup_var v t0) /\
  decode_invoke m = SOME (nm,ops') /\ eval_operands ops' t = SOME args ==>
  ?ops. decode_invoke i = SOME (nm,ops) /\ eval_operands ops s = SOME args
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `inst_wf i` by fs[fmpStepStructuralTheory.fn_inst_wf_fn_insts,EVERY_MEM] >>
  `?lbl ops. i.inst_operands = Label lbl::ops` by (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]) >>
  pop_assum strip_assume_tac >>
  `EVERY (\op. ~is_label_operand op) ops` by
    (qpat_x_assum `o2_label_positions_ok i` mp_tac >>
     PURE_REWRITE_TAC [o2_label_positions_ok_def] >>
     qpat_assum `i.inst_opcode = INVOKE` (REWRITE_TAC o single) >>
     qpat_assum `i.inst_operands = Label lbl::ops` (REWRITE_TAC o single) >>
     simp_tac (srw_ss()) [] >>
     PURE_REWRITE_TAC [label_positions_ok_def] >>
     qpat_assum `i.inst_opcode = INVOKE` (REWRITE_TAC o single) >>
     qpat_assum `i.inst_operands = Label lbl::ops` (REWRITE_TAC o single) >>
     simp_tac (srw_ss()) []) >>
  qpat_x_assum `m = i \/ _` strip_assume_tac
  >- (fs[decode_invoke_def] >> qpat_x_assum `ops = ops'` (SUBST_ALL_TAC o SYM) >>
      `eval_operands ops t = eval_operands ops s` by
        (irule eval_operands_agree >> rpt strip_tac >>
         `~is_label_operand op` by (qpat_assum `EVERY _ ops` (mp_tac o Q.SPEC `op` o REWRITE_RULE [EVERY_MEM]) >> fs[]) >>
         Cases_on `op` >>
         fs[eval_operand_def,EVERY_MEM,stackPlanTypesTheory.is_label_operand_def] >>
         irule ao_call_exact_lookup >> qexistsl_tac [`C`,`f0`,`flipped`,`g`,`i`,`s0`,`supply`,`t0`,`truthy`] >>
         simp[] >>
         `MEM s' (fn_ir_vars f0)` by (irule lowerDloadPtrStaticTheory.fn_ir_vars_operand >> qexists_tac `i` >> fs[]) >>
         fs[]) >> fs[]) >>
  qabbrev_tac `f = ao_resolve_iszero_op (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) INVOKE` >>
  `m.inst_operands = Label lbl :: MAP f ops` by
    simp[algebraicOptDefsTheory.ao_resolve_iszero_inst_def,Abbr `f`,algebraicOptDefsTheory.ao_resolve_iszero_op_def] >>
  fs[decode_invoke_def] >>
  `eval_operands (MAP f ops) t = eval_operands ops s` by
    (irule ae_eval_operands_map >> rpt strip_tac >>
     `~is_label_operand op` by (qpat_assum `EVERY _ ops` (mp_tac o Q.SPEC `op` o REWRITE_RULE [EVERY_MEM]) >> fs[]) >>
     Cases_on `op` >>
     fs[eval_operand_def,EVERY_MEM,stackPlanTypesTheory.is_label_operand_def,Abbr `f`]
     >- simp[algebraicOptDefsTheory.ao_resolve_iszero_op_def,eval_operand_def] >>
     `IS_SOME (lookup_var s' s)` by (qpat_assum `!x. MEM (Var x) ops ==> _` (qspec_then `s'` mp_tac) >> simp[]) >>
     Cases_on `lookup_var s' s` >> fs[] >>
     irule ao_call_resolved_read >> simp[] >>
     qexistsl_tac [`C`,`bb`,`flipped`,`g`,`i`,`k`,`n`,`s`,`s0`,`supply`,`t0`,`truthy`] >> simp[]) >>
  qpat_x_assum `MAP f ops = ops'` (SUBST_ALL_TAC o SYM) >>
  metis_tac[]
QED

Triviality ao_call_source_arguments:
  ^ao_in /\ lookup_function name C.ctx_functions = SOME fn /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  fn_entry_state fn s0 /\ frame_reach C fn s0 i s /\
  ao_fn_image C fn s0 fn' truthy flipped g supply cs /\
  lookup_block s.vs_current_bb (ao_offset_function fn).fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (ao_handle_offset_inst i) /\
  EL s.vs_inst_idx (cs s.vs_current_bb) = front ++ m::post /\
  i' = ao_post_flip_cmp_inst m /\ i'.inst_opcode = INVOKE /\
  ao_same_frame s t0 /\ ao_cmp_exec_chunk k C front t0 = OK t /\
  (!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==>
    ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t0)) /\
  decode_invoke i' = SOME (nm,ops') /\ eval_operands ops' t = SOME args ==>
  i.inst_opcode = INVOKE /\ ao_same_frame s t /\
  ?ops. decode_invoke i = SOME (nm,ops) /\ eval_operands ops s = SOME args
Proof
  strip_tac >>
  `i.inst_opcode = INVOKE /\ i' = m /\ ao_same_frame s t /\
     (!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==> lookup_var x t = lookup_var x t0) /\
     MEM m (fn_insts g) /\ (m = i \/ ?dfg. m = ao_resolve_iszero_inst
         (ao_live_targets dfg (ao_compute_fn_iszero_targets (ao_offset_function fn))) i)` by
    (mp_tac (SPEC_ALL ao_call_matched_site) >> impl_tac >- (simp[] >> rpt conj_tac >> fs[]) >> simp[]) >>
  pop_assum (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `MEM fn C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ all_reachable fn` by
    (qpat_x_assum `o1_ctx_shape_at ShapeO2 C` (mp_tac o Q.SPEC `fn` o REWRITE_RULE [EVERY_MEM] o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [o1_ctx_shape_at_def]) >>
     qpat_x_assum `EVERY (o2_fn_row_djmp_inv j) C.ctx_functions` (mp_tac o Q.SPEC `fn` o REWRITE_RULE [EVERY_MEM]) >>
     simp[o1_fn_shape_at_def,o2_fn_row_djmp_inv_def,o2_fn_row_def] >> fs[]) >>
  `MEM i (fn_insts fn)` by metis_tac[frame_reach_active,active_inst_mem_fn_insts] >>
  qabbrev_tac `f0 = ao_offset_function fn` >>
  `ao_handle_offset_inst i = i` by simp[algebraicOptDefsTheory.ao_handle_offset_inst_def] >>
  `wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\ MEM i (fn_insts f0)` by
    (simp[Abbr `f0`,algebraicOptMainShapeProofsTheory.ao_offset_function_insts,MEM_MAP] >>
     rpt conj_tac
     >- (irule algebraicOptOffsetProofsTheory.ao_offset_function_well_formed >> qexists_tac `fn` >> simp[])
     >- (irule algebraicOptOffsetProofsTheory.ao_offset_function_ssa >> qexists_tac `fn` >> simp[])
     >- (irule algebraicOptMainShapeProofsTheory.ao_offset_function_inst_wf >> qexists_tac `fn` >> simp[])
     >- (irule algebraicOptOffsetProofsTheory.ao_offset_all_reachable >> qexists_tac `fn` >> simp[])
     >- (mp_tac (Q.INST [`fn0` |-> `ao_offset_function fn`] (SPEC_ALL algebraicOptMainShapeProofsTheory.ao_offset_function_insts)) >>
         simp[] >> disch_then SUBST1_TAC >> simp[MEM_MAP] >> qexists_tac `i` >> simp[])) >>
  `o2_label_positions_ok i` by
    (qpat_x_assum `ao_place_inv _ _ _ _ _ _ _ _` mp_tac >>
     simp[algebraicOptFoldStepScratchTheory.ao_place_inv_def,algebraicOptFoldStepScratchTheory.ao_fold_shape_def,EVERY_MEM] >> strip_tac >>
     qpat_assum `!e. MEM e (fn_insts f0) ==> o2_label_positions_ok e` (qspec_then `i` mp_tac) >> simp[]) >>
  `!x. MEM (Var x) i.inst_operands ==> IS_SOME (lookup_var x s)` by
    (rpt strip_tac >> simp[lookup_var_def,FLOOKUP_DEF] >>
     irule o1ContractSueTheory.sue_frame_reach_operand_defined >> qexistsl_tac [`C`,`fn`,`i`,`s0`] >> simp[]) >>
  `?n fuel. ao_source_prefix C f0 s0 n fuel F s` by
    (simp[Abbr `f0`,algebraicOptFoldStepScratchTheory.ao_offset_source_prefix] >>
     mp_tac (Q.INST [`f` |-> `fn`,`t` |-> `s`] (SPEC_ALL ao_frame_source_prefix)) >>
     impl_tac >- simp[] >> disch_then (qspec_then `0` mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `decode_invoke m = SOME (nm,ops')` by metis_tac[] >>
  simp[] >>
  (mp_tac (Q.INST [`k` |-> `fuel`] (SPEC_ALL ao_call_arguments)) >>
   impl_tac >- (simp[] >> rpt conj_tac >> fs[] >> DISJ2_TAC >> qexists_tac `dfg` >> simp[]) >> simp[])
QED

Triviality ao_call_child_lookup:
  ^ao_in /\ lookup_function nm C'.ctx_functions = SOME child' ==>
  ?child. lookup_function nm C.ctx_functions = SOME child /\
    wf_function child /\ first_block_no_phi child
Proof
  strip_tac >>
  `OPTREL (\f g. ?observed sp out.
    fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed sp f out /\
    ir_supply_inst_ok sp /\ out.fpo_function = g)
    (lookup_function nm C.ctx_functions) (lookup_function nm C'.ctx_functions)` by
    (irule list_rel_lookup_function >> simp[] >> rpt strip_tac >>
     drule ao_pass_step_function >> strip_tac >>
     Cases_on `ao_transform_function_supply sp f` >> fs[] >>
     drule algebraicOptSsaCmpProofsTheory.ao_transform_function_supply_fields >> simp[] >> strip_tac >> simp[]) >>
  Cases_on `lookup_function nm C.ctx_functions` >> fs[] >> rename1 `SOME child` >>
  `MEM child C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  qpat_x_assum `o1_ctx_shape_at ShapeO2 C` (mp_tac o Q.SPEC `child` o REWRITE_RULE [EVERY_MEM] o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [o1_ctx_shape_at_def]) >>
  simp[o1_fn_shape_at_def]
QED

Triviality ao_call_entry_image:
  wf_function child /\ first_block_no_phi child /\ fn_entry_state child u /\
  ao_fn_image C child u child' truthy flipped g supply cs ==>
  fn_entry_label child' = fn_entry_label child /\
  !j' t1. enters_block child' u t1 /\ active_inst child' j' t1 ==>
  t1 = u /\ enters_block child u u /\
  ?i1 bb m post. active_inst child i1 u /\
    lookup_block u.vs_current_bb (ao_offset_function child).fn_blocks = SOME bb /\
    get_instruction bb u.vs_inst_idx = SOME (ao_handle_offset_inst i1) /\
    EL u.vs_inst_idx (cs u.vs_current_bb) = m::post /\ j' = ao_post_flip_cmp_inst m
Proof
  strip_tac >>
  qpat_x_assum `!i j. MEM i _ /\ MEM j _ /\ _ ==> _` (K ALL_TAC) >>
  qpat_x_assum `!i j. MEM i _ /\ MEM j _ /\ _ ==> _` (K ALL_TAC) >>
  qpat_x_assum `!j. MEM j _ /\ _ ==> _` (K ALL_TAC) >>
  `LIST_REL (\b0 b. b.bb_label = b0.bb_label) (ao_offset_function child).fn_blocks g.fn_blocks` by
    (qpat_x_assum `ao_place_inv _ _ _ _ _ _ _ _` mp_tac >>
     simp[algebraicOptFoldStepScratchTheory.ao_place_inv_def,algebraicOptFoldStepScratchTheory.ao_fold_shape_def]) >>
  `MAP (\b. b.bb_label) (ao_offset_function child).fn_blocks = MAP (\b. b.bb_label) g.fn_blocks` by
    (qpat_x_assum `LIST_REL (\b0 b. b.bb_label = b0.bb_label) _ _` mp_tac >>
     simp[LIST_REL_EL_EQN,LIST_EQ_REWRITE,EL_MAP] >> metis_tac[]) >>
  `fn_labels g = fn_labels child` by fs[fn_labels_def,MAP_MAP_o,combinTheory.o_DEF] >>
  `ALL_DISTINCT (fn_labels child')` by
    fs[wf_function_def,fn_labels_def,algebraicOptDefsTheory.ao_post_flip_cmp_function_def,MAP_MAP_o,combinTheory.o_DEF] >>
  Cases_on `child.fn_blocks` >> fs[wf_function_def,fn_has_entry_def] >>
  Cases_on `g.fn_blocks` >> fs[] >> rename1 `child.fn_blocks = b0::bs0` >>
  qpat_x_assum `h' = b` SUBST_ALL_TAC >> qpat_x_assum `t' = ys` SUBST_ALL_TAC >>
  qpat_x_assum `fn_labels g = fn_labels child` (K ALL_TAC) >>
  qpat_x_assum `MAP _ _ = MAP _ _` (K ALL_TAC) >>
  `u.vs_current_bb = b0.bb_label /\ u.vs_inst_idx = 0` by
    (qpat_x_assum `fn_entry_state child u` mp_tac >>
     qpat_assum `child.fn_blocks = _` (fn th => simp_tac (srw_ss()) [th,fn_entry_state_def,fn_entry_label_def,entry_block_def])) >>
  `fn_entry_label child' = fn_entry_label child` by
    (qpat_assum `child' = _` (fn th => REWRITE_TAC [th]) >>
     qpat_assum `child.fn_blocks = _` (fn th => qpat_assum `g.fn_blocks = _` (fn gh =>
       qpat_assum `b0.bb_label = _` (fn lh => simp_tac (srw_ss()) [th,gh,lh,algebraicOptDefsTheory.ao_post_flip_cmp_function_def,fn_entry_label_def,entry_block_def])))) >>
  conj_tac >- (qpat_assum `child' = _` (fn th => REWRITE_TAC [GSYM th]) >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  qabbrev_tac `bb = b0 with bb_instructions := MAP ao_handle_offset_inst b0.bb_instructions` >>
  `lookup_block u.vs_current_bb (ao_offset_function child).fn_blocks = SOME bb /\
     lookup_block u.vs_current_bb g.fn_blocks = SOME b` by simp[lookup_block_def,FIND_thm,Abbr `bb`] >>
  `b.bb_instructions = FLAT (cs u.vs_current_bb) /\
    LIST_REL (\i c. ao_place C (ao_offset_function child) u (ao_value_rel truthy flipped) bb i c /\
     (LAST c).inst_id = i.inst_id) bb.bb_instructions (cs u.vs_current_bb)` by
    (qpat_assum `!lbl bb b. lookup_block lbl _ = SOME bb /\ _ ==> _`
       (qspecl_then [`u.vs_current_bb`,`bb`,`b`] mp_tac) >>
     impl_tac >- simp[lookup_block_def,FIND_thm,Abbr `bb`] >>
     simp[Abbr `bb`] >> fs[]) >>
  `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    fs[first_block_no_phi_def,Abbr `bb`,EVERY_MAP,algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >>
  `EVERY (\i. i.inst_opcode <> PHI) b.bb_instructions` by
    (qpat_assum `LIST_REL _ bb.bb_instructions _` mp_tac >> simp[EVERY_MEM,MEM_FLAT] >>
     rpt strip_tac >>
     `MEM l (cs u.vs_current_bb)` by metis_tac[] >>
     drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP_R >>
     fs[algebraicOptFoldStepScratchTheory.ao_place_def,EVERY_MEM] >> metis_tac[]) >>
  `lookup_block u.vs_current_bb child'.fn_blocks = SOME
     (b with bb_instructions := MAP ao_post_flip_cmp_inst b.bb_instructions)` by
    simp[algebraicOptDefsTheory.ao_post_flip_cmp_function_def,lookup_block_def,FIND_thm] >>
  `EVERY (\i. i.inst_opcode <> PHI) (MAP ao_post_flip_cmp_inst b.bb_instructions)` by
    fs[EVERY_MAP,EVERY_MEM,algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape] >>
  qpat_x_assum `child' = ao_post_flip_cmp_function g` SUBST_ALL_TAC >>
  `b.bb_instructions = FLAT (cs b.bb_label)` by metis_tac[] >>
  `t1 = u` by (qpat_x_assum `enters_block (ao_post_flip_cmp_function g) u t1` mp_tac >>
     simp[enters_block_def] >> strip_tac >>
     qpat_assum `EVERY (\i. i.inst_opcode <> PHI) (MAP ao_post_flip_cmp_inst b.bb_instructions)`
       (fn th => assume_tac (MATCH_MP no_phis_phi_prefix_length_zero th) >>
                 assume_tac (MATCH_MP (Q.SPEC `u` eval_phis_no_phis) th)) >>
     `s_phi = u` by (qpat_x_assum `eval_phis u _ = OK s_phi` mp_tac >>
       qpat_assum `eval_phis u _ = OK u` mp_tac >>
       qpat_assum `b.bb_instructions = FLAT (cs b.bb_label)` (fn th => REWRITE_TAC [GSYM th]) >> simp[]) >>
     qpat_assum `b.bb_instructions = FLAT (cs b.bb_label)` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])) >>
     fs[venom_state_component_equality]) >>
  `enters_block child u u` by
    (fs[enters_block_def,lookup_block_def,FIND_thm,first_block_no_phi_def,eval_phis_no_phis,no_phis_phi_prefix_length_zero] >> simp[]) >>
  qpat_x_assum `t1 = u` SUBST_ALL_TAC >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `b0.bb_instructions <> []` by
    (qpat_assum `!bb. bb = b0 \/ _ ==> bb_well_formed bb` (qspec_then `b0` mp_tac) >> simp_tac (srw_ss()) [bb_well_formed_def]) >>
  Cases_on `b0.bb_instructions` >> fs[] >> rename1 `b0.bb_instructions = i1::is` >>
  `u.vs_current_bb = b.bb_label` by metis_tac[] >>
  qpat_assum `u.vs_current_bb = b.bb_label` (fn th => REWRITE_TAC [th] >> RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  Cases_on `cs b.bb_label` >> fs[Abbr `bb`] >> rename1 `cs b.bb_label = c::rest` >>
  qpat_x_assum `!lbl bb b. lookup_block lbl _ = SOME bb /\ _ ==> _` (K ALL_TAC) >>
  `c <> []` by (CCONTR_TAC >> fs[] >> qpat_x_assum `ao_place _ _ _ _ _ _ []` mp_tac >> simp_tac (srw_ss()) [algebraicOptFoldStepScratchTheory.ao_place_def]) >>
  Cases_on `c` >> fs[get_instruction_def] >>
  qpat_x_assum `bb' = _` SUBST_ALL_TAC >>
  fs[] >> simp[active_inst_def,get_instruction_def,lookup_block_def,FIND_thm] >>
  qexists_tac `i1` >> conj_tac
  >- (qexists_tac `b0` >> qpat_assum `fn_entry_state child u` mp_tac >>
      simp_tac (srw_ss()) [fn_entry_state_def,fn_entry_label_def,entry_block_def,ASSUME ``child.fn_blocks = b0::bs0``,ASSUME ``b0.bb_instructions = i1::is``])
  >> qpat_x_assum `EL u.vs_inst_idx _ = j'` mp_tac >>
  REWRITE_TAC [ASSUME ``u.vs_inst_idx = 0``] >> simp[]
QED

Triviality ao_call_pair:
  ^ao_pull_at /\ i'.inst_opcode = INVOKE /\
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
  lookup_function nm C.ctx_functions = SOME child /\
  lookup_function nm C'.ctx_functions = SOME child' /\
  eval_operands ops s = SOME args /\ setup_callee child args s = SOME u /\
  ao_fn_image C child u child' truthy1 flipped1 g1 supply1 cs1 /\
  t1 = u /\ enters_block child u u /\ active_inst child i1 u /\
  active_inst child' j' t1 /\
  lookup_block u.vs_current_bb (ao_offset_function child).fn_blocks = SOME bb1 /\
  get_instruction bb1 u.vs_inst_idx = SOME (ao_handle_offset_inst i1) /\
  EL u.vs_inst_idx (cs1 u.vs_current_bb) = [] ++ m1::post1 /\
  j' = ao_post_flip_cmp_inst m1 /\
  MAP (op_prov G') ops' = MAP (op_prov G) ops /\
  keep2_ghosts child child' FEMPTY (callee_entry_taint F G tn child i)
    FEMPTY (callee_entry_taint F G' tn' child' i') ==>
  ao_pull_pair C C'
      (<| cf_fn := fn; cf_inst := i; cf_state := s; cf_params := PG;
          cf_prov := G; cf_tvar := tn.t_var |> :: stk)
      (MAP (op_prov G) ops) FEMPTY (callee_entry_taint F G tn child i) child i1 u
      (<| cf_fn := fn'; cf_inst := i'; cf_state := t; cf_params := PG';
          cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
      (MAP (op_prov G') ops') FEMPTY (callee_entry_taint F G' tn' child' i')
      child' j' t1
Proof
  strip_tac >>
  qpat_x_assum `t1 = u` SUBST_ALL_TAC >>
  qpat_assum `setup_callee child args s = SOME u`
    (assume_tac o MATCH_MP setup_callee_fn_entry_state) >>
  qpat_assum `lookup_function nm C.ctx_functions = SOME child`
    (assume_tac o MATCH_MP ctxLookupAgreeHelpersTheory.lookup_function_selected_name) >>
  qpat_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_pull_pair_def]) >>
  REWRITE_TAC [ao_pull_pair_def] >> rpt conj_tac
  >- (qpat_assum `keep2_ghosts child child' _ _ _ _`
        (mp_tac o REWRITE_RULE [o2RunKeepBoundaryTheory.keep2_ghosts_def]) >> simp[])
  >- (simp[] >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`s0::rs`,`u`] >> rpt conj_tac
  >- (irule (Q.SPECL [`C`,`stk`,`rs`,`fn`,`s0`,`i`,`s`,`nm`,`ops`,`child`,`args`,`u`,
       `PG`,`G`,`tn.t_var`] o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_push) >>
      simp[])
  >- (irule frame_reach_start >> simp[]) >>
  REWRITE_TAC [ZIP,LIST_REL_def] >> reverse conj_tac
  >- (qpat_assum `LIST_REL _ (ZIP (_::stk,s0::rs)) (_::stk')`
        (ACCEPT_TAC o REWRITE_RULE [ZIP,LIST_REL_def])) >>
  simp_tac (srw_ss()) [call_frame_accfupds] >> rpt conj_tac
  >- asm_rewrite_tac[]
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- simp[o2RunKeepBoundaryTheory.keep2_ghosts_def,ptrDisciplineTheory.op_taint_def] >>
  qexistsl_tac [`truthy1`,`flipped1`,`g1`,`supply1`,`cs1`,`0`,`bb1`,`[]`,`m1`,`post1`,`u`] >>
  asm_rewrite_tac[] >>
  qpat_assum `fn_entry_state child u` (strip_assume_tac o REWRITE_RULE [fn_entry_state_def]) >>
  simp[algebraicOptFoldStepScratchTheory.ao_same_frame_def,stateEquivProofsTheory.state_equiv_refl,
    algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_def,
    algebraicOptFoldStepScratchTheory.ao_value_rel_def,
    algebraicOptRelationProofsTheory.ao_main_lookup_def,lookup_var_def] >>
  fs[DISJ_ASSOC] >> first_assum ACCEPT_TAC
QED

Triviality ao_call_ghosts:
  ^ao_in /\ ^ao_pull_at /\ i'.inst_opcode = INVOKE /\
  decode_invoke i' = SOME (nm,ops') /\
  lookup_function nm C'.ctx_functions = SOME child' /\
  eval_operands ops' t = SOME args /\ setup_callee child' args t = SOME u' /\
  enters_block child' u' t1 /\ active_inst child' j' t1 /\
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
  lookup_function nm C.ctx_functions = SOME child /\
  eval_operands ops s = SOME args /\ setup_callee child args s = SOME u ==>
  MAP (op_prov G') ops' = MAP (op_prov G) ops /\
  keep2_ghosts child child' FEMPTY (callee_entry_taint F G tn child i)
    FEMPTY (callee_entry_taint F G' tn' child' i')
Proof
  strip_tac >>
  qpat_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_pull_pair_def]) >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_lookup,ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  `MEM fn C.ctx_functions /\ MEM child C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `EVERY wf_ssa C.ctx_functions` by fs[EVERY_MEM,o2_fn_row_djmp_inv_def,o2_fn_row_def] >>
  `EVERY ssa_form C.ctx_functions /\ wf_ssa fn` by fs[EVERY_MEM,wf_ssa_def] >>
  `o1_fn_shape_at ShapeO2 C child /\ o1_fn_shape_at ShapeO2 C fn` by fs[o1_ctx_shape_at_def,EVERY_MEM] >>
  `wf_function fn` by fs[o1_fn_shape_at_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  `i' = m /\ (m = i \/ ?dfg. m = ao_resolve_iszero_inst (ao_live_targets dfg (ao_compute_fn_iszero_targets (ao_offset_function fn))) i)` by
    (mp_tac (Q.INST [`name` |-> `fn.fn_name`] (SPEC_ALL ao_call_matched_site)) >> impl_tac >- (simp[] >> rpt conj_tac >> fs[]) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `?live. set live SUBSET set (ao_compute_fn_iszero_targets (ao_offset_function fn)) /\ i' = ao_resolve_iszero_inst live i` by
    (Cases_on `m = i` >- (qexists_tac `[]` >> simp[algebraicOptDefsTheory.ao_resolve_iszero_inst_def] >>
      `ao_resolve_iszero_op [] INVOKE = I` by (simp[FUN_EQ_THM] >> Cases >> simp[algebraicOptDefsTheory.ao_resolve_iszero_op_def]) >>
      simp[]) >>
     fs[] >> qexists_tac `ao_live_targets dfg (ao_compute_fn_iszero_targets (ao_offset_function fn))` >> simp[algebraicOptChainProofsTheory.ao_live_targets_subset]) >>
  pop_assum strip_assume_tac >>
  `i.inst_operands = Label nm::ops /\ i'.inst_operands = Label nm::ops'` by fs[decode_invoke_def,AllCaseEqs()] >>
  `ops' = MAP (ao_resolve_iszero_op live INVOKE) ops` by
    (qpat_assum `i' = ao_resolve_iszero_inst live i` (mp_tac o AP_TERM ``\z:instruction. z.inst_operands``) >>
     simp[algebraicOptDefsTheory.ao_resolve_iszero_inst_def,algebraicOptDefsTheory.ao_resolve_iszero_op_def]) >>
  `!v. MEM (Var v) ops' ==> op_prov G' (Var v) = op_prov G (Var v)` by
    (rpt strip_tac >>
     `MEM v (fn_ir_vars fn')` by (irule lowerDloadPtrStaticTheory.fn_ir_vars_operand >>
        qexists_tac `i'` >> simp[] >> metis_tac[active_inst_mem_fn_insts]) >>
     qpat_assum `keep2_ghosts fn fn' G _ G' _`
       (mp_tac o Q.SPEC `v` o CONJUNCT1 o REWRITE_RULE [o2RunKeepBoundaryTheory.keep2_ghosts_def]) >>
     qpat_assum `MEM v (fn_ir_vars fn')` (fn th => simp_tac (srw_ss()) [th,ptrDisciplineTheory.op_prov_def])) >>
  `ssa_form (ao_offset_function fn)` by
    (mp_tac (Q.SPECL [`fn`,`ao_offset_function fn`] algebraicOptOffsetProofsTheory.ao_offset_function_ssa) >> simp[wf_ssa_def]) >>
  `!d v. MEM d (fn_insts (ao_offset_function fn)) /\ d.inst_opcode = ISZERO /\ d.inst_outputs = [v] ==> op_prov G (Var v) = NONE` by
    (rpt strip_tac >> mp_tac (Q.INST [`fn0` |-> `ao_offset_function fn`] (SPEC_ALL algebraicOptMainShapeProofsTheory.ao_offset_function_insts)) >>
     simp[] >> strip_tac >> fs[MEM_MAP] >>
     `y.inst_opcode = ISZERO /\ y.inst_outputs = [v]` by
       (qpat_assum `d = ao_handle_offset_inst y` SUBST_ALL_TAC >>
        qpat_assum `(ao_handle_offset_inst y).inst_opcode = ISZERO` mp_tac >>
        qpat_assum `(ao_handle_offset_inst y).inst_outputs = [v]` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> simp[algebraicOptDefsTheory.ao_handle_offset_inst_def] >>
        BasicProvers.EVERY_CASE_TAC >> fs[]) >>
     mp_tac (Q.INST [`d` |-> `y`] (SPEC_ALL ao_reachable_plain_output)) >> simp[]) >>
  `MAP (op_prov G') ops' = MAP (op_prov G) ops` by
    (qpat_assum `ops' = MAP _ ops` (ONCE_REWRITE_TAC o single) >>
     simp[MAP_MAP_o,combinTheory.o_DEF,MAP_EQ_f] >> rpt strip_tac >> rename1 `MEM arg ops` >>
     Cases_on `ao_resolve_iszero_op live INVOKE arg = arg`
     >- (`MEM arg ops'` by (simp[MEM_MAP] >> qexists_tac `arg` >> simp[]) >>
         Cases_on `arg` >> fs[ptrDisciplineTheory.op_prov_def]) >>
     mp_tac (Q.INST [`fn` |-> `ao_offset_function fn`,`opc` |-> `INVOKE`,`op` |-> `arg`] (SPEC_ALL ao_pull_resolved_read_origins)) >>
     impl_tac >- simp[] >> strip_tac >>
     `MEM (Var y) ops'` by (fs[MEM_MAP] >> metis_tac[]) >> metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `?observed sp out. fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed sp child out /\ ir_supply_inst_ok sp /\ out.fpo_function = child'` by
    (mp_tac (Q.SPECL [`C.ctx_functions`,`C'.ctx_functions`] ao_image_lookup_step) >> impl_tac >- simp[] >> disch_then (qspecl_then [`nm`,`child`,`child'`] mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `LENGTH (fn_user_param_insts child') = LENGTH (fn_user_param_insts child)` by (mp_tac (Q.INST [`f` |-> `child`,`s` |-> `sp`] (SPEC_ALL ao_fn_user_param_count)) >> simp[]) >>
  `child'.fn_call_abi = child.fn_call_abi` by
    (drule ao_pass_step_function >> Cases_on `ao_transform_function_supply sp child` >> simp[] >> strip_tac >>
     drule algebraicOptSsaCmpProofsTheory.ao_transform_function_supply_fields >> strip_tac >> simp[]) >>
  `LENGTH ops' = LENGTH ops` by (qpat_assum `MAP (op_prov G') ops' = MAP (op_prov G) ops` (mp_tac o AP_TERM ``LENGTH:(num # num) option list -> num``) >> simp[]) >>
  Cases_on `F` >> simp[o2RunKeepBoundaryTheory.keep2_ghosts_def,ptrDisciplineTheory.callee_entry_taint_def,ptrDisciplineTheory.op_taint_def] >>
  Cases_on `ops` >> fs[] >> Cases_on `ops'` >> fs[] >>
  simp[callLayoutDefsTheory.invoke_memory_return_buffer_operand_def] >>
  Cases_on `child.fn_call_abi.ica_has_memory_return_buffer = SOME T` >> simp[] >>
  Cases_on `SUC (LENGTH t) = LENGTH (fn_user_param_insts child)` >> fs[]
QED

Theorem ao_pull_call:
  ^ao_in /\ ^ao_pull_at /\ i'.inst_opcode = INVOKE /\
  decode_invoke i' = SOME (nm,ops') /\
  lookup_function nm C'.ctx_functions = SOME child' /\
  eval_operands ops' t = SOME args /\ setup_callee child' args t = SOME u' /\
  enters_block child' u' t1 /\ active_inst child' j' t1 ==>
  i.inst_opcode = INVOKE /\
  ?ops child u s1 i1.
    decode_invoke i = SOME (nm,ops) /\
    lookup_function nm C.ctx_functions = SOME child /\
    eval_operands ops s = SOME args /\ setup_callee child args s = SOME u /\
    enters_block child u s1 /\ active_inst child i1 s1 /\
    ao_pull_pair C C'
      (<| cf_fn := fn; cf_inst := i; cf_state := s; cf_params := PG;
          cf_prov := G; cf_tvar := tn.t_var |> :: stk)
      (MAP (op_prov G) ops) FEMPTY (callee_entry_taint F G tn child i) child i1 s1
      (<| cf_fn := fn'; cf_inst := i'; cf_state := t; cf_params := PG';
          cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
      (MAP (op_prov G') ops') FEMPTY (callee_entry_taint F G' tn' child' i')
      child' j' t1
Proof
  strip_tac >>
  qpat_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_pull_pair_def]) >>
  drule o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_entry >> strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_lookup,ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  `i.inst_opcode = INVOKE /\ ao_same_frame s t /\ ?ops. decode_invoke i = SOME (nm,ops) /\ eval_operands ops s = SOME args` by
    (mp_tac (Q.INST [`name` |-> `fn.fn_name`] (SPEC_ALL ao_call_source_arguments)) >> impl_tac >- (simp[] >> rpt conj_tac >> fs[]) >> simp[]) >>
  pop_assum strip_assume_tac >>
  mp_tac (SPEC_ALL ao_call_child_lookup) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `?u. setup_callee child args s = SOME u` by
    (qpat_assum `wf_function child` mp_tac >> Cases_on `child.fn_blocks` >> simp_tac (srw_ss()) [wf_function_def,fn_has_entry_def,setup_callee_def] >> fs[]) >>
  pop_assum strip_assume_tac >>
  qpat_assum `setup_callee child args s = SOME u` (assume_tac o MATCH_MP setup_callee_fn_entry_state) >>
  `?truthy1 flipped1 g1 supply1 cs1. ao_fn_image C child u child' truthy1 flipped1 g1 supply1 cs1` by
    (mp_tac (Q.INST [`name` |-> `nm`,`fn` |-> `child`,`fn'` |-> `child'`,`s0` |-> `u`] (SPEC_ALL ao_fn_image_exists)) >> impl_tac >- asm_rewrite_tac[] >> simp[]) >>
  pop_assum strip_assume_tac >>
  drule_all_then strip_assume_tac ao_call_entry_image >>
  `execution_frame t = execution_frame s` by
    (qpat_assum `ao_same_frame s t` mp_tac >> simp_tac (srw_ss()) [algebraicOptFoldStepScratchTheory.ao_same_frame_def,state_equiv_frame,state_frame_def,execution_frame_def,venom_state_component_equality]) >>
  `u' = u` by
    (mp_tac (Q.INST [`f` |-> `child`,`g` |-> `child'`,`s'` |-> `t`] (SPEC_ALL setup_callee_execution_frame)) >> asm_rewrite_tac[] >> simp[]) >>
  qpat_x_assum `u' = u` SUBST_ALL_TAC >>
  qpat_x_assum `!j' t1. enters_block child' u t1 /\ _ ==> _` (qspecl_then [`j'`,`t1`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  drule_all_then strip_assume_tac ao_call_ghosts >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`ops`,`child`,`u`,`u`,`i1`] >> asm_rewrite_tac[] >>
  mp_tac (Q.INST [`bb1` |-> `bb'`,`m1` |-> `m'`,`post1` |-> `post'`]
    (SPEC_ALL ao_call_pair)) >>
  impl_tac >- (simp[] >> rpt conj_tac >> fs[DISJ_ASSOC] >> first_assum ACCEPT_TAC) >>
  simp[]
QED

(* An INVOKE's outputs are not flipped. *)
Theorem ao_invoke_output_kept:
  ^ao_in /\ lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fn_entry_state fn s0 /\
  ao_fn_image C fn s0 fn' truthy flipped g supply cs /\
  frame_reach C fn s0 i s /\ i.inst_opcode = INVOKE /\
  step_inst fuel C i s = OK s' /\ MEM x i.inst_outputs ==>
  x NOTIN flipped
Proof
  strip_tac >> spose_not_then assume_tac >>
  qpat_assum `lookup_function fn.fn_name C.ctx_functions = SOME fn`
    (assume_tac o MATCH_MP venomInstTheory.lookup_function_MEM) >>
  `wf_ssa fn` by
    (qpat_assum `EVERY (o2_fn_row_djmp_inv j) C.ctx_functions`
       (qspec_then `fn` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     Cases_on `j = 4` >> fs[MEM, o2_fn_row_djmp_inv_def, o2_fn_row_def]) >>
  `wf_function fn` by
    (qpat_assum `o1_ctx_shape_at ShapeO2 C`
       (qspec_then `fn` mp_tac o cj 3 o REWRITE_RULE
         [fnScheduleContextShapeTheory.o1_ctx_shape_at_components, EVERY_MEM]) >>
     impl_tac >- first_assum ACCEPT_TAC >> simp[o1_fn_shape_at_components]) >>
  qabbrev_tac `f0 = ao_offset_function fn` >>
  `ssa_form f0` by
    (mp_tac (Q.SPECL [`fn`, `f0`] algebraicOptOffsetProofsTheory.ao_offset_function_ssa) >>
     impl_tac >- asm_simp_tac std_ss [Abbr `f0`] >> simp[wf_ssa_def]) >>
  drule frame_reach_active >> disch_then (assume_tac o MATCH_MP active_inst_mem_fn_insts) >>
  `fn_insts f0 = MAP ao_handle_offset_inst (fn_insts fn)` by
    simp[Abbr `f0`, algebraicOptMainShapeProofsTheory.ao_offset_function_insts] >>
  `MEM i (fn_insts f0)` by
    (simp[MEM_MAP] >>
     qexists_tac `i` >> simp[algebraicOptDefsTheory.ao_handle_offset_inst_def]) >>
  qpat_assum `ao_place_inv C f0 s0 truthy flipped [] g supply`
    (qspec_then `x` mp_tac o cj 5 o REWRITE_RULE
      [algebraicOptFoldStepScratchTheory.ao_place_inv_def]) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  rename1 `is_comparator owner.inst_opcode` >>
  `owner = i` by
    (mp_tac (Q.SPECL [`f0`, `owner`, `i`, `x`] ssa_unique_output) >>
     ASM_REWRITE_TAC[]) >>
  qpat_x_assum `owner = i` SUBST_ALL_TAC >>
  qpat_x_assum `is_comparator i.inst_opcode` mp_tac >>
  simp[passSharedDefsTheory.is_comparator_def]
QED

Triviality ao_pull_callee_intret:
  ^ao_in /\ ^ao_pull_at /\ step_inst fuel C' i' t = IntRet ret e' ==>
  ?fuel0 e. step_inst fuel0 C i s = IntRet ret e /\ execution_frame e = execution_frame e'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_pull_pair_def]) >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `active_inst fn i s` by (drule o1LowerDloadGhostTheory.frame_reachable_active_inst >> simp[]) >>
  `MEM i (fn_insts fn)` by (drule active_inst_mem_fn_insts >> simp[]) >>
  `o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row_djmp_inv j fn` by
    (qpat_assum `o1_ctx_shape_at ShapeO2 C`
       (mp_tac o Q.SPEC `fn` o cj 3 o PURE_REWRITE_RULE [o1_ctx_shape_at_def, EVERY_MEM]) >>
     qpat_assum `EVERY (o2_fn_row_djmp_inv j) C.ctx_functions`
       (mp_tac o Q.SPEC `fn` o PURE_REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ all_reachable fn /\ no_dret fn` by
    fs[o1_fn_shape_at_def, o2_fn_row_djmp_inv_def, o2_fn_row_def, MEM] >>
  `inst_wf i` by
    (qpat_assum `MEM i (fn_insts fn)`
       (qx_choose_then `body_bb` strip_assume_tac o MATCH_MP venomFnInstsProofsTheory.fn_insts_mem_block) >>
     qpat_assum `fn_inst_wf fn`
       (mp_tac o Q.SPEC `i` o Q.SPEC `body_bb` o PURE_REWRITE_RULE [fn_inst_wf_def]) >> simp[]) >>
  mp_tac (SIMP_RULE (srw_ss()) [] (Q.INST [`lbl` |-> `s.vs_current_bb`, `idx` |-> `s.vs_inst_idx`,
      `c` |-> `front ++ m::post`] ao_pull_current_chunk)) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  disch_then strip_assume_tac >>
  `is_terminator i'.inst_opcode` by
    (drule o1ContractSimplifyCfgSrcFrameTheory.step_inst_intret_opcodes >>
     simp[MEM] >> strip_tac >> simp[is_terminator_def]) >>
  `is_terminator m.inst_opcode` by
    (qpat_assum `i' = ao_post_flip_cmp_inst m` (fn eq =>
       qpat_assum `is_terminator i'.inst_opcode`
         (ACCEPT_TAC o REWRITE_RULE [eq, algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape]))) >>
  `m.inst_opcode <> INVOKE /\ i'.inst_opcode <> INVOKE` by
    simp[venomExecProofsTheory.is_terminator_not_invoke] >>
  `is_terminator i.inst_opcode /\ front = [] /\ post = [] /\ m.inst_id = i.inst_id` by
    (qpat_assum `ao_place _ _ _ _ _ _ _`
       (fn th => let val a = PURE_REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_def] th
                 in map_every mp_tac [cj 4 a, cj 5 a, cj 7 a] end) >>
     Cases_on `front` >> Cases_on `post` >>
     simp[EVERY_MEM, algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape]) >>
  fs[algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_def] >>
  `step_inst fuel C m t = IntRet ret e'` by
    (qpat_assum `i' = ao_post_flip_cmp_inst m` SUBST_ALL_TAC >>
     fs[step_inst_non_invoke, algebraicOptComposeProofsTheory.ao_post_flip_cmp_base]) >>
  `ao_handle_offset_inst i = i` by
    (drule terminator_opcode_cases >> strip_tac >> simp[algebraicOptDefsTheory.ao_handle_offset_inst_def]) >>
  `MEM m (fn_insts g) /\ MEM i (fn_insts (ao_offset_function fn))` by
    (conj_tac >-
      (irule venomFnInstsProofsTheory.MEM_fn_insts >> qexists_tac `b` >> simp[MEM_FLAT] >>
       conj_tac >- (irule venomExecProofsTheory.lookup_block_MEM >> goal_assum drule) >>
       qexists_tac `[m]` >> simp[MEM_EL] >> qexists_tac `s.vs_inst_idx` >> simp[]) >>
     simp[fn_insts_def, algebraicOptMainShapeProofsTheory.ao_offset_blocks_insts, MEM_MAP] >>
     qexists_tac `i` >> fs[fn_insts_def]) >>
  `m.inst_opcode = i.inst_opcode` by
    (qsuff_tac `m = i \/ ?dfg. m = ao_resolve_iszero_inst
        (ao_live_targets dfg (ao_compute_fn_iszero_targets (ao_offset_function fn))) i`
     >- (disch_then (DISJ_CASES_THEN2 SUBST1_TAC (qx_choose_then `dfg` SUBST1_TAC)) >>
         simp[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields]) >>
     qpat_assum `!u v. MEM u _ /\ MEM v _ /\ v.inst_id = u.inst_id /\ u.inst_opcode <> SHL /\ _ ==> _`
       (qspecl_then [`i`, `m`] mp_tac) >>
     qpat_assum `is_terminator i.inst_opcode` (mp_tac o MATCH_MP (SPEC_ALL terminator_opcode_cases)) >>
     strip_tac >> simp[]) >>
  `MEM i.inst_opcode [RET; RETFMP; DRET]` by
    (qpat_assum `step_inst fuel C m t = IntRet ret e'`
       (mp_tac o MATCH_MP o1ContractSimplifyCfgSrcFrameTheory.step_inst_intret_opcodes) >> simp[]) >>
  `i.inst_opcode <> DRET` by fs[dretDesugarDefsTheory.no_dret_def] >>
  `fn_entry_state fn s0` by
    (irule o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_entry >> goal_assum drule) >>
  `o2_label_positions_ok i` by
    (drule o1_fn_shape_at_o2_label_positions_ok >> simp[EVERY_MEM]) >>
  `i.inst_operands <> []` by
    (`retpc_shape_ok fn /\ reachable_fn fn = fn` by
       fs[o1_fn_shape_at_def, fn_shape_ok_at_def, o1ContractMakeSsaPtrOkTheory.mssa_reachable_fn_identity] >>
     qpat_assum `retpc_shape_ok fn`
       (mp_tac o Q.SPEC `i` o cj 1 o PURE_REWRITE_RULE [retpc_shape_ok_def]) >>
     simp[] >> strip_tac >> simp[]) >>
  `i.inst_opcode <> INVOKE` by simp[is_terminator_not_invoke] >>
  `EVERY (\op. ~is_label_operand op) i.inst_operands` by
    (qpat_x_assum `o2_label_positions_ok i` mp_tac >>
     qpat_assum `MEM i.inst_opcode [RET; RETFMP; DRET]` (strip_assume_tac o REWRITE_RULE [MEM]) >>
     simp[Once o2_label_positions_ok_def] >> simp[Once label_positions_ok_def]) >>
  `IS_SOME (eval_operands i.inst_operands s)` by
    (simp[eval_operands_IS_SOME_EVERY, EVERY_MEM] >> gen_tac >> disch_tac >>
     rename1 `MEM op i.inst_operands` >>
     qpat_assum `EVERY (\op. ~is_label_operand op) i.inst_operands`
       (mp_tac o Q.SPEC `op` o REWRITE_RULE [EVERY_MEM]) >>
     Cases_on `op` >> simp[eval_operand_def, stackPlanTypesTheory.is_label_operand_def, lookup_var_def, FLOOKUP_DEF] >>
     `i.inst_opcode <> PHI` by (irule is_terminator_not_phi >> simp[]) >>
     drule_all o1ContractSueTheory.sue_frame_reach_operand_defined >> simp[]) >>
  drule_all ao_frame_source_prefix >> disch_then (qspec_then `0` mp_tac) >>
  disch_then (qx_choosel_then [`n`, `fuel0`] strip_assume_tac) >>
  `ao_source_prefix C (ao_offset_function fn) s0 n fuel0 F s` by
    simp[algebraicOptFoldStepScratchTheory.ao_offset_source_prefix] >>
  `!err. step_inst fuel0 C i s <> Error err` by
    (gen_tac >> irule requestCutPrimitiveReadyTheory.cover_noninvoke_noerror >>
     qpat_assum `IS_SOME (eval_operands i.inst_operands s)`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [eval_operands_IS_SOME_EVERY, EVERY_MEM]) >>
     qpat_assum `MEM i.inst_opcode [RET; RETFMP; DRET]` (strip_assume_tac o REWRITE_RULE [MEM]) >>
     simp[MEM, label_positions_ok_def]) >>
  `lift_result (\u v. ao_same_frame u v /\
      !x. MEM x i.inst_outputs ==> ao_value_rel truthy flipped x (lookup_var x u) (lookup_var x v))
     (execution_equiv UNIV) (execution_equiv UNIV)
     (step_inst fuel0 C i s) (ao_cmp_exec_chunk fuel0 C [m] t)` by
    (qpat_assum `ao_place _ _ _ _ _ _ _`
       (mp_tac o last o CONJUNCTS o PURE_REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_def]) >>
     disch_then (qspecl_then [`n`, `fuel0`, `s`, `t`] mp_tac) >> simp[]) >>
  `step_inst_base m t = IntRet ret e'` by fs[step_inst_non_invoke] >>
  qexists_tac `fuel0` >>
  qpat_x_assum `lift_result _ _ _ _ _` mp_tac >>
  qpat_x_assum `!err. step_inst fuel0 C i s <> Error err` mp_tac >>
  simp[algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_single, step_inst_non_invoke] >>
  Cases_on `step_inst_base i s` >> simp[lift_result_def, execution_equiv_def]
QED

Triviality ao_pull_saved_invoke:
  ao_fn_image C fn s0 fn' truthy flipped g supply cs /\
  lookup_block lbl (ao_offset_function fn).fn_blocks = SOME bb /\
  get_instruction bb idx = SOME (ao_handle_offset_inst i) /\
  EL idx (cs lbl) = front ++ m::post /\
  i' = ao_post_flip_cmp_inst m /\ i'.inst_opcode = INVOKE ==>
  post = [] /\ i'.inst_outputs = i.inst_outputs
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`c` |-> `front ++ m::post`] ao_pull_current_chunk)) >>
  impl_tac >- (fs[MEM] >> first_assum ACCEPT_TAC) >> strip_tac >>
  `fn_inst_ids_distinct g` by fs[algebraicOptFoldStepScratchTheory.ao_place_inv_def] >>
  mp_tac (Q.INST [`block_chunks` |-> `cs lbl`, `c` |-> `front ++ m::post`] ao_pull_chunk_members) >>
  impl_tac >- (simp[]) >> strip_tac >>
  `m.inst_opcode = INVOKE` by
    (qpat_assum `i' = ao_post_flip_cmp_inst m` SUBST_ALL_TAC >>
     fs[algebraicOptEntryScratchTheory.ao_post_flip_event_opcodes]) >>
  `m.inst_id = i.inst_id` by
    (CCONTR_TAC >> gs[EVERY_MEM, MEM_APPEND] >>
     qpat_assum `!u. MEM u (fn_insts g) /\ ~MEM u.inst_id _ ==> _`
       (qspec_then `m` mp_tac) >> simp[]) >>
  qpat_assum `ao_place _ _ _ _ _ _ _`
    (fn th => let val p = PURE_REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_def] th
              in map_every mp_tac [cj 6 p, cj 7 p] end) >>
  simp[algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape,
       algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape] >>
  Cases_on `post` >-
    (fs[ALL_DISTINCT_APPEND, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  strip_tac >> strip_tac >> fs[LAST_APPEND] >>
  `MEM (LAST (h::t)) (h::t)` by simp[MEM_LAST] >>
  `MEM i.inst_id (MAP (\j. j.inst_id) (h::t))` by
    (PURE_REWRITE_TAC[MEM_MAP] >> qexists_tac `LAST (h::t)` >> BETA_TAC >>
     conj_tac >- (first_assum (ACCEPT_TAC o SYM)) >> first_assum ACCEPT_TAC) >>
  fs[ALL_DISTINCT_APPEND]
QED

Triviality ao_pull_return_bound:
  ^ao_in /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (f::stk) PG G tn fn i s /\
  ~decode_stop G tn fn s /\
  ao_pull_pair C C' (f::stk) PG G tn fn i s (f'::stk') PG' G' tn' fn' i' t /\
  step_inst fuel C' i' t = IntRet ret e' /\
  bind_outputs f'.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f'.cf_state e')) = SOME t1 ==>
  ?fuel0 e s1.
    step_inst fuel0 C i s = IntRet ret e /\
    execution_frame e = execution_frame e' /\
    f'.cf_inst.inst_outputs = f.cf_inst.inst_outputs /\
    bind_outputs f.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state f.cf_state e)) = SOME s1 /\
    ?k. step_inst k C f.cf_inst f.cf_state = OK s1
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`stk` |-> `f::stk`, `stk'` |-> `f'::stk'`] ao_pull_callee_intret)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`fuel0`, `e`] strip_assume_tac) >>
  qpat_x_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [ao_pull_pair_def]) >>
  `f'.cf_inst.inst_opcode = INVOKE` by
    (qpat_assum `EVERY _ (f'::stk')`
       (ACCEPT_TAC o CONJUNCT1 o SIMP_RULE (srw_ss()) [])) >>
  qpat_assum `o1ContractSimplifyCfgSrcFrame$scfg_root_history C (f::stk) rs fn s0`
    (strip_assume_tac o MATCH_MP o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_cons) >>
  qpat_x_assum `rs = cr::rest` SUBST_ALL_TAC >>
  qpat_x_assum `LIST_REL _ (ZIP _) _`
    (fn th => let val (images, facts) =
       List.partition (is_exists o concl) (CONJUNCTS (SIMP_RULE (srw_ss()) [] th))
     in map_every assume_tac facts >>
        qx_choosel_then [`ct`, `cf`, `cg`, `c_supply`, `c_cs`, `ck`, `cbb`,
          `cfront`, `cm`, `cpost`, `ct0`] strip_assume_tac (List.last images)
     end) >>
  `f'.cf_inst.inst_outputs = f.cf_inst.inst_outputs` by
    (mp_tac (SIMP_RULE (srw_ss()) [] (Q.INST [`fn` |-> `f.cf_fn`, `fn'` |-> `f'.cf_fn`,
       `s0` |-> `cr`, `i` |-> `f.cf_inst`, `i'` |-> `f'.cf_inst`,
       `lbl` |-> `f.cf_state.vs_current_bb`, `idx` |-> `f.cf_state.vs_inst_idx`,
       `truthy` |-> `ct`, `flipped` |-> `cf`, `g` |-> `cg`, `supply` |-> `c_supply`,
       `cs` |-> `c_cs`, `bb` |-> `cbb`, `front` |-> `cfront`, `m` |-> `cm`,
       `post` |-> `cpost`]
       ao_pull_saved_invoke)) >>
     impl_tac >- (RULE_ASSUM_TAC (REWRITE_RULE [MEM]) >> ASM_REWRITE_TAC[] >> simp[]) >> simp[]) >>
  `LENGTH f.cf_inst.inst_outputs = LENGTH ret.iret_values` by
    (qpat_assum `f'.cf_inst.inst_outputs = f.cf_inst.inst_outputs` (fn eq =>
       qpat_assum `bind_outputs f'.cf_inst.inst_outputs _ _ = SOME t1`
         (mp_tac o PURE_REWRITE_RULE [eq])) >> simp[bind_outputs_def, AllCaseEqs()]) >>
  Cases_on `bind_outputs f.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state f.cf_state e))`
  >- fs[bind_outputs_def] >>
  rename1 `bind_outputs _ _ _ = SOME resumed` >>
  `MEM fn C.ctx_functions` by
    (irule venomInstTheory.lookup_function_MEM >> goal_assum drule) >>
  `wf_function fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  qexistsl_tac [`fuel0`, `e`, `resumed`] >> ASM_REWRITE_TAC[] >>
  match_mp_tac (Q.SPECL [`fn`, `f.cf_inst`, `nm`, `ops`, `C`, `args`, `f.cf_state`,
    `s0`, `i`, `s`, `fuel0`, `ret`, `e`, `resumed`]
      o1ContractSimplifyCfgSrcFrameTheory.scfg_rooted_invoke_return_step) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality ao_pull_return_related:
  ao_same_frame s t /\ execution_frame e = execution_frame e' /\
  ALL_DISTINCT outs /\ (!x. MEM x outs ==> x NOTIN flipped) /\
  (!x. MEM x names ==> ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t)) /\
  bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state s e)) = SOME s1 /\
  bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state t e')) = SOME t1 ==>
  ao_same_frame s1 t1 /\
  (!x. MEM x names ==> ao_value_rel truthy flipped x (lookup_var x s1) (lookup_var x t1))
Proof
  strip_tac >> conj_tac
  >- (qpat_assum `bind_outputs _ _ _ = SOME s1`
        (assume_tac o MATCH_MP algebraicOptMainCallProofsTheory.ao_main_bind_outputs_frame) >>
      qpat_assum `bind_outputs _ _ _ = SOME t1`
        (assume_tac o MATCH_MP algebraicOptMainCallProofsTheory.ao_main_bind_outputs_frame) >>
      fs[algebraicOptFoldStepScratchTheory.ao_same_frame_def, state_equiv_def,
         execution_equiv_def, execution_frame_def, merge_callee_state_def,
         venom_state_component_equality] >>
      Cases_on `ret.iret_adopt_fmp` >> fs[adopt_return_fmp_def]) >>
  gen_tac >> disch_tac >> Cases_on `MEM x outs`
  >- (qpat_assum `!x. MEM x outs ==> _` (drule_then assume_tac) >>
      qpat_assum `MEM x outs` (strip_assume_tac o PURE_REWRITE_RULE [MEM_EL]) >>
      map_every (fn (before_bind,resumed) => mp_tac (Q.SPECL
        [`outs`, `ret.iret_values`, before_bind, resumed, `n`] tailMergeStepTheory.bind_outputs_lookup_position))
        [(`adopt_return_fmp ret (merge_callee_state s e)`, `s1`),
         (`adopt_return_fmp ret (merge_callee_state t e')`, `t1`)] >>
      fs[algebraicOptFoldStepScratchTheory.ao_value_rel_def]) >>
  map_every (fn (before_bind,resumed) => mp_tac (Q.SPECL
    [`outs`, `ret.iret_values`, before_bind, resumed, `x`] tailMergeStepTheory.bind_outputs_lookup_outside))
    [(`adopt_return_fmp ret (merge_callee_state s e)`, `s1`),
     (`adopt_return_fmp ret (merge_callee_state t e')`, `t1`)] >>
  Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def, lookup_var_def] >>
  fs[adopt_return_fmp_def, merge_callee_state_def, lookup_var_def]
QED

Triviality ao_pull_return_ghosts:
  keep2_ghosts fn fn' G (entry_taint with t_var := v) G' (entry_taint with t_var := v') /\
  tn' with t_var := FEMPTY = tn with t_var := FEMPTY ==>
  keep2_ghosts fn fn' (DRESTRICT G (COMPL (set outs)))
    (tn with t_var := DRESTRICT v (COMPL (set outs)))
    (DRESTRICT G' (COMPL (set outs)))
    (tn' with t_var := DRESTRICT v' (COMPL (set outs)))
Proof
  simp[o2RunKeepBoundaryTheory.keep2_ghosts_def, op_taint_def, var_taint_def, FLOOKUP_DRESTRICT] >>
  strip_tac >> rpt conj_tac >> rpt gen_tac >> rpt IF_CASES_TAC >> fs[]
QED

Triviality ao_pull_return_cursor:
  ALL_DISTINCT (fn_labels g) /\
  lookup_block t1.vs_current_bb g.fn_blocks = SOME b /\
  b.bb_instructions = FLAT block_chunks /\ SUC n < LENGTH block_chunks /\
  EL n block_chunks = front ++ [m] /\ EL (SUC n) block_chunks = next::remaining /\
  u.vs_inst_idx = LENGTH (FLAT (TAKE n block_chunks)) /\
  ao_cmp_exec_chunk k C front u = OK t /\
  active_inst (ao_post_flip_cmp_function g) j' (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  j' = ao_post_flip_cmp_inst next /\ SUC t.vs_inst_idx = LENGTH (FLAT (TAKE (SUC n) block_chunks))
Proof
  strip_tac >>
  `SUC t.vs_inst_idx = LENGTH (FLAT (TAKE (SUC n) block_chunks))` by
    (drule algebraicOptCmpBlockProofsTheory.ao_cmp_exec_chunk_index >>
     asm_simp_tac (srw_ss() ++ ARITH_ss)
       [rich_listTheory.TAKE_SUC_BY_TAKE, SNOC_APPEND, FLAT_APPEND, LENGTH_APPEND]) >>
  conj_tac >-
    (mp_tac (Q.INST [`fn` |-> `ao_post_flip_cmp_function g`, `inst` |-> `j'`,
       `s` |-> `t1 with vs_inst_idx := SUC t.vs_inst_idx`] lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
     fs[algebraicOptDefsTheory.ao_post_flip_cmp_function_def,
       passSimulationPropsTheory.lookup_block_map, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF] >> strip_tac >>
     `FLAT block_chunks = FLAT (TAKE (SUC n) block_chunks) ++ next::(remaining ++ FLAT (DROP (SUC (SUC n)) block_chunks))` by
       (mp_tac (Q.ISPECL [`SUC n`, `block_chunks : instruction list list`] TAKE_DROP_SUC) >>
        impl_tac >- simp[] >>
        disch_then (mp_tac o AP_TERM ``FLAT : instruction list list -> instruction list`` o SYM) >>
        simp[FLAT_APPEND, APPEND_ASSOC]) >>
     qpat_assum `get_instruction _ _ = SOME j'` mp_tac >>
     fs[get_instruction_def, AllCaseEqs(), MAP_APPEND, EL_APPEND_EQN]) >>
  first_assum ACCEPT_TAC
QED

Triviality ao_pull_return_front:
  ^ao_in /\ lookup_function name C.ctx_functions = SOME fn /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  fn' = ao_post_flip_cmp_function g /\
  ao_place C (ao_offset_function fn) s0 (ao_value_rel truthy flipped) bb
    (ao_handle_offset_inst i) (front ++ [m]) /\
  (!u. MEM u (front ++ [m]) ==> MEM u (fn_insts g)) /\
  EVERY (\u. u.inst_id <> i.inst_id /\
    ~MEM u.inst_id (MAP (\q. q.inst_id) (fn_insts (ao_offset_function fn)))) front /\
  ssa_form g /\ ao_cmp_exec_chunk k C front t0 = OK t ==>
  ao_same_frame t0 t /\
  (!x. MEM x (fn_ir_vars (ao_offset_function fn)) ==> lookup_var x t = lookup_var x t0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >-
    (irule ao_pull_replay_frame >> goal_assum drule >> simp[EVERY_MEM] >>
     rpt strip_tac >> rename1 `MEM q front` >>
     `MEM (ao_post_flip_cmp_inst q) (fn_insts fn')` by
       (simp[algebraicOptSsaCmpProofsTheory.ao_post_cmp_function_insts, MEM_MAP] >>
        qexists_tac `q` >> simp[] >> first_x_assum irule >> simp[MEM_APPEND]) >>
     mp_tac (BETA_RULE (Q.INST [`u` |-> `ao_post_flip_cmp_inst q`] ao_inserted_opcodes)) >>
     impl_tac >-
       (`MAP (\i. i.inst_id) (fn_insts (ao_offset_function fn)) = MAP (\i. i.inst_id) (fn_insts fn)` by
          simp[algebraicOptMainShapeProofsTheory.ao_offset_function_ids_outputs] >>
        fs[EVERY_MEM, algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape]) >>
     strip_tac >> irule ao_pull_plain_step_frame >>
     qexistsl_tac [`C`, `k`, `ao_post_flip_cmp_inst q`] >>
     `(ao_post_flip_cmp_inst q).inst_opcode <> INVOKE` by fs[MEM] >>
     fs[algebraicOptEntryScratchTheory.ao_post_flip_event_opcodes] >>
     fs[MEM, step_inst_non_invoke, algebraicOptComposeProofsTheory.ao_post_flip_cmp_base]) >>
  rpt strip_tac >> irule algebraicOptFoldStepScratchTheory.ao_chunk_lookup_frame >>
  goal_assum drule >> simp[EVERY_MEM] >>
  rpt strip_tac >> rename1 `MEM q front` >>
  mp_tac (Q.INST [`R` |-> `ao_value_rel truthy flipped`, `m` |-> `q`, `c` |-> `front ++ [m]`]
    ao_pull_inserted_outputs) >>
  impl_tac >- (fs[MEM_APPEND, EVERY_MEM] >> first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `x` mp_tac) >> simp[]
QED

Theorem ao_pull_return:
  ^ao_in /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (f::stk) PG G tn fn i s /\
  ~decode_stop G tn fn s /\
  ao_pull_pair C C' (f::stk) PG G tn fn i s (f'::stk') PG' G' tn' fn' i' t /\
  step_inst fuel C' i' t = IntRet ret e' /\
  bind_outputs f'.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f'.cf_state e')) = SOME t1 /\
  active_inst f'.cf_fn j' (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) ==>
  ?fuel0 e s1 i1.
    step_inst fuel0 C i s = IntRet ret e /\
    bind_outputs f.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state f.cf_state e)) = SOME s1 /\
    active_inst f.cf_fn i1 (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
    ao_pull_pair C C'
      stk f.cf_params (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
      (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      f.cf_fn i1 (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
      stk' f'.cf_params
      (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
      (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
      f'.cf_fn j' (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE ao_pull_return_bound) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`fuel0`, `e`, `s1`] strip_assume_tac) >>
  rename1 `step_inst callfuel C f.cf_inst f.cf_state = OK s1` >>
  qpat_x_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [ao_pull_pair_def]) >>
  `f'.cf_inst.inst_opcode = INVOKE` by
    (qpat_assum `EVERY _ (f'::stk')` (ACCEPT_TAC o CONJUNCT1 o SIMP_RULE (srw_ss()) [])) >>
  qpat_assum `o1ContractSimplifyCfgSrcFrame$scfg_root_history C (f::stk) rs fn s0`
    (strip_assume_tac o MATCH_MP o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_cons) >>
  qpat_x_assum `rs = cr::rest` SUBST_ALL_TAC >>
  qpat_x_assum `LIST_REL _ (ZIP _) _`
    (fn th => let val (images,facts) = List.partition (is_exists o concl) (CONJUNCTS (SIMP_RULE (srw_ss()) [] th))
     in map_every assume_tac facts >>
        qx_choosel_then [`ct`, `cf`, `cg`, `csupply`, `ccs`, `ck`, `cbb`, `cfront`, `cm`, `cpost`, `ct0`]
          strip_assume_tac (List.last images)
     end) >>
  qabbrev_tac `lbl = f.cf_state.vs_current_bb` >>
  qabbrev_tac `n = f.cf_state.vs_inst_idx` >>
  `ao_fn_image C f.cf_fn cr f'.cf_fn ct cf cg csupply ccs /\
   lookup_block lbl (ao_offset_function f.cf_fn).fn_blocks = SOME cbb` by
    (fs[MEM, Abbr `lbl`] >> first_assum ACCEPT_TAC) >>
  `cpost = []` by
    (mp_tac (BETA_RULE (Q.INST [`fn` |-> `f.cf_fn`, `fn'` |-> `f'.cf_fn`, `s0` |-> `cr`,
       `truthy` |-> `ct`, `flipped` |-> `cf`, `g` |-> `cg`, `supply` |-> `csupply`,
       `cs` |-> `ccs`, `bb` |-> `cbb`, `front` |-> `cfront`, `m` |-> `cm`,
       `post` |-> `cpost`, `idx` |-> `n`, `i` |-> `f.cf_inst`, `i'` |-> `f'.cf_inst`] ao_pull_saved_invoke)) >>
     (impl_tac >- (fs[MEM, Abbr `lbl`, Abbr `n`] >> first_assum ACCEPT_TAC) >> simp[])) >>
  qpat_x_assum `cpost = []` SUBST_ALL_TAC >>
  `lookup_function f.cf_fn.fn_name C.ctx_functions = SOME f.cf_fn /\ fn_entry_state f.cf_fn cr` by
    (qpat_assum `o1ContractSimplifyCfgSrcFrame$scfg_root_history C stk rest f.cf_fn cr`
       (fn th => map_every (mp_tac o C MATCH_MP th)
         [o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_lookup,
          o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_entry]) >>
     rpt strip_tac >> drule lookup_function_selected_name >> simp[]) >>
  `MEM f.cf_fn C.ctx_functions` by (irule lookup_function_MEM >> goal_assum drule) >>
  `wf_function f.cf_fn /\ ssa_form f.cf_fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def,
    o2_fn_row_djmp_inv_def, o2_fn_row_def, wf_ssa_def, EVERY_MEM, MEM] >>
  `active_inst f.cf_fn f.cf_inst f.cf_state` by (irule frame_reach_active >> goal_assum drule) >>
  `~is_terminator f.cf_inst.inst_opcode` by simp[is_terminator_def] >>
  `s1.vs_current_bb = lbl` by
    (qpat_assum `bind_outputs _ _ _ = SOME s1` (mp_tac o MATCH_MP o1ContractSimplifyCfgSrcFrameTheory.scfg_return_control) >> simp[Abbr `lbl`]) >>
  `?i1. active_inst f.cf_fn i1 (s1 with vs_inst_idx := SUC n)` by
    (mp_tac (Q.INST [`fn` |-> `f.cf_fn`, `inst` |-> `f.cf_inst`, `s` |-> `f.cf_state`,
       `fuel` |-> `callfuel`, `ctx` |-> `C`, `s'` |-> `s1`] fnFrameRequestPrefixTheory.active_inst_next_nonterminator) >>
     simp[Abbr `n`]) >>
  `frame_reach C f.cf_fn cr i1 (s1 with vs_inst_idx := SUC n)` by
    (simp[Abbr `n`] >> irule frame_reach_next >> simp[] >> qexistsl_tac [`callfuel`, `f.cf_inst`] >> simp[]) >>
  `?bs. lookup_block lbl f.cf_fn.fn_blocks = SOME bs /\
        cbb.bb_instructions = MAP ao_handle_offset_inst bs.bb_instructions /\
        SUC n < LENGTH cbb.bb_instructions /\ get_instruction cbb (SUC n) = SOME (ao_handle_offset_inst i1)` by
    (mp_tac (Q.INST [`fn` |-> `f.cf_fn`, `inst` |-> `i1`, `s` |-> `s1 with vs_inst_idx := SUC n`]
       lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
     fs[wf_function_def, algebraicOptOffsetProofsTheory.ao_offset_lookup_block, AllCaseEqs(),
        get_instruction_def] >> strip_tac >> fs[EL_MAP]) >>
  mp_tac (BETA_RULE (Q.INST [`fn` |-> `f.cf_fn`, `fn'` |-> `f'.cf_fn`, `s0` |-> `cr`,
    `truthy` |-> `ct`, `flipped` |-> `cf`, `g` |-> `cg`, `supply` |-> `csupply`, `cs` |-> `ccs`,
    `bb` |-> `cbb`, `idx` |-> `n`, `i` |-> `f.cf_inst`, `c` |-> `cfront ++ [cm]`] ao_pull_current_chunk)) >>
  impl_tac >- (fs[MEM, Abbr `lbl`, Abbr `n`] >> first_assum ACCEPT_TAC) >> strip_tac >>
  `LIST_REL (\i c. ao_place C (ao_offset_function f.cf_fn) cr (ao_value_rel ct cf) cbb i c /\
       (LAST c).inst_id = i.inst_id) cbb.bb_instructions (ccs lbl)` by (first_x_assum drule_all >> simp[]) >>
  `SUC n < LENGTH (ccs lbl) /\ ?cm1 ctail. EL (SUC n) (ccs lbl) = cm1::ctail` by
    (qpat_assum `LIST_REL _ cbb.bb_instructions (ccs lbl)` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
     strip_tac >> simp[] >> Cases_on `EL (SUC n) (ccs lbl)` >> simp[] >>
     first_x_assum (qspec_then `SUC n` mp_tac) >> simp[algebraicOptFoldStepScratchTheory.ao_place_def]) >>
  `ALL_DISTINCT (fn_labels cg)` by
    (fs[algebraicOptFoldStepScratchTheory.ao_place_inv_def, algebraicOptFoldStepScratchTheory.ao_fold_shape_def] >>
     `fn_labels f.cf_fn = fn_labels cg` by
       (qpat_assum `LIST_REL (\b0 b. b.bb_label = b0.bb_label) _ cg.fn_blocks`
          (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN, LENGTH_MAP]) >>
        simp[MAP_EQ_LIST_REL, fn_labels_def, LIST_REL_EL_EQN] >>
        rpt strip_tac >> first_x_assum (qspec_then `n'` mp_tac) >> simp[EL_MAP]) >>
     fs[wf_function_def, fn_labels_def]) >>
  `fn_inst_ids_distinct cg /\ ssa_form cg` by fs[algebraicOptFoldStepScratchTheory.ao_place_inv_def] >>
  rename1 `block_g.bb_instructions = FLAT (ccs lbl)` >>
  mp_tac (Q.INST [`g` |-> `cg`, `b` |-> `block_g`, `block_chunks` |-> `ccs lbl`,
    `idx` |-> `n`, `c` |-> `cfront ++ [cm]`] ao_pull_chunk_members) >>
  impl_tac >- fs[Abbr `lbl`, Abbr `n`] >> strip_tac >>
  `EVERY (\u. u.inst_id <> f.cf_inst.inst_id /\
        ~MEM u.inst_id (MAP (\q. q.inst_id) (fn_insts (ao_offset_function f.cf_fn)))) cfront` by
    (qpat_assum `ao_place _ _ _ _ _ _ _`
       (mp_tac o cj 7 o PURE_REWRITE_RULE [algebraicOptFoldStepScratchTheory.ao_place_def]) >>
     qpat_assum `ALL_DISTINCT (MAP _ (cfront ++ [cm]))` mp_tac >>
     qpat_assum `EVERY _ (cfront ++ [cm])` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[ALL_DISTINCT_APPEND, MEM_MAP, EVERY_MEM,
       LAST_APPEND, algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >> metis_tac[]) >>
  mp_tac (BETA_RULE (Q.INST [`fn` |-> `f.cf_fn`, `fn'` |-> `f'.cf_fn`, `name` |-> `f.cf_fn.fn_name`,
    `i` |-> `f.cf_inst`, `truthy` |-> `ct`, `flipped` |-> `cf`, `s0` |-> `cr`,
    `g` |-> `cg`, `bb` |-> `cbb`, `front` |-> `cfront`, `m` |-> `cm`,
    `k` |-> `ck`, `t0` |-> `ct0`, `t` |-> `f'.cf_state`] ao_pull_return_front)) >>
  impl_tac >- (fs[MEM] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `ao_same_frame f.cf_state f'.cf_state` by (irule algebraicOptEntryScratchTheory.ao_entry_frame_trans >> goal_assum drule >> simp[]) >>
  `t1.vs_current_bb = lbl` by
    (qpat_assum `bind_outputs _ _ _ = SOME t1` (mp_tac o MATCH_MP o1ContractSimplifyCfgSrcFrameTheory.scfg_return_control) >>
     fs[Abbr `lbl`, algebraicOptFoldStepScratchTheory.ao_same_frame_def, state_equiv_def]) >>
  `MEM f.cf_inst (fn_insts f.cf_fn)` by (irule active_inst_mem_fn_insts >> goal_assum drule) >>
  `ALL_DISTINCT f.cf_inst.inst_outputs` by
    (mp_tac (Q.ISPECL [`\i:instruction. i.inst_outputs`, `fn_insts f.cf_fn`, `f.cf_inst`]
        venomFnInstsProofsTheory.all_distinct_flat_map_member) >> fs[ssa_form_def]) >>
  `!x. MEM x f.cf_inst.inst_outputs ==> x NOTIN cf` by
    (gen_tac >> disch_tac >> irule (BETA_RULE (Q.INST [`fn` |-> `f.cf_fn`, `fn'` |-> `f'.cf_fn`,
       `i` |-> `f.cf_inst`, `s` |-> `f.cf_state`, `s0` |-> `cr`, `flipped` |-> `cf`]
       ao_invoke_output_kept)) >> rpt (goal_assum drule ORELSE conj_tac ORELSE first_assum ACCEPT_TAC)) >>
  mp_tac (Q.INST [`s` |-> `f.cf_state`, `t` |-> `f'.cf_state`, `outs` |-> `f.cf_inst.inst_outputs`,
     `truthy` |-> `ct`, `flipped` |-> `cf`, `names` |-> `fn_ir_vars (ao_offset_function f.cf_fn)`]
       ao_pull_return_related) >>
  impl_tac >-
    (qpat_assum `f'.cf_inst.inst_outputs = f.cf_inst.inst_outputs` (fn eq =>
       qpat_assum `bind_outputs _ _ _ = SOME t1` (assume_tac o PURE_REWRITE_RULE [eq])) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> simp[]) >> strip_tac >>
  mp_tac (Q.INST [`g` |-> `cg`, `b` |-> `block_g`, `block_chunks` |-> `(ccs : string -> instruction list list) lbl`,
     `n` |-> `n`, `m` |-> `cm`, `front` |-> `cfront`, `u` |-> `ct0`, `k` |-> `ck`,
     `t` |-> `f'.cf_state`, `next` |-> `cm1`, `remaining` |-> `ctail`] ao_pull_return_cursor) >>
  impl_tac >- fs[Abbr `n`, Abbr `lbl`] >> strip_tac >>
  qexistsl_tac [`fuel0`, `e`, `s1`, `i1`] >> ASM_REWRITE_TAC[] >>
  PURE_REWRITE_TAC [ao_pull_pair_def, ZIP, LIST_REL_def] >> simp[] >> conj_tac >- fs[] >>
  qexistsl_tac [`rest`, `cr`] >> simp[] >> conj_tac >- fs[Abbr `lbl`, Abbr `n`] >>
  conj_tac >-
    (irule ao_pull_return_ghosts >> fs[]) >>
  qexistsl_tac [`ct`, `cf`, `cg`, `csupply`, `ccs`, `ck`, `[]`, `cm1`, `ctail`,
      `t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx`] >>
  fs[algebraicOptFoldStepScratchTheory.ao_same_frame_def, state_equiv_def,
     algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_def, lookup_var_def,
     execution_equiv_def, execution_frame_def] >> first_assum ACCEPT_TAC
QED

(* The pair ties the target's instruction to i, so the pairing is trivial. *)
Theorem ao_guard_pulls_back:
  ^ao_in ==>
  stop_transfer_prefix (\G tn fn i s. ~decode_stop G tn fn s)
    vs C (\i j. T) (\fn i. F) (ao_pull_pair C C')
Proof
  cheat
QED

val ao_pull_target = ``
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ao_pull_pair C C')``;

val ao_pull_close = ``
  !stk PG G tn fn i s stk' PG' G' tn' fn' i' t.
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
      stk PG G tn fn i s /\ active_inst fn' i' t /\
    ao_pull_pair C C' stk PG G tn fn i s stk' PG' G' tn' fn' i' t ==>
    pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
      (ao_pull_pair C C') stk' PG' G' tn' fn' i' t``;

Theorem ao_pull_entry:
  ^ao_in /\ C'.ctx_entry = SOME name /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  fn_entry_label fn' = SOME lbl /\
  enters_block fn'
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) t /\
  active_inst fn' i' t ==>
  ?fn i s.
    C.ctx_entry = SOME name /\
    lookup_function name C.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\
    enters_block fn
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) s /\
    active_inst fn i s /\
    ao_pull_pair C C' [] [] FEMPTY entry_taint fn i s
      [] [] FEMPTY entry_taint fn' i' t
Proof
  strip_tac >>
  `C.ctx_entry = SOME name` by fs[ctx_pass_stage_def] >>
  mp_tac (Q.INST [`nm` |-> `name`, `child'` |-> `fn'`]
    (SPEC_ALL ao_call_child_lookup)) >> asm_rewrite_tac[] >> strip_tac >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  `?src_lbl. fn_entry_label fn = SOME src_lbl` by
    (Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def,
     fn_entry_label_def, entry_block_def]) >>
  qabbrev_tac `u = vs with <|vs_prev_bb := NONE; vs_current_bb := src_lbl;
                             vs_inst_idx := 0|>` >>
  `u.vs_inst_idx = 0 /\ u.vs_vars = FEMPTY /\ u.vs_current_bb = src_lbl` by
    fs[Abbr `u`, o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `fn_entry_state fn u` by
    (simp[Abbr `u`] >> irule context_fn_entry_state >>
     fs[o1_run_state_ok_def, o1_initial_state_ok_def]) >>
  mp_tac (Q.INST [`s0` |-> `u`] (SPEC_ALL ao_fn_image_exists)) >>
  asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`child` |-> `fn`, `child'` |-> `fn'`]
    (SPEC_ALL ao_call_entry_image)) >> asm_rewrite_tac[] >> strip_tac >>
  `src_lbl = lbl` by fs[] >>
  qpat_x_assum `src_lbl = lbl` SUBST_ALL_TAC >>
  `enters_block fn' u t` by fs[Abbr `u`] >>
  qpat_x_assum `fn' = ao_post_flip_cmp_function g` SUBST_ALL_TAC >>
  qpat_assum `!j' t1. enters_block _ u t1 /\ active_inst _ j' t1 ==> _`
    (qspecl_then [`i'`, `t`] (drule_all_then strip_assume_tac)) >>
  qpat_x_assum `t = u` SUBST_ALL_TAC >>
  qexistsl_tac [`fn`, `i1`, `u`] >> simp[] >>
  `frame_reach C fn u i1 u` by (irule frame_reach_start >> simp[]) >>
  `fn.fn_name = name` by
    (qpat_assum `lookup_function name C.ctx_functions = SOME fn`
       (ACCEPT_TAC o MATCH_MP fmpAnalysisPropsTheory.lookup_function_name)) >>
  simp[ao_pull_pair_def, o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_nil] >>
  qexists_tac `u` >> simp[] >>
  conj_tac >- (qexists_tac `name` >> simp[]) >>
  conj_tac >- (qpat_assum `i' = ao_post_flip_cmp_inst m` (SUBST1_TAC o SYM) >>
               first_assum ACCEPT_TAC) >>
  conj_tac >- simp[o2RunKeepBoundaryTheory.keep2_ghosts_def, entry_taint_def, op_taint_def] >>
  qexistsl_tac [`truthy`, `flipped`, `g`, `supply`, `cs`, `0`, `bb`, `[]`, `m`, `post`, `u`] >>
  fs[algebraicOptFoldStepScratchTheory.ao_same_frame_def,
       stateEquivProofsTheory.state_equiv_refl,
       algebraicOptFoldStepScratchTheory.ao_value_rel_def,
       algebraicOptRelationProofsTheory.ao_main_lookup_def, lookup_var_def,
       CONJUNCT1 algebraicOptCmpChunkProofsTheory.ao_cmp_exec_chunk_def] >>
  first_assum ACCEPT_TAC
QED

Triviality ao_pull_entry_partner:
  ^ao_in /\ ^ao_pull_close ==>
  (!name fn lbl inst s1.
     C'.ctx_entry = SOME name /\
     lookup_function name C'.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl /\
     enters_block fn
       (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) s1 /\
     active_inst fn inst s1 ==>
     ^ao_pull_target [] [] FEMPTY entry_taint fn inst s1)
Proof
  rpt strip_tac >>
  drule_all ao_pull_entry >> strip_tac >> first_x_assum irule >>
  metis_tac[frame_reachable_while_entry]
QED

Triviality ao_pull_inserted_partner:
  ^ao_in /\ ^ao_pull_close /\ ^ao_pull_at /\ active_inst fn i s /\
  i'.inst_id <> i.inst_id /\
  ~is_terminator i'.inst_opcode /\ i'.inst_opcode <> INVOKE /\
  step_inst fuel C' i' t = OK t' /\
  active_inst fn' j' (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ^ao_pull_target stk' PG' (step_prov PG' G' i' t')
    (mode_step_taint F i' t t' tn') fn' j'
    (t' with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  drule_all ao_pull_inserted_step >> strip_tac >> first_x_assum irule >> metis_tac[]
QED

Triviality ao_pull_matched_partner:
  ^ao_in /\ ^ao_pull_close /\ ^ao_pull_at /\ active_inst fn i s /\
  i'.inst_id = i.inst_id /\
  ~is_terminator i'.inst_opcode /\ i'.inst_opcode <> INVOKE /\
  step_inst fuel C' i' t = OK t' /\
  active_inst fn' j' (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ^ao_pull_target stk' PG' (step_prov PG' G' i' t')
    (mode_step_taint F i' t t' tn') fn' j'
    (t' with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  drule_all ao_pull_matched_step >> strip_tac >>
  drule_all (BETA_RULE (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`]
    frame_reachable_while_next)) >> strip_tac >>
  first_x_assum irule >> metis_tac[]
QED

Triviality ao_pull_block_partner:
  ^ao_in /\ ^ao_pull_close ==>
  (!stk PG G tn fn inst inst' s s' s1 fuel.
     ^ao_pull_target stk PG G tn fn inst s /\
     active_inst fn inst s /\ ~decode_stop G tn fn s /\
     is_terminator inst.inst_opcode /\ step_inst fuel C' inst s = OK s' /\
     ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
     ^ao_pull_target stk PG (entry_prov fn s' G)
       (entry_taint_vars fn s' tn) fn inst' s1)
Proof
  rpt strip_tac >>
  qpat_assum `~decode_stop _ _ _ _` (fn th =>
    qpat_x_assum `pullback_or_stopped _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o SIMP_RULE bool_ss [th, pullback_or_stopped_def, pullback_at_def])) >>
  imp_res_tac frame_reachable_while_unrestricted >>
  imp_res_tac o1LowerDloadGhostTheory.frame_reachable_active_inst >>
  rename1 `ao_pull_pair C C' src_stk src_pg src_G src_tn src_fn src u
                             dst_stk dst_pg dst_G dst_tn dst_fn dst v` >>
  rename1 `step_inst fuel C' dst v = OK v'` >>
  rename1 `enters_block dst_fn v' v1` >> rename1 `active_inst dst_fn dst1 v1` >>
  sg `dst.inst_id = src.inst_id`
  >- (qpat_assum `ao_pull_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC [ao_pull_pair_def, ZIP, LIST_REL_def] >> simp[] >> rpt strip_tac >>
     gs[algebraicOptShapeProofsTheory.ao_post_flip_cmp_inst_shape] >>
     qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE
         [algebraicOptFoldStepScratchTheory.ao_place_inv_def,
          algebraicOptFoldStepScratchTheory.ao_fold_shape_def]) >>
     rename1 `get_instruction bb u.vs_inst_idx = SOME (ao_handle_offset_inst src)` >>
     `?b. lookup_block u.vs_current_bb g.fn_blocks = SOME b` by
       (mp_tac (Q.SPECL [`(ao_offset_function src_fn).fn_blocks`, `g.fn_blocks`,
         `\(b0:basic_block) (b:basic_block). b.bb_label = b0.bb_label`,
         `u.vs_current_bb`] branchOptCheckProofsTheory.lookup_block_LIST_REL) >>
        fs[] >> metis_tac[]) >>
     pop_assum strip_assume_tac >>
     qpat_assum `!lbl bb b. lookup_block lbl _ = SOME bb /\ _ ==> _`
       (drule_all_then strip_assume_tac) >>
     qpat_x_assum `get_instruction bb u.vs_inst_idx = _` mp_tac >>
     simp[get_instruction_def, AllCaseEqs()] >> strip_tac >>
     fs[LIST_REL_EL_EQN] >>
     qpat_x_assum `!n. n < LENGTH bb.bb_instructions ==> _`
       (qspec_then `u.vs_inst_idx` (fn th => first_assum (mp_tac o MATCH_MP th))) >>
     qpat_assum `EL u.vs_inst_idx bb.bb_instructions = _` (fn src_eq =>
       qpat_assum `EL u.vs_inst_idx (cs u.vs_current_bb) = _` (fn chunk_eq =>
         REWRITE_TAC [src_eq, chunk_eq, algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape])) >>
     SIMP_TAC bool_ss [algebraicOptFoldStepScratchTheory.ao_place_def, EVERY_MEM,
          algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape] >>
     rpt strip_tac >>
     `is_terminator src.inst_opcode` by
       (qpat_assum `!j. _ ==> (is_terminator j.inst_opcode <=> is_terminator src.inst_opcode)`
          (qspec_then `m` mp_tac) >> simp[]) >>
     `front = [] /\ post = []` by
       (qpat_assum `is_terminator src.inst_opcode` (fn term =>
          qpat_assum `is_terminator src.inst_opcode ==> LENGTH _ = 1 /\ _`
            (mp_tac o CONJUNCT1 o (fn th => MATCH_MP th term))) >>
        Cases_on `front` >> Cases_on `post` >> fs[LENGTH_APPEND]) >>
     qpat_assum `front = []` (fn f => qpat_assum `post = []` (fn p =>
       qpat_assum `(LAST _).inst_id = src.inst_id`
         (ACCEPT_TAC o SIMP_RULE (srw_ss()) [f,p])))) >>
  `ao_djmp_source_steps C src u` by
    (match_mp_tac (GEN_ALL ao_pull_djmp_source) >> metis_tac[]) >>
  mp_tac (Q.INST [`stk` |-> `src_stk`, `PG` |-> `src_pg`, `G` |-> `src_G`,
    `tn` |-> `src_tn`, `fn` |-> `src_fn`, `i` |-> `src`, `s` |-> `u`,
    `stk'` |-> `dst_stk`, `PG'` |-> `dst_pg`, `G'` |-> `dst_G`,
    `tn'` |-> `dst_tn`, `fn'` |-> `dst_fn`, `i'` |-> `dst`, `t` |-> `v`,
    `t'` |-> `v'`, `t1` |-> `v1`, `j'` |-> `dst1`] ao_pull_matched_block) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule_all (BETA_RULE (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`]
    frame_reachable_while_block)) >> strip_tac >>
  first_x_assum irule >> metis_tac[]
QED

Triviality ao_pull_call_partner:
  ^ao_in /\ ^ao_pull_close ==>
  (!stk PG G tn caller inv s nm ops callee args cs s1 inst.
     ^ao_pull_target stk PG G tn caller inv s /\
     active_inst caller inv s /\ ~decode_stop G tn caller s /\
     inv.inst_opcode = INVOKE /\ decode_invoke inv = SOME (nm, ops) /\
     lookup_function nm C'.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee inst s1 ==>
     ^ao_pull_target
       (<| cf_fn := caller; cf_inst := inv; cf_state := s;
           cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
       (MAP (op_prov G) ops) FEMPTY
       (callee_entry_taint F G tn callee inv) callee inst s1)
Proof
  rpt strip_tac >>
  qpat_assum `~decode_stop _ _ _ _` (fn th =>
    qpat_x_assum `pullback_or_stopped _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o SIMP_RULE bool_ss [th, pullback_or_stopped_def, pullback_at_def])) >>
  imp_res_tac frame_reachable_while_unrestricted >>
  imp_res_tac o1LowerDloadGhostTheory.frame_reachable_active_inst >>
  drule_all ao_pull_call >> strip_tac >>
  drule_all (BETA_RULE (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`]
    frame_reachable_while_call)) >> strip_tac >>
  first_x_assum irule >> metis_tac[]
QED

Triviality ao_pull_return_partner:
  ^ao_in /\ ^ao_pull_close ==>
  (!f stk PG G tn fn rinst s ret s_end s' inst' fuel.
     ^ao_pull_target (f::stk) PG G tn fn rinst s /\
     active_inst fn rinst s /\ ~decode_stop G tn fn s /\
     step_inst fuel C' rinst s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) =
       SOME s' /\
     active_inst f.cf_fn inst'
       (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     ^ao_pull_target stk f.cf_params
       (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
       f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx))
Proof
  rpt strip_tac >>
  qpat_assum `~decode_stop _ _ _ _` (fn th =>
    qpat_x_assum `pullback_or_stopped _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o SIMP_RULE bool_ss [th, pullback_or_stopped_def, pullback_at_def])) >>
  imp_res_tac frame_reachable_while_unrestricted >>
  imp_res_tac o1LowerDloadGhostTheory.frame_reachable_active_inst >>
  rename1 `ao_pull_pair C C' src_stk _ _ _ _ _ _ (_ :: _) _ _ _ _ _ _` >>
  `?caller callers. src_stk = caller::callers` by
    (Cases_on `src_stk` >> simp[] >>
     qpat_assum `ao_pull_pair _ _ [] _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC [ao_pull_pair_def,
          o1ContractSimplifyCfgSrcFrameTheory.scfg_root_history_nil] >> strip_tac >>
     qpat_assum `LIST_REL _ (ZIP _) (_ :: _)` (mp_tac o MATCH_MP LIST_REL_LENGTH) >>
     simp[]) >>
  qpat_x_assum `src_stk = _` SUBST_ALL_TAC >>
  drule_all ao_pull_return >> strip_tac >>
  drule_all (BETA_RULE (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`]
    frame_reachable_while_ret)) >> strip_tac >>
  first_x_assum irule >> metis_tac[]
QED

Theorem ao_pullback_cases:
  ^ao_in ==>
  pullback_cases F (\G tn fn i s. ~decode_stop G tn fn s) vs C'
    (pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
       (ao_pull_pair C C'))
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `^ao_pull_close` by
    (rpt strip_tac >> Cases_on `decode_stop G' tn' fn' t` >>
     simp[pullback_or_stopped_def, pullback_at_def]
     >- (drule_all ao_pull_alloc_bound >> metis_tac[]) >>
     `~decode_stop G tn fn s` by
       (drule_all ao_guard_pulls_back >> strip_tac >>
        drule_all (SIMP_RULE bool_ss []
          (Q.INST [`paired` |-> `\(x:instruction) (y:instruction). T`] guard_of_stop_transfer)) >> simp[]) >>
     metis_tac[]) >>
  SIMP_TAC bool_ss [pullback_cases_def, pullback_return_case_def] >>
  rpt conj_tac
  >- (mp_tac (BETA_RULE ao_pull_entry_partner) >>
      impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `~decode_stop _ _ _ _` (fn th =>
          qpat_x_assum `pullback_or_stopped _ _ _ _ _ _ _ _ _ _ _ _`
            (strip_assume_tac o SIMP_RULE bool_ss [th, pullback_or_stopped_def, pullback_at_def])) >> imp_res_tac frame_reachable_while_unrestricted >>
        imp_res_tac o1LowerDloadGhostTheory.frame_reachable_active_inst >>
      Cases_on `i.inst_id = i'.inst_id` >>
      metis_tac[ao_pull_inserted_partner, ao_pull_matched_partner])
  >- (mp_tac (BETA_RULE ao_pull_block_partner) >>
      impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC)
  >- (mp_tac (BETA_RULE ao_pull_call_partner) >>
      impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC)
  >- (mp_tac (BETA_RULE ao_pull_return_partner) >>
      impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC)
QED

Theorem ao_pull_mem_carry:
  ^ao_in /\
  frame_reachable F vs C stk PG G tn fn i s /\
  ao_pull_pair C C' stk PG G tn fn i s stk' PG' G' tn' fn' i' t ==>
  (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' i' t) /\
  (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' i' t) /\
  (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' i' t)
Proof
  cheat
QED

Theorem ao_taint_observations:
  ^ao_in ==> ^taint_observations
Proof
  cheat
QED

Theorem ao_stage_memory:
  ^(mk_imp (fst (dest_imp ao_run_stage_term),
      ``mem_inv raw_mem_ok C' vs /\ mem_inv dload_offset_ok C' vs /\
        mem_inv dload_headroom_ok C' vs``))
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `LIST_REL (\f g. wf_function f /\ g.fn_name = f.fn_name /\
     fn_entry_label g = fn_entry_label f) C.ctx_functions C'.ctx_functions` by
    (qpat_assum `LIST_REL _ C.ctx_functions C'.ctx_functions` mp_tac >>
     qpat_assum `EVERY wf_function C.ctx_functions` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[LIST_REL_EL_EQN, EVERY_EL] >>
     strip_tac >> strip_tac >> asm_rewrite_tac[] >>
     gen_tac >> strip_tac >>
     `n < LENGTH C.ctx_functions` by fs[] >>
     qpat_assum `!n. _ ==> ?observed s out. fn_pass_step _ _ observed s _ out /\ _`
       (qspec_then `n` (fn th => qpat_assum `n < LENGTH C.ctx_functions`
         (strip_assume_tac o MATCH_MP th))) >>
     qabbrev_tac `f = EL n C.ctx_functions` >>
     rename1 `fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization)
       observed sp f out` >>
     `wf_function f` by (qunabbrev_tac `f` >> res_tac) >>
     `out.fpo_function.fn_name = f.fn_name` by fs[fn_pass_step_def] >>
     `fn_entry_label out.fpo_function = fn_entry_label f` by
       (drule ao_pass_step_function >>
        Cases_on `algebraicOptDefs$ao_transform_function_supply sp f` >>
        simp[] >> metis_tac[ao_supply_entry]) >>
     gvs[]) >>
  `pulls_back F vs vs C C' (ao_pull_pair C C')` by
    (irule o2RunAssignElimTheory.pulls_back_from_cases >>
     mp_tac ao_pullback_cases >> asm_rewrite_tac[]) >>
  drule_all ao_no_new_dalloca >> strip_tac >>
  mp_tac (Q.INST [`B` |-> `ao_pull_pair C C'`] pulls_back_memory) >>
  impl_tac >-
    (asm_rewrite_tac[] >> rpt conj_tac
     >- fs[ctx_pass_stage_def]
     >- (rpt gen_tac >> strip_tac >> drule_all ao_pull_alloc_bound >> simp[])
     >- (rpt gen_tac >> strip_tac >> drule_all ao_pull_mem_carry >> simp[])
     >> fs[src_inv_of_def]) >>
  simp[]
QED

Theorem ao_stage_pointer:
  ^(mk_imp (fst (dest_imp ao_run_stage_term),
      ``?lo. fixed_region_reserved lo C' /\ ptr_discipline_of F o2_ptr_ok lo C' vs``))
Proof
  cheat
QED

Theorem ao_taint_within:
  ^(mk_imp (fst (dest_imp ao_run_stage_term), ``taint_within F D C' vs``))
Proof
  strip_tac >>
  mp_tac ao_taint_observations >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`vs'` |-> `vs`]
    o1ContractLowerDloadTaintTheory.taint_within_observation_transport) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[src_inv_of_def])) >>
  simp[]
QED

Theorem ao_run_stage_src_inv:
  ^(mk_imp (fst (dest_imp ao_run_stage_term), ``src_inv_of F o2_ptr_ok D C' vs``))
Proof
  strip_tac >>
  mp_tac ao_stage_fmp_free >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ao_stage_memory >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ao_stage_pointer >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ao_taint_within >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `reserved_intervals_wf C'.ctx_global_reserved` by fs[ctx_pass_stage_def, src_inv_of_def] >>
  asm_rewrite_tac[src_inv_of_def] >> qexists_tac `lo` >> asm_rewrite_tac[]
QED

Theorem ao_run_stage:
  ^(stage ``CFP_Simple VP_AlgebraicOptimization`` ``[4; 15]``
     (ok_supply_steps ``CFP_Simple VP_AlgebraicOptimization``
        ``C:venom_context`` ``C':venom_context``))
Proof
  strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  mp_tac ao_whole_context_sim >>
  impl_tac >-
    (asm_rewrite_tac[] >> conj_tac
     >- (rpt strip_tac >>
         `MEM fn C.ctx_functions /\ fn.fn_name = name` by
           metis_tac[venomInstTheory.lookup_function_MEM, lookup_function_selected_name] >>
         qpat_assum `o1_ctx_shape_at ShapeO2 C` mp_tac >>
         simp[NoAsms, o1_ctx_shape_at_def, EVERY_MEM] >> strip_tac >>
         qpat_assum `!f. MEM f C.ctx_functions ==> o1_fn_shape_at _ _ f`
           (mp_tac o REWRITE_RULE[o1_fn_shape_at_def] o UNDISCH o Q.SPEC `fn`) >> simp[]) >>
     fs[o1_ctx_shape_at_def, EVERY_MEM] >> rpt strip_tac >> res_tac >>
     fs[o1_fn_shape_at_def, fn_shape_ok_at_def, inst_shape_ok_at_def,
        o2_fn_row_djmp_inv_def, o2_fn_row_def, EVERY_MEM]) >>
  strip_tac >>
  mp_tac ao_run_stage_src_inv >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ao_stage_prefix >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  asm_rewrite_tac[]
QED

(* MakeSSA's pointer antecedent at position 1, the output of the walk's first
   SimplifyCFG, in the form m2v_stage_static_o2_ptr_ok gives it at 9.
   - The pointer rows at the input: inliner_stage_inv_at ShapeO2, on its own P;
     the walk's input is the reachable part of the inliner's context.
   - Function by function: simplify_cfg_ptr_ok_o2 and
     simplify_cfg_ptr_defs_ok_o2.  Their no-PHI premise is R2 at 0, which
     leaves only vacuous PHI facts to simplify_cfg_fn_ok. *)
Theorem simplify_cfg_first_stage_static_o2_ptr_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 0) C.ctx_functions /\
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
              ptr_defs_ok P (reachable_fn fn)) C.ctx_functions ==>
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\ ptr_defs_ok P fn)
    C'.ctx_functions
Proof
  cheat
QED

Theorem make_ssa_stage_event_prefix[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  ctx_invoke_param_arity_ok C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted ==>
  ^(prefix_in ``C:venom_context`` ``C':venom_context``)
Proof
  strip_tac >> drule_all make_ssa_stage_presort_at >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `?fn0. lookup_function name C0.ctx_functions = SOME fn0 /\
         fn_entry_label fn0 = SOME lbl` by
    (drule_all make_ssa_presort_lookup_events_at >>
     disch_then (qspec_then `name` mp_tac) >>
     Cases_on `lookup_function name C0.ctx_functions` >> simp[optionTheory.OPTREL_def]) >>
  qpat_x_assum `C' = ordered_ctx C0` SUBST_ALL_TAC >>
  `fn' = ordered_fn fn0 /\ lbl' = lbl` by gvs[lookup_function_map] >>
  gvs[] >>
  `C0.ctx_entry = C.ctx_entry` by simp[] >>
  qabbrev_tac `st = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `fn_entry_state fn st` by simp[Abbr `st`, fn_entry_state_def] >>
  `?m extra. gas_events_blocks m C0 fn0 st = gas_events_blocks fuel C fn st ++ extra` by
    (drule_all make_ssa_presort_context_events_at >>
     disch_then (qspec_then `fuel` mp_tac) >>
     simp[] >> metis_tac[]) >>
  `ctx_invoke_param_arity_ok C0` by metis_tac[make_ssa_presort_arity_at] >>
  `EVERY (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn) C0.ctx_functions` by
    metis_tac[make_ssa_presort_wf] >>
  `entry_fn_no_params fn0` by metis_tac[make_ssa_presort_no_entry_params_at] >>
  qexistsl_tac [`m`, `extra`] >>
  metis_tac[make_ssa_order_ctx_gas_events, lookup_function_MEM, make_ssa_no_entry_params_in_range]
QED

(* MakeSSA at positions 2, 10.
   - make_ssa_precondition: o2_make_ssa_input_precondition at 9, from the
     row and the shape; at 1, R7, R5 and R2 (no PHI) make its PHI conjuncts
     vacuous;
   - ctx_invoke_param_arity_ok: o2_walk_invoke_param_arity in
     o2CodeRowsScratch, at both positions, from the walk's input, where
     inliner_shape_invoke_param_arity gives it;
   - ptr_defs_ok: suppliers: at 1 the inliner's O2 stage invariant, then
     simplify_cfg_ptr_defs_ok_o2; at 9 m2v_stage_static_o2_ptr_ok.  P need
     not be src_inv_of's: ptr_run_ok does not read it. *)
Theorem make_ssa_run_stage:
  ^(stage ``CFP_Simple VP_MakeSSA`` ``[1; 9]``
     ``ctx_invoke_param_arity_ok C /\
       ?P. EVERY (\fn. o2_ptr_ok P fn /\ ptr_defs_ok P fn) C.ctx_functions``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?P. EVERY _ _` strip_assume_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `EVERY make_ssa_precondition C.ctx_functions` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     rename1 `MEM fn C.ctx_functions` >>
     `o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row j fn` by
       (fs[o1_ctx_shape_at_def, EVERY_MEM, o2_fn_row_djmp_inv_def] >> metis_tac[]) >>
     gvs[] >> metis_tac[o2_fn_row_one_make_ssa_precondition, o2_make_ssa_input_precondition, MEM]) >>
  `!fuel. terminates (run_context fuel C vs) ==>
    frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)` by
    (rpt strip_tac >> drule_all make_ssa_stage_run_context_frame_at >> simp[]) >>
  `ctx_sim_fuel I D C C' vs vs` by
    (simp[ctx_sim_fuel_def] >> rpt strip_tac >>
     irule unit_result_rel_dead_result_rel >> irule frame_result_rel_unit >>
     metis_tac[o1_ctx_shape_no_intret_at]) >>
  `^(revert_in ``C:venom_context`` ``C':venom_context``)` by
    (rpt strip_tac >> first_x_assum (qspec_then `fuel` mp_tac) >>
     simp[terminates_def, frame_result_rel_revert_payload]) >>
  `^(prefix_in ``C:venom_context`` ``C':venom_context``)` by
    (mp_tac (Q.INST [`rpolicy` |-> `rpolicy`, `view` |-> `view`,
       `shape` |-> `ShapeO2`, `C` |-> `C`, `C'` |-> `C'`, `vs` |-> `vs`]
       make_ssa_stage_event_prefix) >> simp[]) >>
  qpat_x_assum `src_inv_of _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def, ptr_discipline_of_run_ok]) >>
  drule o1ContractMakeSsaReplayTheory.make_ssa_stage_functions >> strip_tac >>
  simp[src_inv_of_def, ptr_discipline_of_run_ok] >> rpt conj_tac
  >- (drule_all make_ssa_stage_named_frame_at >>
      disch_then (qspec_then `vs.vs_labels` assume_tac) >>
      mp_tac (Q.INST [`C` |-> `C`, `C'` |-> `C'`, `vs` |-> `vs`,
                      `M` |-> `raw_mem_ok`] frame_sim_rf_mem_inv) >>
      simp[mem_corr_closed_rf_raw_mem_ok])
  >- (rw[EVERY_MEM] >> drule_all make_ssa_src_stage_fn_at >> strip_tac >>
      drule makeSsaCurrentPropsTheory.make_ssa_current_fn_metadata >>
      fs[EVERY_MEM, fn_static_layout_eq_def])
  >- (qexists_tac `lo` >> conj_tac >- metis_tac[fixed_region_reserved_def] >>
      conj_tac >- metis_tac[make_ssa_stage_ptr_at] >>
      drule_all make_ssa_stage_static_o2_ptr_ok >> metis_tac[])
  >- (drule_all make_ssa_stage_taint_at >> simp[])
  >- (`EVERY (\fn. affine_pointer_ops fn (ptr_roots (K {}) fn)) C.ctx_functions` by
        (fs[EVERY_MEM, o2_ptr_ok_def] >> metis_tac[affine_pointer_ops_empty_roots]) >>
      drule_all make_ssa_src_stage_fmp_free_at >> simp[])
  >- (drule_all make_ssa_src_stage_dload_ok_at >> simp[])
  >> drule_all make_ssa_src_stage_headroom_at >> simp[]
QED

(* LowerDload at position 27.
   - callee_first at row 26: the consumer's antecedent, owed (O1's
     walk_callee_first carried along the O2 walk), as at 36. *)
Theorem lower_dload_run_stage:
  ^(stage ``CFP_Simple VP_LowerDload`` ``[26]``
     ``?names. callee_first names C.ctx_functions``)
Proof
  cheat
QED

(* Memory dead-store elimination at position 29, from the rounds of
   dse_one_round.
   - wf_ssa: R8 at 28; round selection: the stage step's own;
   - o2_stale_run_ok: slot 2 at the input; under the code form, derived
     by o2_stale_run_ok_from_restore from the restore discipline row
     (owed), which the stage then takes instead;
   - no DLOAD or DLOADBYTES: a row conjunct (27 <= k <= 30) in the newer
     row text, blob db993626, and leaves with it;
   - labels of value operands bound: the top's ctx_labels_bound at 28,
     except CODECOPY's data label, owed. *)
Theorem dse_memory_run_stage:
  ^(stage ``CFP_DeadStoreElimination AddrSp_Memory`` ``[28]``
     ``o2_stale_run_ok C vs /\
       (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
          i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
       (!fn i l. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
          MEM (Label l) (inst_value_operands i) ==>
          IS_SOME (FLOOKUP vs.vs_labels l))``)
Proof
  cheat
QED

(* The two transport antecedents of taint_within_observation_transport at
   PhiElimination.  Consumer: phi_elim_run_stage. *)
Theorem phi_elim_taint_observations:
  ^phi_elim_in ==> ^taint_observations
Proof
  cheat
QED

(* The source visit behind each raw visit of the context after
   PhiElimination, held visits included, with the three memory rows carried
   from it.  Consumer: phi_elim_run_stage, through mem_inv_transport.
   Route: the generic lift frame_sim_raw_origins (o1PassLift), from the
   pass's per-function frame simulation, which is owed; then the three
   implications at one frame's visit.  mem_corr alone does not give them:
   it does not see a DLOAD's operands. *)
Theorem phi_elim_ctx_raw_visits:
  ^phi_elim_in /\ raw_reachable vs C' fn' inst' s' ==>
  ?fn inst s.
    raw_reachable vs C fn inst s /\
    (raw_mem_ok C fn inst s ==> raw_mem_ok C' fn' inst' s') /\
    (dload_offset_ok C fn inst s ==> dload_offset_ok C' fn' inst' s') /\
    (dload_headroom_ok C fn inst s ==> dload_headroom_ok C' fn' inst' s')
Proof
  cheat
QED

(* The pointer-derived variables of o2_ptr_ok's three root sets, each taken
   at the function's own roots, are the same after PhiElimination, and it
   adds no observed variable.  The last conjunct would need: the origin of a
   single-origin PHI is observed whenever the PHI's output is. *)
val phi_elim_ptr_vars_eq = ``
  fn_pv P (phiTransform$transform_function fn) = fn_pv P fn /\
  pointer_derived_vars (phiTransform$transform_function fn)
      (alloca_roots (phiTransform$transform_function fn)) =
    pointer_derived_vars fn (alloca_roots fn) /\
  pointer_derived_vars (phiTransform$transform_function fn)
      (ptr_roots P (phiTransform$transform_function fn) DIFF
       alloca_roots (phiTransform$transform_function fn)) =
    pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn) /\
  fn_obs (phiTransform$transform_function fn) SUBSET fn_obs fn``;

(* PhiElimination loses no pointer-derived variable, for any set R of pointer
   roots that the result's set R' covers.  The three root sets of
   phi_elim_ptr_vars_eq are instances. *)
Theorem phi_elim_roots_pointer_vars_subset:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  R SUBSET ptr_roots P fn /\ R SUBSET R' /\ FINITE R' ==>
  pointer_derived_vars fn R SUBSET
  pointer_derived_vars (phiTransform$transform_function fn) R'
Proof
  strip_tac >> qabbrev_tac `fn' = phiTransform$transform_function fn` >>
  `FINITE R` by metis_tac[SUBSET_FINITE] >>
  `!i. MEM i (fn_insts fn) ==>
       MEM (phiTransform$transform_inst (dfg_build_function fn) i) (fn_insts fn')` by
    (drule_all o2WalkPhiTheory.phi_output_inst_map >>
     simp[Abbr `fn'`] >> metis_tac[]) >>
  `pointer_derived_vars fn R SUBSET
    {x | x IN pointer_derived_vars fn' R' /\
         !region e. x IN region /\ copy_region fn region {e} ==>
               e IN pointer_derived_vars fn' R'}`
    suffices_by (simp[SUBSET_DEF] >> metis_tac[]) >>
  irule pointerClosureTheory.ptr_derived_least >> simp[SUBSET_DEF] >> reverse conj_tac
  >- (rpt strip_tac
      >- metis_tac[SUBSET_DEF, pointerClosureTheory.pointer_derived_vars_roots] >>
      `x IN ptr_roots P fn` by metis_tac[SUBSET_DEF] >>
      qpat_x_assum `x IN ptr_roots P fn` mp_tac >>
      simp[ptr_roots_def, pointerConfinedDefsTheory.alloca_roots_def, inst_output_def,
         AllCaseEqs(), copy_region_def] >>
      strip_tac >> fs[copy_region_def] >> first_x_assum drule >> strip_tac >>
      fs[wf_ssa_def, fn_insts_def] >>
      rename1 `b.inst_outputs = [_]` >>
      qpat_x_assum `b.inst_outputs = _` mp_tac >>
      rename1 `a.inst_outputs = [_]` >> strip_tac >>
      `a = b` by metis_tac[ssa_outputs_same_inst, MEM] >> gvs[]) >>
  qx_gen_tac `i` >> qx_gen_tac `u` >> qx_gen_tac `w` >> strip_tac >>
  `!region e. w IN region /\ copy_region fn region {e} ==>
         e IN pointer_derived_vars fn' R'` by
    (rpt strip_tac >> drule_all o2LatePhiElimTheory.phi_region_operand >>
     metis_tac[]) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  `MEM (phiTransform$transform_inst (dfg_build_function fn) i) (fn_insts fn')` by
    metis_tac[] >>
  Cases_on `phiOrigins$phi_single_origin (dfg_build_function fn) i`
  >- (fs[phiTransformTheory.transform_inst_identity] >>
      metis_tac[pointerClosureTheory.pointer_derived_vars_closed]) >>
  rename1 `phiOrigins$phi_single_origin (dfg_build_function fn) i = SOME v` >>
  `v IN pointer_derived_vars fn' R'` suffices_by
    (strip_tac >> irule pointerClosureTheory.pointer_derived_vars_closed >>
     simp[] >>
     qexistsl_tac [`phiTransform$transform_inst (dfg_build_function fn) i`, `v`] >>
     simp[phiTransformTheory.transform_inst_def,
          pointerConfinedDefsTheory.is_pointer_preserving_op_def]) >>
  drule_all phiCopyRegionTheory.phi_single_origin_copy_region >>
  strip_tac >> gvs[] >> metis_tac[MEM]
QED

(* PhiElimination adds no pointer-derived variable, for any set R' of the
   result that the source's set R covers.  The three root sets of
   phi_elim_ptr_vars_eq are instances, by phi_alloca_roots_eq and
   phi_ptr_roots_subset. *)
Theorem phi_elim_inst_source[local]:
  !i. MEM i (fn_insts (phiTransform$transform_function fn)) ==> MEM i (fn_insts fn) \/
    ?src root out. MEM src (fn_insts fn) /\ src.inst_outputs = [out] /\
      root IN get_origins (dfg_build_function fn) {} src /\
      i = src with <|inst_opcode := ASSIGN; inst_operands := [Var root]|>
Proof
  rpt strip_tac >> drule phiTransformTheory.phi_transform_function_inst_mem >>
     strip_tac >> gvs[phiTransformTheory.transform_inst_def] >>
     Cases_on `phiOrigins$phi_single_origin (dfg_build_function fn) src` >> gvs[] >>
     drule phiOriginsTheory.phi_single_origin_boundary >> simp[phiOriginsTheory.compute_origins_def] >> strip_tac >> disj2_tac >> qexistsl_tac [`src`,`x`,`out`] >> simp[]
QED

Theorem phi_elim_roots_pointer_vars_superset:
  R' SUBSET R /\ FINITE R ==>
  pointer_derived_vars (phiTransform$transform_function fn) R' SUBSET
  pointer_derived_vars fn R
Proof
  strip_tac >> match_mp_tac pointerClosureTheory.ptr_derived_least >>
  conj_tac >- metis_tac[SUBSET_FINITE] >>
  conj_tac >- metis_tac[SUBSET_TRANS, pointerClosureTheory.pointer_derived_vars_roots] >>
  rpt strip_tac >> drule phi_elim_inst_source >> strip_tac
  >- metis_tac[pointerClosureTheory.pointer_derived_vars_closed] >>
  gvs[] >> metis_tac[o2LatePhiElimTheory.get_origins_pointer_forward]
QED

Theorem phi_alloca_roots_eq:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  alloca_roots (phiTransform$transform_function fn) = alloca_roots fn /\
  !P. ptr_roots P fn SUBSET ptr_roots P (phiTransform$transform_function fn)
Proof
  strip_tac >> qabbrev_tac `fn' = phiTransform$transform_function fn` >>
  `fn'.fn_name = fn.fn_name` by simp[Abbr `fn'`, phiTransformTheory.transform_function_def] >>
  `!i. MEM i (fn_insts fn) ==>
       MEM (phiTransform$transform_inst (dfg_build_function fn) i) (fn_insts fn')` by
    (drule_all o2WalkPhiTheory.phi_output_inst_map >>
     simp[Abbr `fn'`] >> metis_tac[]) >>
  `!i. MEM i (fn_insts fn) /\ i.inst_opcode <> PHI ==> MEM i (fn_insts fn')` by
    (rpt strip_tac >> first_x_assum drule >>
     simp[phiTransformTheory.transform_inst_non_phi, venomWfTheory.is_phi_inst_def]) >>
  `!i. MEM i (fn_insts fn') /\ i.inst_opcode = ALLOCA ==> MEM i (fn_insts fn)` by
    (rpt strip_tac >> fs[Abbr `fn'`] >> drule phiTransformTheory.phi_transform_function_inst_mem >>
     strip_tac >> gvs[phiTransformTheory.transform_inst_def] >>
     qpat_x_assum `_ = ALLOCA` mp_tac >> BasicProvers.EVERY_CASE_TAC >> gvs[]) >>
  `!i. MEM i (fn_insts fn) /\ (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/
         i.inst_opcode = PARAM) ==> MEM i (fn_insts fn')` by
    (rpt strip_tac >> first_x_assum irule >> simp[]) >>
  qpat_x_assum `!i. MEM i _ /\ i.inst_opcode <> PHI ==> _` kall_tac >>
  rw[EXTENSION, SUBSET_DEF, ptr_roots_def, pointerConfinedDefsTheory.alloca_roots_def] >>
  metis_tac[]
QED

(* The converse half of phi_alloca_roots_eq: every instruction of the result
   is one of the source's or an ASSIGN made from a PHI, and a root is the
   output of an ALLOCA, DALLOCA or PARAM. *)
Theorem phi_ptr_roots_subset:
  ptr_roots P (phiTransform$transform_function fn) SUBSET ptr_roots P fn
Proof
  `(phiTransform$transform_function fn).fn_name = fn.fn_name` by
    simp[phiTransformTheory.transform_function_def] >>
  simp[ptr_roots_def,
       pointerConfinedDefsTheory.alloca_roots_def, SUBSET_DEF] >>
  rpt strip_tac >> drule phi_elim_inst_source >>
  strip_tac >> gvs[phiTransformTheory.transform_inst_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem phi_elim_alloca_pointer_vars_subset[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  pointer_derived_vars fn (alloca_roots fn) SUBSET
  pointer_derived_vars (phiTransform$transform_function fn)
    (alloca_roots (phiTransform$transform_function fn))
Proof
  strip_tac >> irule phi_elim_roots_pointer_vars_subset >>
  drule_all phi_alloca_roots_eq >> strip_tac >> asm_simp_tac (srw_ss())[pointerConfinedPropsTheory.FINITE_alloca_roots] >>
  qexists_tac `K {}` >> simp[ptr_roots_def, SUBSET_DEF]
QED

Theorem phi_origins_obs[local]:
  (!dfg V vars fn v.
     dfg = dfg_build_function fn /\ (!u. MEM u vars ==> fn_obs fn u) /\
     v IN get_origins_list dfg V vars ==> fn_obs fn v) /\
  (!dfg V inst fn v w.
     dfg = dfg_build_function fn /\ MEM inst (fn_insts fn) /\
     inst.inst_outputs = [w] /\ fn_obs fn w /\ v IN get_origins dfg V inst ==>
     fn_obs fn v)
Proof
  ho_match_mp_tac get_origins_ind >> rpt conj_tac
  >- simp[get_origins_set_eqs]
  >- (rpt strip_tac >> gvs[] >>
      qpat_x_assum `_ IN get_origins_list _ _ (_::_)` mp_tac >>
      once_rewrite_tac[get_origins_set_eqs] >>
      Cases_on `dfg_lookup (dfg_build_function fn) v` >> gvs[] >>
      metis_tac[dfg_build_function_lookup_correct]) >>
  rpt strip_tac >> gvs[] >>
  qpat_x_assum `_ IN get_origins _ _ _` mp_tac >>
  once_rewrite_tac[get_origins_set_eqs] >>
  Cases_on `inst.inst_opcode = PHI`
  >- (simp[] >> IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
      strip_tac >> gvs[] >> metis_tac[fn_obs_rules, phi_var_operands_member, MEM]) >>
  Cases_on `inst.inst_opcode = ASSIGN` >> simp[]
  >- (Cases_on `assign_var_operand inst` >> gvs[] >>
      rename1 `assign_var_operand inst = SOME u` >>
      `fn_obs fn u` by
        (fs[assign_var_operand_def, AllCaseEqs()] >> metis_tac[fn_obs_rules, MEM]) >>
      IF_CASES_TAC >> simp[] >>
      Cases_on `dfg_lookup (dfg_build_function fn) u` >> simp[] >> strip_tac >>
      gvs[] >> metis_tac[dfg_build_function_lookup_correct]) >>
  strip_tac >> gvs[]
QED

(* Givers: wf_function and fn_inst_wf the shape, wf_ssa the row (R8 at 2, 10
   and 17). *)
Theorem phi_elim_function_ptr_vars:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==> ^phi_elim_ptr_vars_eq
Proof
  strip_tac >> drule_all phi_alloca_roots_eq >> strip_tac >>
  `ptr_roots P (phiTransform$transform_function fn) = ptr_roots P fn` by
    metis_tac[SUBSET_ANTISYM, phi_ptr_roots_subset] >>
  `!rs. rs SUBSET ptr_roots P fn ==>
        pointer_derived_vars (phiTransform$transform_function fn) rs =
        pointer_derived_vars fn rs` by
    (rpt strip_tac >>
     `FINITE rs` by metis_tac[SUBSET_FINITE, FINITE_ptr_roots] >>
     irule SUBSET_ANTISYM >> metis_tac[phi_elim_roots_pointer_vars_subset,
       phi_elim_roots_pointer_vars_superset, SUBSET_REFL]) >>
  `alloca_roots fn SUBSET ptr_roots P fn` by simp[SUBSET_DEF, ptr_roots_def] >>
  simp[fn_pv_def, DIFF_SUBSET] >>
  `!g v. fn_obs g v ==> !f. g = phiTransform$transform_function f ==> fn_obs f v` by
    (ho_match_mp_tac fn_obs_ind >> rpt strip_tac >> gvs[] >>
     drule phi_elim_inst_source >> strip_tac >> gvs[] >>
     metis_tac[fn_obs_rules, phi_origins_obs, MEM]) >>
  simp[SUBSET_DEF, IN_DEF] >> metis_tac[]
QED

(* The pointer row's clauses across PhiElimination, given the equal derived
   sets and no new observed variable.  Givers: the last antecedent is
   phi_elim_function_ptr_vars, the pass step is ctx_pass_stage's at fn, the
   rest as there.  The step gives pre_fmp_syntax_ok its landed carry,
   o2_phi_elimination_pre_fmp_syntax_ok. *)
Theorem phi_elim_function_o2_ptr_ok:
  fn_pass_step rpolicy (CFP_Simple VP_PhiElimination) observed s fn out /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ o2_ptr_ok P fn /\
  ^phi_elim_ptr_vars_eq ==>
  o2_ptr_ok P (phiTransform$transform_function fn)
Proof
  strip_tac >>
  qabbrev_tac `ft = phiTransform$transform_function fn` >>
  `pre_fmp_syntax_ok fn ==> pre_fmp_syntax_ok ft` by
    metis_tac[o2ContractPhiEliminationTheory.phi_elim_pass_step_function,
              o2RowPreFmpTheory.o2_phi_elimination_pre_fmp_syntax_ok] >>
  `ft.fn_forced_alloc_positions = fn.fn_forced_alloc_positions` by
    simp[Abbr `ft`, phiTransformTheory.transform_function_def] >>
  `!i. MEM i (fn_insts ft) ==> MEM i (fn_insts fn) \/ i.inst_opcode = ASSIGN` by
    (simp[Abbr `ft`] >> rpt strip_tac >> drule phi_elim_inst_source >> strip_tac >> gvs[]) >>
  `!i. MEM i (fn_insts ft) /\ i.inst_opcode <> ASSIGN ==> MEM i (fn_insts fn)` by
    metis_tac[] >>
  fs[o2_ptr_ok_def] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `inst.inst_opcode = ASSIGN`
      >- simp[ptr_use_o2_ok_def, pointerConfinedDefsTheory.is_pointer_preserving_op_def] >>
      `MEM inst (fn_insts fn)` by metis_tac[] >>
      qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (qspec_then `inst` mp_tac) >>
      simp[] >> strip_tac >> simp[] >> metis_tac[])
  >- (fs[pointerConfinedDefsTheory.affine_pointer_ops_def, GSYM fn_pv_def] >>
      rpt gen_tac >> strip_tac >>
      `MEM inst (fn_insts fn)` by
        (first_x_assum irule >> simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
      fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[])
  >- (fs[phi_ptr_ok_def, SUBSET_DEF] >> rpt gen_tac >> strip_tac >>
      `MEM inst (fn_insts fn)` by
        (first_x_assum irule >> simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
      fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
      rename1 `MEM srcbb fn.fn_blocks` >>
      qpat_x_assum `!bb inst. _ /\ _ /\ _ /\ _ ==> _`
        (qspec_then `srcbb` (qspec_then `inst` mp_tac)) >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  `inst.inst_opcode <> ASSIGN` by
    (strip_tac >> fs[mem_write_ops_def]) >>
  metis_tac[]
QED

(* The function half of phi_elim_ptr_same_roots, its consumer. *)
Theorem phi_elim_ptr_functions_same_roots:
  ^phi_elim_in /\ fixed_region_reserved lo C /\
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C.ctx_functions /\
  ptr_run_ok F lo C vs ==>
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions
Proof
  strip_tac >>
  `C'.ctx_functions = MAP phiTransform$transform_function C.ctx_functions` by
    (fs[ctx_pass_stage_def, LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >>
     metis_tac[o2ContractPhiEliminationTheory.phi_elim_pass_step_function]) >>
  fs[EVERY_MEM, MEM_MAP, PULL_EXISTS] >> qx_gen_tac `fn` >> strip_tac >>
  `o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row j fn /\ o2_ptr_ok P fn` by
    fs[o1_ctx_shape_at_def, EVERY_MEM, o2_fn_row_djmp_inv_def] >>
  `wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ fn_pseudos_prefix fn /\
   first_block_no_preds fn /\ first_block_no_phi fn` by
    (fs[o1_fn_shape_at_def, o2UnitShapePropsTheory.fn_shape_ok_at_components] >>
     gvs[o2_fn_row_def, Excl "isPREFIX"]) >>
  `?observed s out.
     fn_pass_step rpolicy (CFP_Simple VP_PhiElimination) observed s fn out` by
    (fs[ctx_pass_stage_def, LIST_REL_EL_EQN, MEM_EL] >> metis_tac[]) >>
  `o2_ptr_ok P (phiTransform$transform_function fn)` by
    (mp_tac phi_elim_function_o2_ptr_ok >> impl_tac
     >- (asm_rewrite_tac[] >>
         match_mp_tac phi_elim_function_ptr_vars >> asm_rewrite_tac[]) >>
     disch_then ACCEPT_TAC) >>
  `wf_function (phiTransform$transform_function fn) /\
   fn_inst_wf (phiTransform$transform_function fn) /\
   wf_ssa (phiTransform$transform_function fn) /\
   first_block_no_phi (phiTransform$transform_function fn)` by
    simp[phiElimCorrectnessTheory.phi_elim_preserves_wf_function,
      phiElimCorrectnessTheory.phi_elim_preserves_fn_inst_wf,
      phiSsaTheory.phi_elim_preserves_wf_ssa] >>
  drule_all venomWeakSsaDefsTheory.wf_ssa_ssa_weak >>
  simp[venomWeakSsaDefsTheory.ssa_weak_def, inline_o2_ptr_reachable_from_defs,
    ssa_form_implies_ptr_defs_ok]
QED

(* The run half of phi_elim_ptr_same_roots, its consumer.
   Route: driver_ptr_run_carry (o2PtrRunDriver), which asks three facts:
   - a pull-back of the output's visits to the source's at one pairing
     relation;
   - boundary_run_ok at that relation;
   - no new DALLOCA: late_or_phi_elim_no_new_dalloca. *)
Theorem phi_elim_ptr_run_same_roots:
  ^phi_elim_in /\ fixed_region_reserved lo C /\
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C.ctx_functions /\
  ptr_run_ok F lo C vs ==>
  ptr_run_ok F lo C' vs
Proof
  cheat
QED

(* The pointer row and its run half across PhiElimination, at one root set
   and one region bound on both sides.  Consumer: phi_elim_run_stage.
   Giver of the added antecedents: src_inv_of's pointer witness, by
   ptr_discipline_of_run_ok. *)
Theorem phi_elim_ptr_same_roots:
  ^phi_elim_in /\ fixed_region_reserved lo C /\
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C.ctx_functions /\
  ptr_run_ok F lo C vs ==>
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions /\
  ptr_run_ok F lo C' vs
Proof
  disch_tac >> conj_tac
  >- first_assum (ACCEPT_TAC o MATCH_MP phi_elim_ptr_functions_same_roots) >>
  first_assum (ACCEPT_TAC o MATCH_MP phi_elim_ptr_run_same_roots)
QED

(* PhiElimination at positions 3, 11, 18.
   - wf_ssa: R8; fn_pseudos_prefix: R10 at 2, 10, 17; the rest: the
     shape. *)
Theorem phi_elim_run_stage:
  ^(stage ``CFP_Simple VP_PhiElimination`` ``[2; 10; 17]`` ``T``)
Proof
  strip_tac >>
  `C'.ctx_entry = C.ctx_entry /\ C'.ctx_global_reserved = C.ctx_global_reserved` by
    fs[ctx_pass_stage_def] >>
  `C'.ctx_functions = MAP phiTransform$transform_function C.ctx_functions` by
    (fs[ctx_pass_stage_def, LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >>
     metis_tac[o2ContractPhiEliminationTheory.phi_elim_pass_step_function]) >>
  `!fn. MEM fn C.ctx_functions ==>
       wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ fn_pseudos_prefix fn /\
       first_block_no_preds fn /\ first_block_no_phi fn` by
    (gen_tac >> disch_tac >>
     `o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row j fn` by
       metis_tac[o1_ctx_shape_at_def, EVERY_MEM, o2_fn_row_djmp_inv_def] >>
     fs[o1_fn_shape_at_def, o2UnitShapePropsTheory.fn_shape_ok_at_components] >>
     gvs[o2_fn_row_def, Excl "isPREFIX"]) >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (simp[LIST_REL_MAP2] >> irule LIST_REL_refl >> simp[] >>
     metis_tac[o2ContractPhiEliminationTheory.phi_elim_fn_bisim_fuel]) >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!fuel. terminates (run_context fuel C vs) ==>
     frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context_frame) >>
     simp[lift_fuel_I] >> metis_tac[o1_ctx_shape_no_intret_at]) >>
  `ctx_sim_fuel I D C C' vs vs` by
    (simp[ctx_sim_fuel_def] >> rpt strip_tac >>
     irule unit_result_rel_dead_result_rel >> irule frame_result_rel_unit >>
     metis_tac[o1_ctx_shape_no_intret_at]) >>
  `^(revert_in ``C:venom_context`` ``C':venom_context``)` by
    (rpt strip_tac >>
     `terminates (run_context fuel C vs)` by simp[terminates_def] >>
     metis_tac[frame_result_rel_revert_payload]) >>
  `^(prefix_in ``C:venom_context`` ``C':venom_context``)` by
    (mp_tac prefix_in_of_fn_events >> impl_tac >-
       (asm_rewrite_tac[] >> simp[LIST_REL_MAP2] >> irule LIST_REL_refl >>
        qx_gen_tac `x` >> simp[] >> strip_tac >>
        `fn_bisim_fuel I x (phiTransform$transform_function x)` by
          metis_tac[o2ContractPhiEliminationTheory.phi_elim_fn_bisim_fuel] >>
        fs[fn_bisim_fuel_def] >> rpt gen_tac >> strip_tac >>
        `gas_events_blocks n ctx (phiTransform$transform_function x) s =
         gas_events_blocks n ctx x s` by
          (irule phiElimCorrectnessTheory.phi_elim_pass_events >>
           fs[fn_entry_state_def]) >>
        qexists_tac `[]` >> simp[] >>
        Cases_on `run_blocks n ctx x s` >> simp[] >>
        qpat_x_assum `!ctx s fuel. _` (qspecl_then [`ctx`, `s`, `n`] mp_tac) >>
        Cases_on `run_blocks n ctx (phiTransform$transform_function x) s` >>
        gvs[terminates_def, frame_result_rel_def, execution_frame_def]) >>
     disch_then ACCEPT_TAC) >>
  `!name. OPTREL (fn_bisim_fuel I) (lookup_function name C.ctx_functions)
       (lookup_function name C'.ctx_functions)` by
    (irule list_rel_lookup_function >> simp[fn_bisim_fuel_def]) >>
  `?name fn lbl. C'.ctx_entry = SOME name /\
       lookup_function name C'.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl` by
    (`?name fn lbl. C.ctx_entry = SOME name /\
       lookup_function name C.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl` by
       (qpat_assum `src_inv_of _ _ _ C vs`
          (strip_assume_tac o PURE_REWRITE_RULE
             [src_inv_of_def, unitMemInvTheory.mem_inv_raw_reachable]) >>
        metis_tac[]) >>
     qpat_x_assum `!name. OPTREL _ _ _` (qspec_then `name` mp_tac) >>
     Cases_on `lookup_function name C'.ctx_functions` >>
     gvs[OPTREL_def, fn_bisim_fuel_def] >> metis_tac[]) >>
  `!fn' inst' s'. raw_reachable vs C' fn' inst' s' ==>
     raw_mem_ok C' fn' inst' s' /\ dload_offset_ok C' fn' inst' s' /\
     dload_headroom_ok C' fn' inst' s'` by
    (rpt gen_tac >> strip_tac >>
     drule_all_then strip_assume_tac (SIMP_RULE bool_ss [] phi_elim_ctx_raw_visits) >>
     fs[src_inv_of_def, unitMemInvTheory.mem_inv_raw_reachable] >> metis_tac[]) >>
  `mem_inv raw_mem_ok C' vs /\ mem_inv dload_offset_ok C' vs /\
   mem_inv dload_headroom_ok C' vs` by
    (PURE_REWRITE_TAC [unitMemInvTheory.mem_inv_raw_reachable] >> metis_tac[]) >>
  `?lo. fixed_region_reserved lo C' /\ ptr_discipline_of F o2_ptr_ok lo C' vs` by
    (`?lo. fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs` by
       metis_tac[src_inv_of_def] >>
     pop_assum (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_run_ok]) >>
     `fixed_region_reserved lo C'` by fs[fixed_region_reserved_def] >>
     drule_all (SIMP_RULE bool_ss [] phi_elim_ptr_same_roots) >>
     simp[ptr_discipline_of_run_ok] >> metis_tac[]) >>
  `taint_within F D C' vs` by
    (drule_all_then strip_assume_tac (SIMP_RULE bool_ss [] phi_elim_taint_observations) >>
     mp_tac (Q.INST [`vs'` |-> `vs`]
       o1ContractLowerDloadTaintTheory.taint_within_observation_transport) >>
     full_simp_tac bool_ss [src_inv_of_def] >> impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  `EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\ fmp_free_ctx C'` by
    (qpat_assum `ctx_pass_stage _ _ _ C C'`
       (strip_assume_tac o PURE_REWRITE_RULE [ctx_pass_stage_def]) >>
     qpat_assum `src_inv_of _ _ _ C vs`
       (strip_assume_tac o PURE_REWRITE_RULE [src_inv_of_def]) >>
     `!g. MEM g C'.ctx_functions ==>
       g.fn_eom = NONE /\ g.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok g` by
       (gen_tac >> disch_tac >>
        qpat_assum `LIST_REL (\f g. ?obs s out. fn_pass_step _ _ obs s f out /\ _) _ _`
          (fn th => qpat_assum `MEM g C'.ctx_functions`
            (strip_assume_tac o BETA_RULE o MATCH_MP LIST_REL_MEM_IMP_R o CONJ th)) >>
        rename1 `fn_pass_step _ _ _ _ f out` >>
        fs[fmp_free_ctx_def, EVERY_MEM] >>
        `pre_fmp_syntax_ok out.fpo_function` by
          metis_tac[o2RowPreFmpTheory.o2_phi_elimination_pre_fmp_syntax_ok] >>
        drule o2ContractPhiEliminationTheory.phi_elim_pass_step_function >>
        simp[phiTransformTheory.transform_function_def, ir_function_accfupds] >>
        metis_tac[]) >>
     simp_tac bool_ss [fmp_free_ctx_def, EVERY_MEM] >> metis_tac[]) >>
  fs[src_inv_of_def] >> qexists_tac `lo` >> simp[]
QED

Theorem af_taint_observations_cut:
  ^af_cut_in ==> ^taint_observations_cut
Proof
  cheat
QED

Theorem af_taint_observations:
  ^af_in ==> ^taint_observations
Proof
  strip_tac >>
  `ctx_same_layout C C'` by metis_tac[af_stage_same_layout] >>
  `EVERY (\fn. wf_ssa fn) C.ctx_functions` by
    (fs[EVERY_MEM, o2_fn_row_djmp_inv_def, o2_fn_row_def, Excl "isPREFIX"] >>
     metis_tac[]) >>
  `?lo. fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs` by
    metis_tac[src_inv_of_def] >>
  pop_assum strip_assume_tac >>
  `ip_steps_ok F (\G tn fn i s. ~decode_stop G tn fn s) vs C C'` by
    (irule af_steps_ok >> metis_tac[]) >>
  metis_tac[ip_request_observations, ip_final_observations]
QED

Triviality ae_events_input:
  MEM j [7; 13; 18; 20; 31; 34] /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\ MEM fn C.ctx_functions ==>
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn
Proof
  strip_tac >>
  `o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row j fn` by
    metis_tac[o1_ctx_shape_at_def, EVERY_MEM, o2_fn_row_djmp_inv_def] >>
  fs[o1_fn_shape_at_def, o2UnitShapePropsTheory.fn_shape_ok_at_components] >>
  gvs[o2_fn_row_def, Excl "isPREFIX"] >>
  metis_tac[venomWeakSsaDefsTheory.wf_ssa_ssa_weak, venomWeakSsaDefsTheory.ssa_weak_def]
QED

Triviality ae_entry_events:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  fn_entry_state fn s ==>
  ?extra.
    gas_events_blocks n C (assign_elim_function fn) s =
      gas_events_blocks n C fn s ++ extra /\
    (terminates (run_blocks n C fn s) ==>
      extra = [] /\ frame_result_rel (run_blocks n C fn s)
        (run_blocks n C (assign_elim_function fn) s))
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`n`, `C`, `fn`, `s`, `s`, `s`]
    assignElimFunctionTheory.assign_elim_run_blocks_events) >>
  simp[stateEquivPropsTheory.state_equiv_refl] >> metis_tac[frame_reach_rules]
QED

(* The Error case of ae_fn_events, at the same fuel: ae_gas_kept with
   gas_kept_events gives the events at the source's own fuel only when the
   source run ends Halt or IntRet.  A copy dropped emits none; where the
   source stops at it, the output's events after it are the extension. *)
Theorem ae_fn_events_at_error:
  MEM j [7; 13; 18; 20; 31; 34] /\
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\
  EVERY (o2_fn_row_djmp_inv j) C.ctx_functions ==>
  LIST_REL (\fn fn'.
      !ctx n s e. fn_entry_state fn s /\ run_blocks n ctx fn s = Error e ==>
        ?extra.
          gas_events_blocks n ctx fn' s = gas_events_blocks n ctx fn s ++ extra)
    C.ctx_functions C'.ctx_functions
Proof
  strip_tac >> drule o2RunAssignElimTheory.ae_stage_functions >> strip_tac >>
  simp[LIST_REL_MAP2, LIST_REL_EL_EQN, EL_MAP] >>
  rpt strip_tac >>
  rename1 `i < LENGTH C.ctx_functions` >>
  rename1 `run_blocks fuel ctx (EL i C.ctx_functions) s = Error e` >>
  `MEM (EL i C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
  drule_all ae_events_input >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `ctx`, `n` |-> `fuel`, `fn` |-> `EL i C.ctx_functions`]
    ae_entry_events) >>
  simp[terminates_def]
QED

(* The function-pair premise of prefix_in_of_fn_events across
   AssignElimination, on the first four antecedents of ae_run_stage_same.
   Givers:
   - the function map, names and entry labels: ae_stage_functions and
     assign_elim_pin_fn_bisim_fuel, which also gives the ending runs;
   - wf_function, fn_inst_wf, o2_label_positions_ok: the O2 shape;
   - ssa_form, fn_defs_reach_uses: R8, and R9 at 20;
   - fn_entry_state: the lift, in the conclusion.
   Owed: the events at the same fuel, a copy dropped emitting none. *)
Theorem ae_fn_events:
  MEM j [7; 13; 18; 20; 31; 34] /\
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\
  EVERY (o2_fn_row_djmp_inv j) C.ctx_functions ==>
  ^(prefix_in_of_fn_events |> concl |> dest_imp |> fst |> strip_conj |> hd)
Proof
  strip_tac >>
  drule o2RunAssignElimTheory.ae_stage_functions >> strip_tac >>
  drule_all ae_fn_events_at_error >> strip_tac >>
  simp[LIST_REL_MAP2, LIST_REL_EL_EQN, EL_MAP] >>
  gen_tac >> strip_tac >> rename1 `i < LENGTH C.ctx_functions` >>
  `MEM (EL i C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
  drule_all ae_events_input >> strip_tac >>
  `fn_bisim_fuel I (EL i C.ctx_functions) (assign_elim_function (EL i C.ctx_functions))` by
    simp[assignElimPassProofsTheory.assign_elim_pin_fn_bisim_fuel] >>
  qpat_x_assum `fn_bisim_fuel I _ _`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) o
     SIMP_RULE (srw_ss()) [fn_bisim_fuel_def]) >>
  asm_rewrite_tac[] >>
  map_every qx_gen_tac [`ctx`, `fuel`, `s`] >> strip_tac >>
  Cases_on `run_blocks fuel ctx (EL i C.ctx_functions) s`
  >~ [`run_blocks fuel ctx (EL i C.ctx_functions) s = Error e`]
  >- (qpat_x_assum `LIST_REL _ C.ctx_functions C'.ctx_functions` mp_tac >>
      simp[LIST_REL_MAP2, LIST_REL_EL_EQN, EL_MAP] >> metis_tac[]) >>
  mp_tac (Q.INST [`C` |-> `ctx`, `n` |-> `fuel`, `fn` |-> `EL i C.ctx_functions`]
    ae_entry_events) >>
  impl_tac >- asm_rewrite_tac[] >>
  simp[terminates_def] >>
  strip_tac >>
  Cases_on `run_blocks fuel ctx (assign_elim_function (EL i C.ctx_functions)) s` >>
  fs[frame_result_rel_def, execution_frame_def]
QED

(* AssignElimination at positions 8, 14, 19, 21, 32, 35, same state.  Not
   a corollary of the landed gas-form ae_run_stage, which picks the
   source state existentially; it follows from the lemmas under it:
   ae_stage_functions, assign_elim_pin_fn_bisim_fuel,
   fn_bisim_fuel_run_context, and the ae_keep2 pointer, taint and memory
   carries.
   - o2_src_pre: ssa_form and fn_defs_reach_uses from R8 (R9 at 20), the
     rest from the input invariant. *)
Theorem ae_run_stage_same:
  ^(stage ``CFP_Simple VP_AssignElimination`` ``[7; 13; 18; 20; 31; 34]`` ``T``)
Proof
  strip_tac >>
  drule o2RunAssignElimTheory.ae_stage_functions >> strip_tac >>
  `C'.ctx_entry = C.ctx_entry /\ C'.ctx_global_reserved = C.ctx_global_reserved`
    by fs[ctx_pass_stage_def] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!fn. MEM fn C.ctx_functions ==>
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\ ssa_weak fn /\
    EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)` by
    (gen_tac >> strip_tac >>
     `o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row j fn` by
       metis_tac[o1_ctx_shape_at_def, EVERY_MEM, o2_fn_row_djmp_inv_def] >>
     fs[o1_fn_shape_at_def, o2UnitShapePropsTheory.fn_shape_ok_at_components] >>
     gvs[o2_fn_row_def, Excl "isPREFIX"] >>
     metis_tac[venomWeakSsaDefsTheory.wf_ssa_ssa_weak]) >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (simp[LIST_REL_MAP2, LIST_REL_EL_EQN, EL_MAP] >> rpt strip_tac >>
     irule assignElimPassProofsTheory.assign_elim_pin_fn_bisim_fuel >> metis_tac[venomWeakSsaDefsTheory.ssa_weak_def, EL_MEM]) >>
  `!fuel. terminates (run_context fuel C vs) ==>
     frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context_frame) >>
     simp[lift_fuel_I] >> metis_tac[o1_ctx_shape_no_intret_at]) >>
  `ctx_sim_fuel I D C C' vs vs` by
    (simp[ctx_sim_fuel_def] >> rpt strip_tac >>
     irule unit_result_rel_dead_result_rel >> irule frame_result_rel_unit >>
     metis_tac[o1_ctx_shape_no_intret_at]) >>
  `^(revert_in ``C:venom_context`` ``C':venom_context``)` by
    (rpt strip_tac >>
     `terminates (run_context fuel C vs)` by simp[terminates_def] >>
     metis_tac[frame_result_rel_revert_payload]) >>
  `^(prefix_in ``C:venom_context`` ``C':venom_context``)` by
    (mp_tac prefix_in_of_fn_events >>
     impl_tac >- (asm_rewrite_tac[] >> drule_all ae_fn_events >> simp[]) >>
     disch_then ACCEPT_TAC) >>
  `?lo. fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs` by
    metis_tac[src_inv_of_def] >>
  pop_assum strip_assume_tac >>
  `o2_src_pre D lo C vs` by
    (simp[o2RunAssignElimTheory.o2_src_pre_def, EVERY_MEM] >> metis_tac[venomWeakSsaDefsTheory.ssa_weak_def]) >>
  drule_all ae_keep2_mem_inv >> strip_tac >>
  drule_all ae_keep2_taint_within >> strip_tac >>
  drule_all ae_keep2_ptr_run_carry >> strip_tac >>
  `?P. EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C.ctx_functions` by
    metis_tac[ptr_discipline_of_run_ok] >>
  pop_assum strip_assume_tac >>
  `EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions` by
    (qpat_assum `C'.ctx_functions = MAP _ _` (fn th => REWRITE_TAC[th]) >>
     simp[EVERY_MAP, combinTheory.o_DEF, EVERY_MEM] >>
     gen_tac >> strip_tac >>
     rename1 `MEM f C.ctx_functions` >>
     `wf_function f /\ fn_inst_wf f /\ first_block_no_phi f /\ ssa_weak f /\
       EVERY (inst_shape_ok_at ShapeO2) (fn_insts f)` by metis_tac[] >>
     `o2_ptr_ok P f` by fs[EVERY_MEM] >>
     drule_all o2AssignElimPtrTheory.assign_elim_pin_ptr_carry >> strip_tac >> simp[] >>
     `first_block_no_phi (assign_elim_function f)` by
       (qpat_x_assum `first_block_no_phi f`
          (assume_tac o REWRITE_RULE[first_block_no_phi_def]) >>
        Cases_on `f.fn_blocks` >- fs[wf_function_def, fn_has_entry_def] >>
        fs[first_block_no_phi_def, assignElimDefsTheory.assign_elim_function_def,
           passTransformTheory.function_map_transform_def, EVERY_MEM,
           assignElimStructureTheory.pin_list_mem, passSharedDefsTheory.subst_operands_map_def, PULL_EXISTS] >>
        metis_tac[]) >>
     `assign_elim_pin_label_safe f` by metis_tac[assignElimPassProofsTheory.assign_elim_pin_shape_o2_label_safe] >>
     metis_tac[inline_o2_ptr_reachable_from_defs, venomWeakSsaDefsTheory.ssa_weak_def, ssa_form_implies_ptr_defs_ok,
               assignElimPassProofsTheory.assign_elim_pin_preserves_wf_function, assignElimPassProofsTheory.assign_elim_pin_preserves_fn_inst_wf]) >>
  `EVERY (\f. f.fn_eom = NONE) C'.ctx_functions /\ fmp_free_ctx C'` by
    (`!g. MEM g C'.ctx_functions ==>
       g.fn_eom = NONE /\ g.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok g` by
       (gen_tac >> disch_tac >>
        qpat_x_assum `LIST_REL (fn_bisim_fuel I) _ _` kall_tac >>
        qpat_x_assum `ctx_pass_stage _ _ _ _ _`
          (strip_assume_tac o REWRITE_RULE[ctx_pass_stage_def]) >>
        drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP_R >>
        rename1 `fn_pass_step _ _ _ _ f out` >>
        `ssa_form f` by metis_tac[venomWeakSsaDefsTheory.ssa_weak_def] >>
        `f.fn_eom = NONE /\ f.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok f` by
          (fs[src_inv_of_def, fmp_free_ctx_def, EVERY_MEM] >> metis_tac[]) >>
        drule_all o2RowPreFmpTheory.o2_assign_elimination_pre_fmp_syntax_ok >>
        strip_tac >>
        fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
           venomPassDispatcherTheory.fn_pass_output_def, assignElimDefsTheory.assign_elim_function_def,
           passTransformTheory.function_map_transform_def] >> gvs[]) >>
     simp[fmp_free_ctx_def, EVERY_MEM] >> metis_tac[]) >>
  fs[src_inv_of_def, ptr_discipline_of_run_ok, fixed_region_reserved_def] >>
  metis_tac[]
QED

(* LoadElimination at positions 17, 26.  The row at the input and nothing
   else from outside.
   - le_sites_ok: derived inside the stage in the run induction from the
     row at the input and the run's history; supplier: the early adapter;
   - o2_stale_run_ok: slot 2 at the input, as at 29; the adapter's;
   - no MEMTOP: R1; wf_ssa: R8; the pointer roots and address facts: the
     input row's o2_ptr_ok; the name bound: the stage step's supply.
   Owed inside the proof:
   - every entered frame is reached without passing a decode stop: the
     bridge the adapter needs;
   - a padded variant of the lift: frame_result_rel compares memory
     exactly, le_exec_equiv only up to trailing zeros, which
     dead_result_rel does not read;
   - callee entries under C': the lift's callee-entry fact, at
     E = (\fn s. ~s.vs_call_ctx.cc_static /\ le_sites_ok C' fn s), at the
     entry state and at every INVOKE's setup state; ~cc_static from
     o1_run_state_ok at the start and setup_callee keeping vs_call_ctx;
     le_sites_ok owed, the early adapter over C' with the walk's row at
     SUC j; the congruence for le_exec_equiv UNIV: ru45_padded_run, under
     R1's no MEMTOP in C and C'; le_exec_equiv kept by setup_callee and
     by the return merge: owed.
   To be folded from run_context_lift_general as a placeholder. *)
Theorem le_run_stage:
  ^(stage ``CFP_Simple VP_LoadElimination`` ``[16; 25]`` ``o2_stale_run_ok C vs``)
Proof
  cheat
QED

(* CSE at position 34.
   - wf_ssa: R8 at 33; the separation fact: derived inside, supplier the
     early adapter;
   - o2_stale_run_ok: the adapter's; its supplier at 33 is owed;
   - the landed theorem's no-ALLOCA, no-DALLOCA premises are not facts at
     33 (R11 starts at 37; the shape admits DALLOCA): not taken.
   To be folded from run_context_lift_general as a placeholder. *)
Theorem cse_run_stage:
  ^(stage ``CFP_CSE 6`` ``[33]`` ``o2_stale_run_ok C vs``)
Proof
  cheat
QED

(* FmpLowering at 37, reflection: fmp_handoff's per-function antecedents
   and fmp_stretch_fn_rel's per-entry ones (the gas pads included), and an
   output run that is not an Error gives an input run that is not, at some
   fuel.  Supplier: the landed fmp_handoff (o2FmpHandoffProof), whose
   runs_rel has this as its second half. *)
Theorem fmp_handoff_reflects:
  MEM g (ctx_fn_names C) /\
  lookup_function (form 37 g).fn_name (all_at C form 37).ctx_functions =
    SOME (form 37 g) /\
  lookup_function (form 37 g).fn_name (stretch_ctx C form 38 g).ctx_functions =
    SOME (form 38 g) /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp (form 37 g) out /\
  out.fpo_function = form 38 g /\
  fmp_lowering_view (stretch_ctx C form 38 g) (form 37 g) observed /\
  fmp_stretch_callees Del (all_at C form 37) (stretch_ctx C form 38 g) vs' fmp eom
    (form 37 g) /\
  fmp_stretch_root D (all_at C form 37) (stretch_ctx C form 38 g) vs' fmp eom gs /\
  fmp_stretch_entry D (all_at C form 37) (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl (form 37 g) (form 38 g) ei s t /\
  (!fuel. gas_event_pad (\e. FST e <> (form 37 g).fn_name /\ Del e)
     (gas_events_blocks fuel (all_at C form 37) (form 37 g) s)
     s.vs_gas_readings t.vs_gas_readings) /\
  (!fuel.
     ((?ir u. run_blocks fuel (all_at C form 37) (form 37 g) s = IntRet ir u) \/
      (?u. run_blocks fuel (all_at C form 37) (form 37 g) s = Halt u)) ==>
     DROP (gas_count_blocks fuel (all_at C form 37) (form 37 g) s) s.vs_gas_readings =
     DROP (LENGTH (FILTER (\e. ~(FST e <> (form 37 g).fn_name /\ Del e))
             (gas_events_blocks fuel (all_at C form 37) (form 37 g) s)))
       t.vs_gas_readings) ==>
  !k. terminates (run_blocks k (stretch_ctx C form 38 g) (form 38 g) t) ==>
      ?j. terminates (run_blocks j (all_at C form 37) (form 37 g) s)
Proof
  cheat
QED

(* CSE at stretch position 53 (EL 52 of o2_fn_passes), in
   mid_ru45_fixed_filling's form.
   - wf_function, fn_inst_wf: the shape; wf_ssa: R8 at 52; no ALLOCA: R11;
   - the landed no-DALLOCA, no-BUMP premise is replaced by the shared site
     premise at the input, which the separation guard carried from
     FmpLowering's output gives (separation route of 2026-12-20);
   - no gas event is deleted: CSE leaves every GAS instruction as it is;
   - no MEMTOP: mid_frame_eq fixes memory by read_byte, not its length.
     Supplier: the row's opcode absences, as at mid_ru45_fixed_filling. *)
Theorem cse_late_run_stage:
  MEM g (ctx_fn_names C0) /\
  lookup_function g (stretch_ctx C0 form 52 g).ctx_functions = SOME (form 52 g) /\
  lookup_function g (stretch_ctx C0 form 53 g).ctx_functions = SOME (form 53 g) /\
  fn_pass_step rpolicy (CFP_CSE 20) observed sp (form 52 g) out /\
  out.fpo_function = form 53 g /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C0 form 52 g) (form 52 g) /\
  wf_ssa (form 52 g) /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form 52 g)) /\
  fn_calls_within (\h. list_precedes h g names) (form 52 g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C0)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C0 form 52 g).ctx_functions /\
  (!s. Guard (stretch_ctx C0 form 52 g) (form 52 g) s ==>
       le_sites_ok (stretch_ctx C0 form 52 g) (form 52 g) s) ==>
  mid_fn_rel Guard (\e. F)
    (stretch_ctx C0 form 52 g) (stretch_ctx C0 form 53 g) (form 52 g) (form 53 g)
Proof
  cheat
QED

(* ===== The per-position family ===== *)

fun at a = ``all_at C form ^a``;
val k = ``k:num``;
val k1 = ``k - 1:num``;

(* At each position of o2_prefix_mid's domain whose pass is stated above,
   the step: exactly the stage of EL (k - 1) o2_fn_passes at j = k - 1.
   Its antecedents are o2_prefix_mid's over the row instance, without
   LoadElimination's run sites, and the stages' own antecedents guarded
   by position, each to be mirrored by the consumer: 7 and 13
   (SimplifyCFG's no DJMP), 9 (Mem2Var), 10 (MakeSSA), 17 and
   26 (LoadElimination's stale fact), 29 (dead stores), 34 (CSE's stale
   fact).  callee_first at row 26 is o2_prefix_mid's own antecedent.
   ptr_defs_ok's suppliers: at row 1 the inliner's O2 stage invariant, then
   simplify_cfg_ptr_defs_ok_o2; at row 9 m2v_stage_static_o2_ptr_ok.
   The step supplies are asked at every position (AlgebraicOptimization reads
   them; MakeSSA's steps at 2 and 10 choose their own,
   make_ssa_pass_step_replay). *)
Triviality o2_run_stage_positions:
  k <= 36 /\ 2 <= k /\ ~MEM k [24; 25; 28; 30; 31; 33; 36] ==>
  MEM k [7; 13; 23; 6; 12; 20; 9; 2; 3; 4; 5; 8; 10; 11;
         14; 15; 16; 17; 18; 19; 21; 22; 26; 27; 29; 32; 34; 35]
Proof
  qid_spec_tac `k` >>
  REWRITE_TAC [GSYM AND_IMP_INTRO, DECIDE ``k <= 36 <=> k < 37``] >>
  CONV_TAC (TOP_DEPTH_CONV (numLib.BOUNDED_FORALL_CONV EVAL)) >> simp[]
QED

fun run_stage_at j th =
  gvs[o2_fn_passes_def] >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`j` |-> j] th)) >>
  fs[o1_run_state_ok_def] >> metis_tac[];

Theorem o2_run_stage_family:
  2 <= k /\ k <= 36 /\ ~MEM k [24; 25; 28; 30; 31; 33; 36] /\
  ctx_pass_stage rpolicy (EL (k - 1) o2_fn_passes) view ^(at k1) ^(at k) /\
  o1_ctx_shape_at ShapeO2 ^(at k1) /\
  EVERY (o2_fn_row_djmp_inv (k - 1)) ^(at k1).ctx_functions /\
  dead_wf D /\
  (MEM (k - 1) [1; 9] ==>
     ctx_invoke_param_arity_ok ^(at k1) /\
     ?P. EVERY (\fn. o2_ptr_ok P fn /\ ptr_defs_ok P fn) ^(at k1).ctx_functions) /\
  o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D ^(at k1) vs /\
  ^(scfg_no_djmp k1 (at k1)) /\
  ^(ok_supply_steps ``EL (k - 1) o2_fn_passes`` (at k1) (at k)) /\
  (k = 9 ==>
     EVERY m2v_promotable_wf ^(at k1).ctx_functions /\
     EVERY m2v_return_size_bounded ^(at k1).ctx_functions) /\
  (k = 27 ==> ?names. callee_first names ^(at k1).ctx_functions) /\
  (MEM k [17; 26; 34] ==> o2_stale_run_ok ^(at k1) vs) /\
  (k = 29 ==>
     o2_stale_run_ok ^(at k1) vs /\
     (* a row conjunct (27 <= k <= 30) in the newer row text, blob
        db993626; leaves with it *)
     (!fn i. MEM fn ^(at k1).ctx_functions /\ MEM i (fn_insts fn) ==>
        i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
     (!fn i l. MEM fn ^(at k1).ctx_functions /\ MEM i (fn_insts fn) /\
        MEM (Label l) (inst_value_operands i) ==>
        IS_SOME (FLOOKUP vs.vs_labels l))) ==>
  ctx_sim_fuel I D ^(at k1) ^(at k) vs vs /\
  src_inv_of F o2_ptr_ok D ^(at k) vs /\
  ^(revert_in (at k1) (at k)) /\
  ^(prefix_in (at k1) (at k))
  (* slot 2: the stale-pointer fact *)
Proof
  strip_tac >>
  drule_all o2_run_stage_positions >> REWRITE_TAC [MEM] >> strip_tac
  >- run_stage_at `6` scfg_run_stage
  >- run_stage_at `12` scfg_run_stage
  >- run_stage_at `22` scfg_run_stage
  >- suspend "sccp5"
  >- suspend "sccp11"
  >- suspend "sccp19"
  >- run_stage_at `8` m2v_run_stage
  >- run_stage_at `1` make_ssa_run_stage
  >- run_stage_at `2` phi_elim_run_stage
  >- suspend "af3"
  >- run_stage_at `4` ao_run_stage
  >- run_stage_at `7` ae_run_stage_same
  >- run_stage_at `9` make_ssa_run_stage
  >- run_stage_at `10` phi_elim_run_stage
  >- run_stage_at `13` ae_run_stage_same
  >- suspend "af14"
  >- run_stage_at `15` ao_run_stage
  >- run_stage_at `16` le_run_stage
  >- run_stage_at `17` phi_elim_run_stage
  >- run_stage_at `18` ae_run_stage_same
  >- run_stage_at `20` ae_run_stage_same
  >- run_stage_at `21` rta_run_stage
  >- run_stage_at `25` le_run_stage
  >- run_stage_at `26` lower_dload_run_stage
  >- run_stage_at `28` dse_memory_run_stage
  >- run_stage_at `31` ae_run_stage_same
  >- run_stage_at `33` cse_run_stage >>
  run_stage_at `34` ae_run_stage_same
QED

(* ===== Trial 1: the threaded history walk ===== *)

val no_stop = ``\G tn fn (i:instruction) s. ~decode_stop G tn fn s``;

(* A target point with its history is paired by P with a source point the
   source run reaches under Q, with that point's own frame_history.  New
   proof-side definition: the induction below threads the source history
   along the target's frame_history; no second notion of history. *)
Definition hist_thread_def:
  hist_thread Q vs C P stk' PG' G' tn' fn' j t
    (hs':(instruction # venom_state) list list)
    (h':(instruction # venom_state) list) <=>
    ?stk PG G tn fn i s hs h.
      frame_history vs C stk PG G tn fn i s hs h /\
      frame_reachable_while F Q vs C stk PG G tn fn i s /\
      P stk PG G tn fn i s hs h stk' PG' G' tn' fn' j t hs' h'
End

(* The walk invariant at a target history point: the escape Ex, or the
   point is reached under Qtgt and threaded. *)
val hinv = ``\stk PG G tn fn j t (hs:(instruction # venom_state) list list)
  (h:(instruction # venom_state) list).
  Ex stk PG G tn fn j t hs h \/
  frame_reachable_while F Qtgt vs' C' stk PG G tn fn j t /\
  hist_thread Qsrc vs C P stk PG G tn fn j t hs h``;

(* What the lockstep form gives at the arrived point. *)
val harr = ``\stk PG G tn fn j t.
  frame_reachable_while F Qtgt vs' C' stk PG G tn fn j t ==>
  pullback_at F Qsrc vs C B stk PG G tn fn j t \/ X G tn fn j t``;

(* The step obligations, one per rule of frame_history on the target:
   entry, next, block, call, return. *)
val hist_obls = nb ``
  (!name fn lbl inst s1.
     C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl /\
     enters_block fn
       (vs' with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) s1 /\
     active_inst fn inst s1 /\ ^harr [] [] FEMPTY entry_taint fn inst s1 ==>
     ^hinv [] [] FEMPTY entry_taint fn inst s1 [] [(inst,s1)]) /\
  (!stk PG G tn fn inst inst' s s' fuel hs h.
     ^hinv stk PG G tn fn inst s hs h /\
     frame_history vs' C' stk PG G tn fn inst s hs h /\ active_inst fn inst s /\
     ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel C' inst s = OK s' /\
     active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
     ^harr stk PG (step_prov PG G inst s') (step_taint inst s s' tn) fn inst'
       (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
     ^hinv stk PG (step_prov PG G inst s') (step_taint inst s s' tn) fn inst'
       (s' with vs_inst_idx := SUC s.vs_inst_idx) hs
       (h ++ [(inst',s' with vs_inst_idx := SUC s.vs_inst_idx)])) /\
  (!stk PG G tn fn inst inst' s s' s1 fuel hs h.
     ^hinv stk PG G tn fn inst s hs h /\
     frame_history vs' C' stk PG G tn fn inst s hs h /\ active_inst fn inst s /\
     is_terminator inst.inst_opcode /\ step_inst fuel C' inst s = OK s' /\
     ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 /\
     ^harr stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn) fn inst' s1 ==>
     ^hinv stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn) fn inst' s1 hs
       (h ++ [(inst',s1)])) /\
  (!stk PG G tn caller inv s nm ops callee args cs s1 inst hs h.
     ^hinv stk PG G tn caller inv s hs h /\
     frame_history vs' C' stk PG G tn caller inv s hs h /\
     active_inst caller inv s /\
     inv.inst_opcode = INVOKE /\ decode_invoke inv = SOME (nm, ops) /\
     lookup_function nm C'.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee inst s1 /\
     ^harr (<| cf_fn := caller; cf_inst := inv; cf_state := s;
               cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
       (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) callee inst s1 ==>
     ^hinv (<| cf_fn := caller; cf_inst := inv; cf_state := s;
               cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
       (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) callee inst s1
       (h::hs) [(inst,s1)]) /\
  (!f stk PG G tn fn rinst s ret s_end s' inst' fuel hs h caller_h.
     ^hinv (f::stk) PG G tn fn rinst s (caller_h::hs) h /\
     frame_history vs' C' (f::stk) PG G tn fn rinst s (caller_h::hs) h /\
     active_inst fn rinst s /\
     step_inst fuel C' rinst s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME s' /\
     active_inst f.cf_fn inst'
       (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
     ^harr stk f.cf_params
       (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
       f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     ^hinv stk f.cf_params
       (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
       f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) hs
       (caller_h ++ [(inst',s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)]))``;

(* The lockstep form: every target point reached under Qtgt has a source
   point reached under Qsrc, paired by B, or is an X point. *)
val hist_h1 = ``
  !stk PG G tn fn j t.
    frame_reachable_while F Qtgt vs' C' stk PG G tn fn j t ==>
    pullback_at F Qsrc vs C B stk PG G tn fn j t \/ X G tn fn j t``;

(* The one induction: every target history point satisfies the walk
   invariant.  hist_pulls_back follows at Qsrc = Qtgt = the no-stop guard,
   from an Ex that gives no stale access at a no-stop-reached point, with
   H the frame view of P. *)
Theorem hist_thread_walk:
  ^hist_h1 /\ ^hist_obls ==>
  !stk PG G tn fn j t hs h.
    frame_history vs' C' stk PG G tn fn j t hs h ==>
    ^(nb ``^hinv stk PG G tn fn j t hs h``)
Proof
  cheat
QED

(* An instance of the obligations: the named variables replaced. *)
fun hist_inst pairs =
  let
    val tm = mk_conj (hist_h1, hist_obls)
    val fvs = free_vars tm
    fun bind (n, r) =
      map (fn v => v |-> Term.inst (match_type (type_of r) (type_of v)) r)
        (filter (fn v => fst (dest_var v) = n) fvs)
  in
    nb (subst (List.concat (map bind pairs)) tm)
  end;

(* From the threaded walk to the landed stale carry (driver_stale_run_carry):
   hist_thread_walk gives hist_pulls_back and stale_boundary_ok at H, the frame
   view of P.  The first hypothesis is what a *_hist_thread_steps text
   concludes.  The other two, per pass:
   - an escape point reached under the guard touches no stale pointer.  An
     earlier stop contradicts the guard, as in the landed dse_hist_walk; the
     stop arm of AssignElimination says it itself;
   - P carries the access: a conjunct of ae_pair_P and aligned_P; at
     dse_pair_P the landed dse_round_stale_boundary_ok; at ms_pair_P owed. *)
Theorem hist_thread_stale_run_carry:
  ^(hist_inst [("Qsrc", no_stop), ("Qtgt", no_stop)]) /\
  (!stk PG G tn fn j t hs h.
     Ex stk PG G tn fn j t hs h /\
     frame_history vs' C' stk PG G tn fn j t hs h /\
     frame_reachable_while F ^no_stop vs' C' stk PG G tn fn j t ==>
     !stale. dse_stale_access_ok stale j t) /\
  (!stk PG G tn fn i s hs h stk' PG' G' tn' fn' j t hs' h'.
     P stk PG G tn fn i s hs h stk' PG' G' tn' fn' j t hs' h' /\
     dse_stale_access_ok (dse_stale_vars fn PG h) i s ==>
     dse_stale_access_ok (dse_stale_vars fn' PG' h') j t) /\
  o2_stale_run_ok C vs ==>
  o2_stale_run_ok C' vs'
Proof
  cheat
QED

val prior_stop = ``\stk PG G tn fn j t hs (h:(instruction # venom_state) list).
  ?k. SUC k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL k h))``;

(* "Stale variables have provenance", stated once beside o2_stale_run_ok:
   at every frame_history point of any run, in the frame and at every
   saved caller.  No context or pass hypothesis, so one statement supplies
   every position:
     positions 1-28 (all, SimplifyCFG to RemoveUnusedVariables): this
     theorem at the point's own history; nothing carried per pass.
   A stale mark is set only where the variable gets an entry: DALLOCA on a
   variable that has one, ADD/SUB/ASSIGN through first_prov's operand, a
   PHI through phi_prov's; every removal from G removes the output from
   the stale set too. *)
Theorem dse_stale_vars_have_prov:
  frame_history vs C stk PG G tn fn inst s hs h ==>
  dse_stale_vars fn PG h SUBSET FDOM G /\
  LIST_REL (\f h0. dse_stale_vars f.cf_fn f.cf_params h0 SUBSET FDOM f.cf_prov)
    stk hs
Proof
  cheat
QED

(* (a) Dead-store memory round: the obligations at the landed
   dse_hist_walk's pair (o2DsePair, dse_hist_pair), Ex its first disjunct,
   X = T (its case split builds the source point itself), so its five
   resumed cases (entry, next with its deleted sub-case, block, call,
   return) are the five obligations; dse_hist_pair is the walk invariant
   with the conjuncts reordered.  Premises: dse_round_hist_premises,
   verbatim. *)
val dse_pair_P = ``\stk PG G tn fn inst s hs h stk' PG' G' tg fn' j t hs' h'.
  PG' = PG /\ G' = G /\
  ?Pd Fr.
    fn' = dse_single_pass (ids fn) AddrSp_Memory fn /\
    j = dse_inst (ids fn) AddrSp_Memory inst /\
    LIST_REL (\f g.
      g.cf_fn = dse_single_pass (ids f.cf_fn) AddrSp_Memory f.cf_fn /\
      g.cf_inst = f.cf_inst /\ g.cf_params = f.cf_params /\ g.cf_prov = f.cf_prov /\
      ?saved saved_tg.
        taint_agree (ctx_has_dalloca C) D {} saved f.cf_state g.cf_state /\
        taint_below_free {} saved_tg saved /\
        saved.t_var = f.cf_tvar /\ saved_tg.t_var = g.cf_tvar) stk stk' /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn /\
    dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) (ids fn)
      fn h s Pd /\
    EVERY (\(_,(_,z)). 0 < z) Pd /\ dse_free_fresh fn (ids fn) h s Pd Fr /\
    dse_stale_vars fn' PG h' = dse_stale_vars fn PG h /\
    LIST_REL (\(f',h0') (f,h0).
        dse_stale_vars f'.cf_fn f'.cf_params h0' =
        dse_stale_vars f.cf_fn f.cf_params h0)
      (ZIP (stk',hs')) (ZIP (stk,hs))``;

Theorem dse_hist_thread_steps:
  C' = C with ctx_functions :=
    MAP (\fn. dse_single_pass (ids fn) AddrSp_Memory fn) C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ EVERY wf_ssa C.ctx_functions /\
  o2_stale_run_ok C vs /\
  (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
     i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
  (!fn i l. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
     MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP vs.vs_labels l)) /\
  (!fn bb idx inst.
     MEM fn C.ctx_functions /\ MEM bb fn.fn_blocks /\
     idx < LENGTH bb.bb_instructions /\ EL idx bb.bb_instructions = inst /\
     inst.inst_id IN ids fn ==>
     is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
     effects_in_space AddrSp_Memory inst /\
     (ml_is_fixed (bp_get_write_location (dfg_build_function fn)
                     (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory) \/
      IS_SOME (bp_get_write_location (dfg_build_function fn)
                 (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory).ml_alloca) /\
     ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY (bp_analyze (cfg_analyze fn) fn)
       (bp_get_write_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
         inst AddrSp_Memory) AddrSp_Memory fn bb idx) ==>
  ^(hist_inst [("Qsrc", no_stop), ("Qtgt", no_stop), ("vs'", ``vs:venom_state``),
               ("X", ``\G tn fn (j:instruction) (t:venom_state). T``),
               ("Ex", prior_stop), ("P", dse_pair_P)])
Proof
  cheat
QED

(* (b) AssignElimination.  The pullback with the stopped-target arm in
   place of pullback_or_stopped's: a target at a decode stop with no stale
   access needs no source partner.  ae_keep2_pullback_cases' cases with
   that arm. *)
val ae_stop_arm = ``\G tn fn (j:instruction) t.
  decode_stop G tn fn t /\ !stale. dse_stale_access_ok stale j t``;

Theorem ae_keep2_stale_through_stop:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs ==>
  pullback_cases F ^no_stop vs C'
    (\stk' PG' G' tn' fn' j t.
       pullback_at F ^no_stop vs C (ae_keep2_pair C') stk' PG' G' tn' fn' j t \/
       ^ae_stop_arm G' tn' fn' j t)
Proof
  cheat
QED

(* The AssignElimination pair with histories: ae_keep2_pair, the target's
   stale set within the source's in the frame and at every saved caller,
   and the stale access carried at the pair.  Ex: an earlier decode-abort
   point, or the stop arm at the point. *)
val ae_pair_P = ``\stk PG G tn fn i s hs h stk' PG' G' tn' fn' j t hs' h'.
  ae_keep2_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  dse_stale_vars fn' PG' h' SUBSET dse_stale_vars fn PG h /\
  (dse_stale_access_ok (dse_stale_vars fn PG h) i s ==>
   dse_stale_access_ok (dse_stale_vars fn' PG' h') j t) /\
  LIST_REL (\(f,h0) (f',h0').
      dse_stale_vars f'.cf_fn f'.cf_params h0' SUBSET
      dse_stale_vars f.cf_fn f.cf_params h0)
    (ZIP (stk,hs)) (ZIP (stk',hs'))``;

val ae_escape = ``\stk PG G tn fn j t hs (h:(instruction # venom_state) list).
  (?k. SUC k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL k h))) \/
  ^ae_stop_arm G tn fn j t``;

(* The first conjunct is ae_keep2_stale_through_stop through
   frame_pullback_rel; the step cases are owed.  Deleted copies: the
   source takes them by frame_history's next rule inside a case, from the
   old source history.
   - wf_function of C': refutes a stop at a terminator or INVOKE at call
     and return, as dse_hist_prior_stop does; supplied by the walk's shape
     at the output position (o1_ctx_shape_at ShapeO2, o2_schedule_stages'
     shape conjunct at stage k). *)
Theorem ae_hist_thread_steps:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\ EVERY wf_function C'.ctx_functions ==>
  ^(hist_inst [("Qsrc", no_stop), ("Qtgt", no_stop), ("vs'", ``vs:venom_state``),
               ("B", ``ae_keep2_pair C'``), ("X", ae_stop_arm),
               ("Ex", ae_escape), ("P", ae_pair_P)])
Proof
  cheat
QED

(* ===== Trial 2: MakeSSA's renaming keeps stale membership ===== *)

(* Stale membership agrees across the names sg pairs (target to source). *)
fun stale_agree sg S S' =
  ``!x' x. FLOOKUP ^sg x' = SOME x ==> (x' IN ^S' <=> x IN ^S)``;

(* A paired step (the lockstep's R T case): the outputs pair by
   out_rename_ok, the operands by inst_pair, the provenance by
   vars_ghost_rel, the fmp fields by state_rel. *)
Theorem make_ssa_stale_step_pair:
  current_lockstep_rel fn fn' A renamed H events T (inst,s) sg (inst',s') /\
  inst_pair sg inst inst' /\ state_rel sg s s' /\
  out_rename_ok sg inst.inst_outputs inst'.inst_outputs sg1 /\
  vars_ghost_rel sg G tv G' tv' /\
  ^(stale_agree ``sg:(string,string) fmap`` ``stale:string set`` ``stale':string set``) ==>
  ^(stale_agree ``sg1:(string,string) fmap`` ``dse_stale_step G stale inst s``
      ``dse_stale_step G' stale' inst' s'``)
Proof
  cheat
QED

(* An unpaired output copy (the lockstep's R F case, the cleanup tail):
   the source stays; the copy's output pairs with its source's pairing or
   an input alias, whose stale membership agrees after the PHIs.  A stale
   target variable has an entry in G' (dse_stale_vars_have_prov at the
   target point), so the copy marks its output when its operand is
   stale. *)
Theorem make_ssa_stale_step_copy:
  current_lockstep_rel fn fn' A renamed H events F (inst,s) sg (inst',s') /\
  copy_rename_ok fn s sg inst' sg1 /\
  vars_ghost_rel sg G tv G' tv' /\
  (!v. v IN stale' ==> v IN FDOM G') /\
  (!x y. phi_alias fn s x y ==> (x IN stale <=> y IN stale)) /\
  ^(stale_agree ``sg:(string,string) fmap`` ``stale:string set`` ``stale':string set``) ==>
  ^(stale_agree ``sg1:(string,string) fmap`` ``stale:string set``
      ``dse_stale_step G' stale' inst' s'``)
Proof
  cheat
QED

(* Entering a block: the PHI batches read through phis_rename_ok, and
   after the source's batch the input aliases agree on membership. *)
Theorem make_ssa_stale_phis:
  phis_rename_ok prev sg insts insts' sg1 /\
  ^(stale_agree ``sg:(string,string) fmap`` ``stale:string set`` ``stale':string set``) ==>
  ^(stale_agree ``sg1:(string,string) fmap`` ``dse_stale_phis prev stale insts``
      ``dse_stale_phis prev stale' insts'``) /\
  (!x y. phi_eff prev x insts = SOME (Var y) /\ phi_eff prev y insts = SOME (Var y) ==>
     (x IN dse_stale_phis prev stale insts <=> y IN dse_stale_phis prev stale insts))
Proof
  cheat
QED

(* The parameter sort after the renaming: over PARAMs the stale step only
   drops outputs, so a batch's result does not depend on its order. *)
Theorem dse_stale_params_order:
  EVERY (\i. i.inst_opcode = PARAM) ps ==>
  FOLDL (\S i. dse_stale_step G S i s) stale ps =
  stale DIFF set (FLAT (MAP (\i. i.inst_outputs) ps))
Proof
  cheat
QED

(* (c) MakeSSA at positions 2, 10: the obligations at the certified
   lockstep's pair (frame_reachable_while_lockstep_certified), with the
   stale sets agreeing across the point's renaming sg in the frame and at
   every saved caller.  X = F: the lockstep gives every no-stop target
   point a source point.  The step cases use make_ssa_stale_step_pair,
   make_ssa_stale_step_copy (its provenance hypothesis from
   dse_stale_vars_have_prov at the target point), make_ssa_stale_phis and
   dse_stale_params_order per step.  The certificate is the one the O1
   proof builds (o1MakeSsaPresortPtr), owed at the current MakeSSA.
   - the phi-alias conjunct at an unpaired point (~p): carried as in the
     landed frame_reachable_while_lockstep_alias, with stale membership
     added in P; step_ghost_copy and make_ssa_stale_step_copy read it;
   - wf_function of C': as for AssignElimination. *)
val ms_pair_B = ``\stk PG G tn fn i s stk' PG' G' tn' fn' j t.
  PG' = PG /\
  ?p sg pos R.
    (!l k. pos l (SUC k) = SUC (pos l k)) /\
    lockstep_sim vs.vs_labels C C' fn fn' pos R /\ cert fn fn' pos R /\
    R p (i,s) sg (j,t) /\ ghost_rel sg G tn G' tn' /\
    (~p ==> !x y. phi_alias fn s x y ==>
       FLOOKUP G x = FLOOKUP G y /\ var_taint tn.t_var x = var_taint tn.t_var y) /\
    LIST_REL (code_end_certified_frame cert vs.vs_labels C C') stk stk'``;

val ms_pair_P = ``\stk PG G tn fn i s hs h stk' PG' G' tn' fn' j t hs' h'.
  PG' = PG /\
  (?p sg pos R.
    (!l k. pos l (SUC k) = SUC (pos l k)) /\
    lockstep_sim vs.vs_labels C C' fn fn' pos R /\ cert fn fn' pos R /\
    R p (i,s) sg (j,t) /\ ghost_rel sg G tn G' tn' /\
    (~p ==> !x y. phi_alias fn s x y ==>
       FLOOKUP G x = FLOOKUP G y /\ var_taint tn.t_var x = var_taint tn.t_var y /\
       (x IN dse_stale_vars fn PG h <=> y IN dse_stale_vars fn PG h)) /\
    ^(stale_agree ``sg:(string,string) fmap`` ``dse_stale_vars fn PG h``
        ``dse_stale_vars fn' PG' h'``)) /\
  LIST_REL (\(f,h0) (f',h0').
      f'.cf_params = f.cf_params /\ f'.cf_inst.inst_opcode = INVOKE /\
      ?pos R sg.
        (!l k. pos l (SUC k) = SUC (pos l k)) /\
        lockstep_sim vs.vs_labels C C' f.cf_fn f'.cf_fn pos R /\
        cert f.cf_fn f'.cf_fn pos R /\
        R T (f.cf_inst,f.cf_state) sg (f'.cf_inst,f'.cf_state) /\
        vars_ghost_rel sg f.cf_prov f.cf_tvar f'.cf_prov f'.cf_tvar /\
        ^(stale_agree ``sg:(string,string) fmap``
            ``dse_stale_vars f.cf_fn f.cf_params h0``
            ``dse_stale_vars f'.cf_fn f'.cf_params h0'``))
    (ZIP (stk,hs)) (ZIP (stk',hs'))``;

Theorem make_ssa_hist_thread_steps:
  MEM j [1; 9] /\
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D C vs /\
  ctx_invoke_param_arity_ok C /\
  EVERY wf_function C'.ctx_functions ==>
  ?cert.
    code_end_certified_ctx cert vs.vs_labels C C' /\
    (!f g pos R. cert f g pos R ==>
       pos = make_ssa_pos f g /\
       ?A renamed H events. R = current_lockstep_rel f g A renamed H events) /\
    ^(hist_inst [("Qsrc", no_stop), ("Qtgt", no_stop), ("vs'", ``vs:venom_state``),
                 ("B", ms_pair_B),
                 ("X", ``\G tn fn (j:instruction) (t:venom_state). F``),
                 ("Ex", prior_stop), ("P", ms_pair_P)])
Proof
  cheat
QED

(* ===== The pointwise class: one lemma for every one-for-one pass ===== *)

(* A pass whose per-point pair Pr takes each target step to exactly one
   source step by the same frame_history rule (entry, next, block, call,
   return) threads the history pointwise: the histories are paired entry
   by entry by Ah.  The index-keeping passes are where such a Pr exists;
   the lemma asks only the one-for-one step facts, not equal indices.  The
   stale sets follow from a simulation Sa of dse_stale_observe's fold
   state over Ah, at frame pairs Fs.  The rest of the section is the
   lemma's antecedent, one conjunct group per rule and then the stale
   facts. *)
val aligned_steps = ``
  (!name fn' lbl' j t.
     C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME fn' /\
     fn_entry_label fn' = SOME lbl' /\
     enters_block fn' ^(entry ``lbl':string``) t /\ active_inst fn' j t ==>
     ?fn lbl i s.
       C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
       fn_entry_label fn = SOME lbl /\ enters_block fn ^(entry ``lbl:string``) s /\
       active_inst fn i s /\
       Pr [] [] FEMPTY entry_taint fn i s [] [] FEMPTY entry_taint fn' j t) /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' j t j2 t2 fuel.
     Pr stk PG G tn fn i s stk' PG' G' tn' fn' j t /\ active_inst fn' j t /\
     ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
     step_inst fuel C' j t = OK t2 /\
     active_inst fn' j2 (t2 with vs_inst_idx := SUC t.vs_inst_idx) ==>
     ?fuel0 i2 s2.
       active_inst fn i s /\ ~is_terminator i.inst_opcode /\
       i.inst_opcode <> INVOKE /\ step_inst fuel0 C i s = OK s2 /\
       active_inst fn i2 (s2 with vs_inst_idx := SUC s.vs_inst_idx) /\
       Pr stk PG (step_prov PG G i s2) (step_taint i s s2 tn) fn i2
         (s2 with vs_inst_idx := SUC s.vs_inst_idx)
         stk' PG' (step_prov PG' G' j t2) (step_taint j t t2 tn') fn' j2
         (t2 with vs_inst_idx := SUC t.vs_inst_idx)) /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' j t j2 t2 t3 fuel.
     Pr stk PG G tn fn i s stk' PG' G' tn' fn' j t /\ active_inst fn' j t /\
     is_terminator j.inst_opcode /\ step_inst fuel C' j t = OK t2 /\
     ~t2.vs_halted /\ enters_block fn' t2 t3 /\ active_inst fn' j2 t3 ==>
     ?fuel0 i2 s2 s3.
       active_inst fn i s /\ is_terminator i.inst_opcode /\
       step_inst fuel0 C i s = OK s2 /\ ~s2.vs_halted /\
       enters_block fn s2 s3 /\ active_inst fn i2 s3 /\
       Pr stk PG (entry_prov fn s2 G) (entry_taint_vars fn s2 tn) fn i2 s3
         stk' PG' (entry_prov fn' t2 G') (entry_taint_vars fn' t2 tn') fn' j2 t3) /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' j t nm' ops' callee' args' cs' j1 t1.
     Pr stk PG G tn fn i s stk' PG' G' tn' fn' j t /\ active_inst fn' j t /\
     j.inst_opcode = INVOKE /\ decode_invoke j = SOME (nm', ops') /\
     lookup_function nm' C'.ctx_functions = SOME callee' /\
     eval_operands ops' t = SOME args' /\ setup_callee callee' args' t = SOME cs' /\
     enters_block callee' cs' t1 /\ active_inst callee' j1 t1 ==>
     ?nm ops callee args cs i1 s1.
       active_inst fn i s /\ i.inst_opcode = INVOKE /\
       decode_invoke i = SOME (nm, ops) /\
       lookup_function nm C.ctx_functions = SOME callee /\
       eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
       enters_block callee cs s1 /\ active_inst callee i1 s1 /\
       Pr (<| cf_fn := fn; cf_inst := i; cf_state := s; cf_params := PG;
              cf_prov := G; cf_tvar := tn.t_var |> :: stk)
         (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) callee i1 s1
         (<| cf_fn := fn'; cf_inst := j; cf_state := t; cf_params := PG';
             cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
         (MAP (op_prov G') ops') FEMPTY (tn' with t_var := FEMPTY) callee' j1 t1) /\
  (!f stk PG G tn fn i s f' stk' PG' G' tn' fn' j t ret' t_end t' j2 fuel.
     Pr (f::stk) PG G tn fn i s (f'::stk') PG' G' tn' fn' j t /\
     active_inst fn' j t /\ step_inst fuel C' j t = IntRet ret' t_end /\
     bind_outputs f'.cf_inst.inst_outputs ret'.iret_values
       (adopt_return_fmp ret' (merge_callee_state f'.cf_state t_end)) = SOME t' /\
     active_inst f'.cf_fn j2 (t' with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) ==>
     ?fuel0 ret s_end s' i2.
       active_inst fn i s /\ step_inst fuel0 C i s = IntRet ret s_end /\
       bind_outputs f.cf_inst.inst_outputs ret.iret_values
         (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME s' /\
       active_inst f.cf_fn i2 (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
       Pr stk f.cf_params (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
         (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
         f.cf_fn i2 (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
         stk' f'.cf_params
         (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
         (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
         f'.cf_fn j2 (t' with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)) /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' j t.
     Pr stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
     Ah (i,s) (j,t) /\ Fs fn PG fn' PG' /\
     LIST_REL (\f f'. Fs f.cf_fn f.cf_params f'.cf_fn f'.cf_params) stk stk' /\
     (~decode_stop G' tn' fn' t ==> ~decode_stop G tn fn s)) /\
  Sa (NONE,FEMPTY,EMPTY) (NONE,FEMPTY,EMPTY) /\
  (!fn PG fn' PG' a a' e e'.
     Fs fn PG fn' PG' /\ Sa a a' /\ Ah e e' ==>
     Sa (dse_stale_observe fn PG a e) (dse_stale_observe fn' PG' a' e')) /\
  (!a a'. Sa a a' ==> SND (SND a') SUBSET SND (SND a)) /\
  (!S S' i s j t.
     Ah (i,s) (j,t) /\ S' SUBSET S /\ dse_stale_access_ok S i s ==>
     dse_stale_access_ok S' j t)``;

fun free_named n tm = hd (filter (fn v => fst (dest_var v) = n) (free_vars tm));

val aligned_P = ``\stk PG G tn fn i s hs h stk' PG' G' tn' fn' j t hs' h'.
  ^(free_named "Pr" aligned_steps) stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  LIST_REL ^(free_named "Ah" aligned_steps) h h' /\
  dse_stale_vars fn' PG' h' SUBSET dse_stale_vars fn PG h /\
  (dse_stale_access_ok (dse_stale_vars fn PG h) i s ==>
   dse_stale_access_ok (dse_stale_vars fn' PG' h') j t) /\
  LIST_REL (\(f,h0) (f',h0').
      LIST_REL ^(free_named "Ah" aligned_steps) h0 h0' /\
      dse_stale_vars f'.cf_fn f'.cf_params h0' SUBSET
      dse_stale_vars f.cf_fn f.cf_params h0)
    (ZIP (stk,hs)) (ZIP (stk',hs'))``;

Theorem hist_thread_steps_aligned:
  ^aligned_steps ==>
  ^(hist_inst [("Qsrc", no_stop), ("Qtgt", no_stop), ("vs'", ``vs:venom_state``),
               ("B", free_named "Pr" aligned_steps),
               ("X", ``\G tn fn (j:instruction) (t:venom_state). F``),
               ("Ex", prior_stop), ("P", aligned_P)])
Proof
  cheat
QED

(* ===== The inliner's restore discipline ===== *)

(* (L) The lowering's functions satisfy the restore discipline, for every
   unit it compiles.  Supplier: owed, priced after the running read. *)
Theorem lowered_inl_restore_discipline:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit ==>
  EVERY inl_restore_discipline unit.cu_context.ctx_functions
Proof
  strip_tac >>
  irule o2RestoreTypedChildScopeScratchTheory.lowered_inl_restore_discipline_from_anchored_unit >>
  fs[venomCompilerWfTheory.unit_wf_def, venomWfTheory.venom_wf_def, EVERY_MEM] >>
  metis_tac[]
QED

(* (P) Each pre-walk stage form other than inlining keeps the discipline.
   - SimplifyCFG: scfg_wide_discipline_simplify_cfg at phis = F, with
     scfg_wide_supply_static for its round_supply and
     scfg_wide_discipline_landed at both ends (scfgRestoreWideScratch).  It
     asks scfg_static and no PHI of every function: the lowering emits no
     PHI; scfg_static is owed by the pre-walk input invariant;
   - the forwarding pair and DretDesugar: owed, no landed lemma;
   - discarding analyses keeps the unit. *)
Theorem prewalk_inl_restore_discipline:
  MEM stage [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
             PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                              CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
             PS_MapFunctions [CFP_Simple VP_DretDesugar];
             PS_DiscardAnalyses] /\
  run_pipeline_stage rp stage unit supply = SOME (unit', supply') /\
  EVERY inl_restore_discipline unit.cu_context.ctx_functions /\
  (stage = PS_MapFunctions [CFP_Simple VP_SimplifyCFG] ==>
   EVERY (\fn. scfg_static fn /\ EVERY no_phis fn.fn_blocks)
     unit.cu_context.ctx_functions) ==>
  EVERY inl_restore_discipline unit'.cu_context.ctx_functions
Proof
  cheat
QED

(* (I) The inliner's whole output keeps the discipline, from the landed
   per-step lemmas inl_restore_discipline_inline_one_site per site and
   inl_restore_discipline_clone, and the SimplifyCFG part per round:
   scfg_wide_discipline_simplify_cfg, _remove_unreachable and _fix_all_phis
   at phis = F, through scfg_wide_discipline_landed (scfgRestoreWideScratch).
   - inliner_shape_ok_at ShapeO2: the walk-input invariant's inliner
     clause, owed.  The per-site lemmas (inline_one_site and its siblings
     in functionInlinerRestoreDiscipline) are stated at the O1 shape,
     inliner_shape_ok: to be generalized in place over the shape. *)
Theorem inliner_inl_restore_discipline:
  inliner_shape_ok_at ShapeO2 C /\ EVERY inl_restore_discipline C.ctx_functions ==>
  EVERY inl_restore_discipline (function_inliner_ctx threshold C).ctx_functions
Proof
  cheat
QED

(* ===== The stale-pointer carry in code form ===== *)

(* ===== The restore geometry with PHIs ===== *)

(* The landed window (extend_restore_ok) forbids any PHI between the
   DALLOCA and its SETFMP.  MakeSSA (2, 10) puts a PHI at the head of a
   window block for each loop counter the window reassigns.  The geometry
   below is the landed window's static facts (the lowering's
   extend_static_quote, read through extend_static_region) with one
   change: a cursor in the window may hold a PHI whose output is not the
   window's pointer v and whose operands are not derived from v.  ML
   templates, no new constant. *)
val phi_region = ``\(b0:basic_block) a mids bk r b j.
  if b0 = bk then b = b0 /\ a < j /\ j <= r
  else (b = b0 /\ a < j) \/ MEM b mids \/ (b = bk /\ j <= r)``;

val phi_clean = ``\fn v (i:instruction).
  ~MEM v i.inst_outputs /\
  ~MEM i.inst_opcode
    [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
     INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP] /\
  (i.inst_opcode = PHI ==>
   !w. w IN pointer_derived_vars fn {v} ==> ~MEM (Var w) i.inst_operands)``;

val phi_window = nb ``\fn b0 a mids bk r v.
  MEM b0 fn.fn_blocks /\ MEM bk fn.fn_blocks /\ EVERY (\b. MEM b fn.fn_blocks) mids /\
  a < LENGTH b0.bb_instructions /\ r < LENGTH bk.bb_instructions /\
  (EL a b0.bb_instructions).inst_opcode = DALLOCA /\
  (EL a b0.bb_instructions).inst_outputs = [v] /\
  (EL r bk.bb_instructions).inst_opcode = SETFMP /\
  (EL r bk.bb_instructions).inst_operands = [Var v] /\
  ~MEM bk mids /\ ~MEM b0 mids /\
  (b0 = bk ==> a < r) /\
  (!b j. j < LENGTH b.bb_instructions /\
     ^phi_region b0 a mids bk r b j /\ ~(b = bk /\ j = r) ==>
     ^phi_clean fn v (EL j b.bb_instructions)) /\
  (!b j. j < LENGTH b.bb_instructions /\
     ^phi_region b0 a mids bk r b j /\ (b0 = bk \/ b = bk) ==>
     ~MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP]) /\
  (b0 <> bk ==>
    ~MEM (HD fn.fn_blocks) (bk::mids) /\
    !b j lbl. MEM b fn.fn_blocks /\ j < LENGTH b.bb_instructions /\
      MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
      MEM lbl (extend_window_targets (EL j b.bb_instructions)) ==>
      (lbl IN (bk.bb_label INSERT set (MAP (\b. b.bb_label) mids)) <=>
       ^phi_region b0 a mids bk r b j))``;

val phi_at = ``\fn (b:basic_block) (j:num) s.
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\ s.vs_inst_idx = j``;

val phi_protected = nb ``\fn b0 a mids bk r s.
  ?b. lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
      ^phi_region b0 a mids bk r b s.vs_inst_idx``;

(* The restore discipline over phi_window: inl_restore_discipline with
   extend_restore_ok replaced; confinement and redefinition unchanged. *)
val o2_restore_discipline = nb ``\fn.
  !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
      (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids v.
      ^phi_window fn opening a mids closing r v /\
      inl_restore_confined fn opening a mids closing r /\
      inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v})``;

(* scfg_wide_discipline_landed, then phis = F to T, then
   scfg_wide_discipline_o2 (scfgRestoreWideScratch).  At form 0 the shape gives
   both added hypotheses: wf_function is a conjunct of o1_fn_shape_at ShapeO2,
   the target equality is inst_shape_ok_at_full_targets. *)
Theorem o2_restore_discipline_of_inl:
  inl_restore_discipline fn /\ wf_function fn /\
  EVERY (\bb. bb_well_formed bb /\
             extend_window_targets (LAST bb.bb_instructions) =
             get_successors (LAST bb.bb_instructions)) fn.fn_blocks ==>
  ^(nb ``^o2_restore_discipline fn``)
Proof
  strip_tac >>
  asm_simp_tac bool_ss [Once scfgRestoreWideScratchTheory.scfg_wide_discipline_o2] >>
  qpat_assum `EVERY _ fn.fn_blocks` (fn edge =>
    qpat_assum `inl_restore_discipline fn` (fn landed =>
      assume_tac (MATCH_MP (iffLR (MATCH_MP
        functionInlinerRestoreDisciplineTheory.scfg_wide_discipline_landed edge)) landed))) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!closing r. _ ==> ?opening a mids v. _`
    (qspecl_then [`closing`, `r`] (drule_all_then
      (qx_choosel_then [`opening`, `a`, `mids`, `v`] strip_assume_tac))) >>
  qexistsl_tac [`opening`, `a`, `mids`, `v`] >>
  ASM_REWRITE_TAC[] >> fs[EVERY_MEM] >> metis_tac[]
QED

(* The owed analogues of the lowering's window lemmas, each the landed
   statement over phi_window.  Changed conclusions: block control keeps
   every variable but the entered block's PHI outputs (the landed
   t.vs_vars = u.vs_vars), and the cursor's clean fact is phi_clean. *)
Theorem phi_window_next_control:
  ^(nb ``^phi_window fn b0 a mids bk r v``) /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel ctx i s = OK u /\ t = u with vs_inst_idx := SUC s.vs_inst_idx ==>
  (^(nb ``^phi_protected fn b0 a mids bk r t``) <=>
    ^(nb ``^phi_at fn b0 a s``) \/
    (^(nb ``^phi_protected fn b0 a mids bk r s``) /\ ~^(nb ``^phi_at fn bk r s``))) /\
  (^(nb ``^phi_protected fn b0 a mids bk r s``) /\ ~^(nb ``^phi_at fn bk r s``) ==>
    ^(nb ``^phi_clean fn v i``) /\ lookup_var v t = lookup_var v s)
Proof
  cheat
QED

Theorem phi_window_block_control:
  ^(nb ``^phi_window fn b0 a mids bk r v``) /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  is_terminator i.inst_opcode /\ step_inst fuel ctx i s = OK u /\
  ~u.vs_halted /\ enters_block fn u t ==>
  (^(nb ``^phi_protected fn b0 a mids bk r s``) <=>
    ^(nb ``^phi_protected fn b0 a mids bk r t``)) /\
  (^(nb ``^phi_protected fn b0 a mids bk r t``) ==>
    ?dst. lookup_block u.vs_current_bb fn.fn_blocks = SOME dst /\
      b0 <> bk /\ (MEM dst mids \/ dst = bk) /\
      !x. lookup_var x t <> lookup_var x u ==>
        ?p. MEM p dst.bb_instructions /\ p.inst_opcode = PHI /\
            MEM x p.inst_outputs)
Proof
  cheat
QED

Theorem phi_window_entry_outside:
  ^(nb ``^phi_window fn b0 a mids bk r v``) /\
  ALL_DISTINCT (fn_labels fn) /\ fn_entry_label fn = SOME s.vs_current_bb /\
  enters_block fn s t ==>
  ~^(nb ``^phi_protected fn b0 a mids bk r t``)
Proof
  cheat
QED

Theorem phi_window_call_resume_outside:
  ^(nb ``^phi_window fn b0 a mids bk r v``) /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn call_inst s /\
  call_inst.inst_opcode = INVOKE /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = SUC s.vs_inst_idx ==>
  ~^(nb ``^phi_protected fn b0 a mids bk r t``)
Proof
  cheat
QED

Theorem phi_window_cursor_opcodes:
  ^(nb ``^phi_window fn b0 a mids bk r v``) /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s ==>
  (^(nb ``^phi_at fn b0 a s``) ==> i.inst_opcode = DALLOCA /\ i.inst_outputs = [v]) /\
  (^(nb ``^phi_at fn bk r s``) ==>
    i.inst_opcode = SETFMP /\ i.inst_operands = [Var v] /\
    ^(nb ``^phi_protected fn b0 a mids bk r s``)) /\
  (^(nb ``^phi_protected fn b0 a mids bk r s``) /\ ~^(nb ``^phi_at fn bk r s``) ==>
    ^(nb ``^phi_clean fn v i``))
Proof
  cheat
QED

(* The owed analogues of the inliner's two PHI lemmas.  The landed
   branch-source lemma says a window block has no PHI
   (phi_prefix_length = 0); here its PHIs are clean. *)
Theorem o2_restore_window_phi_no_read:
  wf_function fn /\
  ^(nb ``^phi_window fn opening j mids closing r v``) /\
  inl_restore_confined fn opening j mids closing r /\
  w IN pointer_derived_vars fn {v} /\ MEM i (fn_insts fn) /\ i.inst_opcode = PHI ==>
  ~MEM (Var w) i.inst_operands
Proof
  strip_tac >> strip_tac >>
  `?b k. MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions /\
         EL k b.bb_instructions = i` by metis_tac[fn_insts_mem_block, MEM_EL] >>
  `MEM i (inl_restore_interior opening j mids closing r)` by
    (qpat_x_assum `inl_restore_confined _ _ _ _ _ _` mp_tac >>
     simp[inl_restore_confined_at_positions] >> strip_tac >>
     `i = EL r closing.bb_instructions \/ MEM i (inl_restore_interior opening j mids closing r)` by
       metis_tac[] >> fs[]) >>
  `inl_restore_inside opening j mids closing r b k` by
    metis_tac[makeSsaRestoreCarryScratchTheory.restore_interior_position] >>
  `!p q. MEM p fn.fn_blocks /\ MEM q fn.fn_blocks ==>
         (p.bb_label = q.bb_label <=> p = q)` by metis_tac[wf_lookup_block, SOME_11] >>
  `b.bb_label IN set (MAP (\d. d.bb_label) mids) <=> MEM b mids` by
    (simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `opening` |-> `opening`, `closing` |-> `closing`,
                  `mids` |-> `mids`, `bb` |-> `b`, `j` |-> `j`, `k` |-> `k`, `r` |-> `r`]
    functionInlinerRestoreDisciplineTheory.inl_restore_inside_by_label) >>
  impl_tac >- metis_tac[wf_function_def] >>
  `opening.bb_label = closing.bb_label <=> opening = closing` by metis_tac[] >>
  `b.bb_label = opening.bb_label <=> b = opening` by metis_tac[] >>
  `b.bb_label = closing.bb_label <=> b = closing` by metis_tac[] >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qpat_x_assum `!b j. _ ==> ~MEM v _ /\ _` (qspecl_then [`b`,`k`] mp_tac) >>
  impl_tac >- (Cases_on `opening = closing` >> Cases_on `b = closing` >> gvs[] >> decide_tac) >>
  metis_tac[]
QED

Theorem o2_restore_branch_source_phi:
  ^(nb ``^phi_window fn opening a mids closing r v``) /\
  opening <> closing /\ (MEM dst mids \/ dst = closing) /\
  MEM p (TAKE (phi_prefix_length dst.bb_instructions) dst.bb_instructions) ==>
  ^(nb ``^phi_clean fn v p``)
Proof
  cheat
QED

(* The supplier's cut over phi_window: dse_restore_discarded,
   dse_restore_protected and dse_restore_cut ([local] overloads of
   o2DseStaleSupplier) with extend_restore_ok replaced. *)
val o2_restore_discarded = nb ``\fn s v.
  ?opening a mids closing r root.
    ^phi_window fn opening a mids closing r root /\
    inl_restore_confined fn opening a mids closing r /\
    v IN pointer_derived_vars fn {root} /\
    inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root}) /\
    RTC (inl_restore_unwritten_edge fn v)
      (closing.bb_label,SUC r) (s.vs_current_bb,s.vs_inst_idx)``;

val o2_restore_cut = nb ``\C fn PG G s h.
  (!v. v IN dse_stale_vars fn PG h \/
       (ctx_has_dalloca C /\
        ?b z. FLOOKUP G v = SOME (b,z) /\ z <> 0 /\ w2n s.vs_fmp < b + z) ==>
       ^o2_restore_discarded fn s v) /\
  (ctx_has_dalloca C ==>
     !b z. MEM (SOME (b,z)) PG /\ z <> 0 ==> b + z <= w2n s.vs_fmp) /\
  (!opening a mids closing r root.
     ^phi_window fn opening a mids closing r root /\
     ^phi_protected fn opening a mids closing r s ==>
     ?base.
       lookup_var root s = SOME base /\ w2n s.vs_initial_fmp <= w2n base /\
       w2n base <= w2n s.vs_fmp /\
       (!b z. MEM (SOME (b,z)) PG /\ z <> 0 ==> b + z <= w2n base) /\
       (!v b z. FLOOKUP G v = SOME (b,z) /\ z <> 0 /\ w2n base < b + z /\
                ~^o2_restore_discarded fn s v ==>
                v IN pointer_derived_vars fn {root}))``;

val o2_restore_hyps = ``
  EVERY ^o2_restore_discipline C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  ptr_discipline_of F o2_ptr_ok lo C vs /\ mem_inv raw_mem_ok C vs``;

Theorem o2_restore_discarded_no_read:
  ^(nb ``^o2_restore_discarded fn s v``) ==>
  (!inst. ALL_DISTINCT (fn_labels fn) /\ active_inst fn inst s ==>
          ~MEM (Var v) inst.inst_operands) /\
  (!i. MEM i (fn_insts fn) /\ i.inst_opcode = PHI ==> ~MEM (Var v) i.inst_operands)
Proof
  cheat
QED

Theorem o2_restore_discarded_advance:
  ^(nb ``^o2_restore_discarded fn s v``) /\
  RTC (inl_restore_unwritten_edge fn v)
    (s.vs_current_bb,s.vs_inst_idx) (t.vs_current_bb,t.vs_inst_idx) ==>
  ^(nb ``^o2_restore_discarded fn t v``)
Proof
  cheat
QED

Theorem o2_frame_restore_cuts:
  frame_history vs C stk PG G tn fn inst s hs h /\ ^o2_restore_hyps ==>
  ^(nb ``^o2_restore_cut C fn PG G s h``) /\
  LIST_REL (\f h0. ^(nb ``^o2_restore_cut C f.cf_fn f.cf_params f.cf_prov f.cf_state h0``))
    stk hs
Proof
  cheat
QED

(* The supplier from the new geometry: o2_stale_run_ok_from_restore's
   statement with the discipline replaced. *)
Theorem o2_stale_run_ok_from_o2_restore:
  ^o2_restore_hyps ==> o2_stale_run_ok C vs
Proof
  cheat
QED

Theorem o2_setfmp_run_ok_from_o2_restore:
  ^o2_restore_hyps ==> o2_setfmp_run_ok C vs
Proof
  cheat
QED

(* A per-pass carry of the restore discipline at the input rows js: the
   walk's row and shape at the input, the pass's own antecedents hyps. *)
fun restore_carry pass js hyps = ``
  MEM j ^js /\
  ctx_pass_stage rpolicy ^pass view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  ^hyps /\
  EVERY ^o2_restore_discipline C.ctx_functions ==>
  EVERY ^o2_restore_discipline C'.ctx_functions``;

(* Each variable derived from a window's pointer has one defining
   instruction, not a PHI: the form current_single_nonphi_def_not_inserted
   takes. *)
fun window_single_def X = ``
  !fn b0 a mids bk r v w.
    MEM fn ^X.ctx_functions /\ ^phi_window fn b0 a mids bk r v /\
    w IN pointer_derived_vars fn {v} ==>
    (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\
          MEM w di.inst_outputs) /\
    LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1``;

(* MakeSSA at positions 2 and 10.  Its PHIs in a window are the counters'
   (loops start them at Lit 0w and step them by ADD [Var counter; Lit 1w]).
   The single-definition hypothesis is this carry's only, so MakeSSA
   inserts no PHI for a derived variable. *)
Theorem make_ssa_o2_restore_discipline:
  ^(restore_carry ``CFP_Simple VP_MakeSSA`` ``[1; 9]`` ``
    EVERY make_ssa_precondition C.ctx_functions /\
    ^(window_single_def ``C:venom_context``)``)
Proof
  MATCH_ACCEPT_TAC makeSsaRestoreCarryScratchTheory.make_ssa_o2_restore_discipline
QED

(* Row 1's supplier, at the lowering: a window's derived variables are
   defined once each by an ADD minted through emit_op and fresh_var; the
   copy and slot loop counters are not derived.  Owed after it, to reach
   row 1: the carries over the pre-walk stages, the inliner and the
   SimplifyCFG at position 1. *)
Theorem lowered_window_single_def:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
  ^(window_single_def ``unit.cu_context``)
Proof
  cheat
QED

(* Row 9's supplier, across Mem2Var at position 9.  At row 8 the function
   is SSA (R8), and no PHI reads a derived variable: confinement puts every
   use in the window, where phi_clean bars it.  So each derived variable's
   one definition is not a PHI.  Mem2Var rewrites only instructions that
   read a promoted alloca, and o2_ptr_ok's ptr_use_o2_ok (address
   positions only) keeps a window's derived variable out of the stored
   value of such an MSTORE, so the derived variables and their definitions
   are unchanged.  The windows at row 9 are the Mem2Var restore carry's. *)
Theorem m2v_window_single_def:
  ctx_pass_stage rpolicy (CFP_Simple VP_Mem2Var) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  (?P. EVERY (o2_ptr_ok P) C.ctx_functions) /\
  EVERY ^o2_restore_discipline C.ctx_functions /\
  EVERY ^o2_restore_discipline C'.ctx_functions ==>
  ^(window_single_def ``C':venom_context``)
Proof
  cheat
QED

(* What AssignElimination does to a kept instruction, as the restore carry
   reads it: a PHI stays as it is, any other instruction reads through the
   copy map, and a terminator gains no target.  STATED, NOT PROVED. *)
Overload "ae_window_rewrite"[local] = ``
  \fn (D:string set) i j. j.inst_opcode = i.inst_opcode /\
    j.inst_outputs = i.inst_outputs /\
    (i.inst_opcode = PHI ==> j = i) /\
    (i.inst_opcode <> PHI ==>
       j.inst_operands =
         MAP (passSharedDefs$subst_op_map (assignElimDefs$assign_elim_copies fn))
           i.inst_operands) /\
    (is_terminator i.inst_opcode ==>
       !dst. MEM dst (extend_window_targets j) ==>
             MEM dst (extend_window_targets i))``;

(* The ASSIGNs the pass removes. *)
Overload "ae_window_dropped"[local] = ``
  \fn l i. ?b. lookup_block l fn.fn_blocks = SOME b /\
    i < LENGTH b.bb_instructions /\
    passSharedDefs$is_forwardable_assign (phi_used_vars fn)
      (EL i b.bb_instructions)``;

(* One link of a copy chain: a removed ASSIGN outputs u and reads x. *)
Overload "ae_copy_link"[local] = ``
  \fn u x. FLOOKUP (assignElimDefs$assign_elim_copy fn) u = SOME (Var x)``;

(* The target clause of ae_window_rewrite.  Suppliers:
   assign_elim_pin_shape_o2_label_safe and inst_shape_ok_at_full_targets, as in
   sccp_restore_targets_subset.  STATED, NOT PROVED. *)
Theorem ae_restore_targets_subset:
  fn_inst_wf fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\
  MEM i (fn_insts fn) /\ is_terminator i.inst_opcode /\
  j = passSharedDefs$subst_operands_map (assignElimDefs$assign_elim_copies fn) i /\
  MEM dst (extend_window_targets j) ==>
  MEM dst (extend_window_targets i)
Proof
  strip_tac >>
  `!v l. MEM (Var v) i.inst_operands ==>
      FLOOKUP (assignElimDefs$assign_elim_copies fn) v <> SOME (Label l)` by
    (drule assignElimPassProofsTheory.assign_elim_pin_shape_o2_label_safe >>
     simp[assignElimPassProofsTheory.assign_elim_pin_label_safe_def] >>
     metis_tac[MEM_fn_insts, fn_insts_mem_block]) >>
  qabbrev_tac `ops = MAP (passSharedDefs$subst_op_map (assignElimDefs$assign_elim_copies fn))
                           i.inst_operands` >>
  `MAP get_label ops = MAP get_label i.inst_operands` by
    (simp[Abbr`ops`] >> irule assignElimStructureTheory.pin_label_list >> simp[]) >>
  `j = i with inst_operands := ops` by fs[Abbr`ops`,passSharedDefsTheory.subst_operands_map_def] >>
  `inst_shape_ok_at ShapeO2 i` by metis_tac[EVERY_MEM] >>
  `i.inst_opcode <> OFFSET` by (strip_tac >> fs[is_terminator_def]) >>
  `o2_label_positions_ok j` by
    (mp_tac (Q.INST [`xs` |-> `ops:operand list`, `inst` |-> `i:instruction`]
      o2WalkLabelPositionsTheory.o2_label_positions_projection) >>
     fs[inst_shape_ok_at_def]) >>
  `!opc. is_terminator opc ==> ~is_read0_opcode opc /\ opc <> PHI` by
    (Cases >> PURE_REWRITE_TAC[is_terminator_def] >>
     simp[unitShapeDefsTheory.is_read0_opcode_def]) >>
  `inst_shape_ok_at ShapeO2 j` by
    (`j.inst_opcode = i.inst_opcode` by gvs[passSharedDefsTheory.subst_operands_map_def] >>
     fs[inst_shape_ok_at_def] >> metis_tac[]) >>
  `get_successors j = get_successors i` by fs[get_successors_def,passSharedDefsTheory.subst_operands_map_def] >>
  metis_tac[inst_shape_ok_at_full_targets]
QED

Theorem ae_window_root_nondomain:
  ssa_form fn /\ MEM opening fn.fn_blocks /\ a < LENGTH opening.bb_instructions /\
  (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
  (EL a opening.bb_instructions).inst_outputs = [v] ==>
  v NOTIN FDOM (assignElimDefs$assign_elim_copies fn)
Proof
  strip_tac >> simp[assignElimMapTheory.assign_elim_copies_domain] >>
  irule o2AssignElimPtrTheory.pin_inst_nondomain >> simp[] >>
  qexists_tac `EL a opening.bb_instructions` >>
  simp[passSharedDefsTheory.is_forwardable_assign_def] >>
  metis_tac[MEM_fn_insts, EL_MEM]
QED

(* A removed instruction does not write the output of a window's opening
   DALLOCA. *)
Theorem ae_dropped_not_window_writer:
  ssa_form fn /\
  MEM opening fn.fn_blocks /\ a < LENGTH opening.bb_instructions /\
  (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  lookup_block l fn.fn_blocks = SOME b /\ i < LENGTH b.bb_instructions /\
  ae_window_dropped fn l i ==>
  ~MEM v (EL i b.bb_instructions).inst_outputs
Proof
  strip_tac >> drule_all ae_window_root_nondomain >>
  simp[assignElimMapTheory.assign_elim_copies_domain] >>
  strip_tac >> fs[] >>
  `MEM b fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  metis_tac[assignElimStructureTheory.pin_writer_kept, EL_MEM]
QED

(* No removed instruction writes a name derived from the window's root in the
   result: the dropped-writer hypothesis of
   partition_alignment_path_premises_unmoved at such a name.  Suppliers:
   pointer_derived_vars_induction, by which w is v or an output of an
   instruction of the result; ae_dropped_not_window_writer at v; else
   pin_inst_members and ssa_form.  STATED, NOT PROVED. *)
Theorem ae_dropped_not_derived_writer:
  ssa_form fn /\
  MEM opening fn.fn_blocks /\ a < LENGTH opening.bb_instructions /\
  (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  w IN pointer_derived_vars (assignElimDefs$assign_elim_function fn) {v} ==>
  !l b i.
    lookup_block l fn.fn_blocks = SOME b /\ i < LENGTH b.bb_instructions /\
    ae_window_dropped fn l i ==>
    ~MEM w (EL i b.bb_instructions).inst_outputs
Proof
  strip_tac >>
  `!x. x IN pointer_derived_vars (assignElimDefs$assign_elim_function fn) {v} ==>
      x = v \/ ?j. MEM j (fn_insts (assignElimDefs$assign_elim_function fn)) /\
                    MEM x j.inst_outputs` by
    (ho_match_mp_tac lowerDloadPtrClosureTheory.pointer_derived_vars_induction >>
     simp[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!x. x IN pointer_derived_vars _ _ ==> _` (qspec_then `w` mp_tac) >>
  simp[] >> disch_then (DISJ_CASES_THEN2 SUBST_ALL_TAC strip_assume_tac)
  >- metis_tac[ae_dropped_not_window_writer] >>
  qpat_x_assum `MEM j (fn_insts (assignElimDefs$assign_elim_function fn))`
    (strip_assume_tac o REWRITE_RULE [o2AssignElimPtrTheory.pin_inst_members]) >>
  rename1 `MEM source (fn_insts fn)` >>
  `MEM w source.inst_outputs` by
    (Cases_on `source.inst_opcode = PHI` >> gvs[passSharedDefsTheory.subst_operands_map_def]) >>
  `MEM (EL i b.bb_instructions) (fn_insts fn)`
    by metis_tac[lookup_block_MEM, EL_MEM, MEM_fn_insts] >>
  strip_tac >>
  `source = EL i b.bb_instructions` by metis_tac[ssa_unique_output] >>
  gvs[]
QED

(* The window's ends are not removed. *)
Theorem ae_window_ends_not_dropped:
  wf_function fn /\ MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
  ~ae_window_dropped fn opening.bb_label a /\
  ~ae_window_dropped fn closing.bb_label r
Proof
  strip_tac >>
  `lookup_block opening.bb_label fn.fn_blocks = SOME opening /\
   lookup_block closing.bb_label fn.fn_blocks = SOME closing` by metis_tac[wf_lookup_block] >>
  BETA_TAC >> simp[passSharedDefsTheory.is_forwardable_assign_def]
QED

Triviality ae_restore_paired_block:
  fn_inst_wf fn /\ lookup_block l fn.fn_blocks = SOME b /\
  lookup_block l (assignElimDefs$assign_elim_function fn).fn_blocks = SOME t ==>
  t.bb_instructions =
    MAP (passSharedDefs$subst_operands_map (assignElimDefs$assign_elim_copies fn))
      (FILTER (\i. ~o2AssignElimWindow$ae_deleted fn i) b.bb_instructions)
Proof
  strip_tac >>
  `MEM b fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  qpat_x_assum `lookup_block l (assignElimDefs$assign_elim_function fn).fn_blocks = _` mp_tac >>
  simp[assignElimDefsTheory.assign_elim_function_def, passTransformTheory.function_map_transform_def,
       passSimulationPropsTheory.lookup_block_map] >> strip_tac >> gvs[] >>
  irule o2AssignElimStopTheory.ae_block_filter >> simp[] >> qexists_tac `b` >> simp[]
QED

Triviality ae_restore_phi_unchanged:
  fn_inst_wf fn /\ MEM b fn.fn_blocks /\ MEM i b.bb_instructions /\ i.inst_opcode = PHI ==>
  passSharedDefs$subst_operands_map (assignElimDefs$assign_elim_copies fn) i = i
Proof
  strip_tac >> simp[passSharedDefsTheory.subst_operands_map_def] >>
  `MAP (passSharedDefs$subst_op_map (assignElimDefs$assign_elim_copies fn))
        i.inst_operands = i.inst_operands` suffices_by simp[] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM (CONJUNCT2 MAP_ID)))) >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >> Cases_on `x` >>
  simp[passSharedDefsTheory.subst_op_map_def, FLOOKUP_DEF] >>
  drule_all assignElimStepTheory.assign_elim_phi_operand_kept >> simp[]
QED

(* AssignElimination drops the forwardable ASSIGNs and inserts and moves
   nothing.  The facts beside the alignment are the ones
   partition_alignment_path_premises_targets asks of its cursor, but for the
   one on dropped writers.  The hypothesis is in ae_o2_restore_discipline.  The
   target clause takes its O2 instruction shape, which allows no ASSIGN of a
   label: assign_elim_pin_shape_o2_label_safe. *)
Theorem ae_function_partition_alignment:
  o1_fn_shape_at ShapeO2 C fn ==>
  ?pairing.
    partition_alignment (ae_window_rewrite fn) (\D i. F) pairing (\l i. F)
      (ae_window_dropped fn) D fn (assignElimDefs$assign_elim_function fn) /\
    !l b t.
      lookup_block l fn.fn_blocks = SOME b /\
      lookup_block l (assignElimDefs$assign_elim_function fn).fn_blocks = SOME t ==>
      pairing l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
      pairing l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1 /\
      ~ae_window_dropped fn l (LENGTH b.bb_instructions - 1) /\
      !i k. i < k /\ k < LENGTH b.bb_instructions /\
            (ae_window_dropped fn l i \/ ae_window_dropped fn l k) ==>
            pairing l i <= pairing l k /\
            (~ae_window_dropped fn l i ==> pairing l i < pairing l k)
Proof
  simp[o1_fn_shape_at_def] >> strip_tac >>
  qexists_tac `\l k. LENGTH (FILTER (\i. ~o2AssignElimWindow$ae_deleted fn i)
    (TAKE k (THE (lookup_block l fn.fn_blocks)).bb_instructions))` >>
  simp[partition_alignment_def, prefix_crossed_def] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all ae_restore_paired_block >> strip_tac >>
      `MEM b fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
      fs[optionTheory.SOME_11, GSYM o2AssignElimWindowTheory.ae_deleted_def] >>
      rpt conj_tac
      >- (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
          rename1 `j < LENGTH b.bb_instructions` >> rename1 `i < j` >>
          `i < LENGTH b.bb_instructions` by decide_tac >>
          irule makeSsaOrderDecodeWindowTheory.make_ssa_filter_count_strict >> fs[])
      >- (gen_tac >> simp[LEFT_AND_OVER_OR] >> strip_tac >>
          rename1 `i < LENGTH b.bb_instructions` >>
          qabbrev_tac `inst = EL i b.bb_instructions` >>
          `MEM inst (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM, Abbr`inst`] >>
          `LENGTH (FILTER (\i. ~o2AssignElimWindow$ae_deleted fn i)
              (TAKE i b.bb_instructions)) <
            LENGTH (FILTER (\i. ~o2AssignElimWindow$ae_deleted fn i) b.bb_instructions)`
            by (irule passSharedPropsTheory.filter_take_lt >> fs[Abbr`inst`]) >>
          `EL (LENGTH (FILTER (\i. ~o2AssignElimWindow$ae_deleted fn i)
                (TAKE i b.bb_instructions)))
              (MAP (passSharedDefs$subst_operands_map (assignElimDefs$assign_elim_copies fn))
                (FILTER (\i. ~o2AssignElimWindow$ae_deleted fn i) b.bb_instructions)) =
              passSharedDefs$subst_operands_map (assignElimDefs$assign_elim_copies fn) inst`
            by fs[EL_MAP, passSharedPropsTheory.filter_take_el, Abbr`inst`] >>
          `(inst.inst_opcode = PHI ==>
             passSharedDefs$subst_operands_map (assignElimDefs$assign_elim_copies fn) inst = inst)`
            by metis_tac[ae_restore_phi_unchanged, EL_MEM, Abbr`inst`] >>
          `is_terminator inst.inst_opcode ==>
             !dst. MEM dst (extend_window_targets
               (passSharedDefs$subst_operands_map (assignElimDefs$assign_elim_copies fn) inst)) ==>
               MEM dst (extend_window_targets inst)`
            by (fs[o2UnitShapeDefsTheory.fn_shape_ok_at_def] >>
                metis_tac[ae_restore_targets_subset]) >>
          BETA_TAC >> asm_rewrite_tac[] >> simp[passSharedDefsTheory.subst_operands_map_def]) >>
      gen_tac >> rename1 `k < LENGTH (FILTER _ _)` >> reverse (Cases_on
        `k < LENGTH (FILTER (\i. ~o2AssignElimWindow$ae_deleted fn i) b.bb_instructions)`) >>
      simp[] >>
      mp_tac (Q.ISPECL [`b.bb_instructions`, `\i. ~o2AssignElimWindow$ae_deleted fn i`, `k:num`]
        makeSsaOrderDecodeWindowTheory.make_ssa_filter_index_back) >> simp[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> drule_all ae_restore_paired_block >> strip_tac >>
  `bb_well_formed b` by metis_tac[wf_function_def, lookup_block_MEM] >>
  `b.bb_instructions <> [] /\ is_terminator (LAST b.bb_instructions).inst_opcode`
    by fs[bb_well_formed_def] >>
  `SUC (LENGTH b.bb_instructions - 1) = LENGTH b.bb_instructions`
    by (Cases_on `b.bb_instructions` >> fs[]) >>
  `LENGTH b.bb_instructions - 1 < LENGTH b.bb_instructions` by decide_tac >>
  `~o2AssignElimWindow$ae_deleted fn (EL (LENGTH b.bb_instructions - 1) b.bb_instructions)`
    by (gvs[LAST_EL, arithmeticTheory.PRE_SUB1, o2AssignElimWindowTheory.ae_deleted_def] >>
        metis_tac[assignElimMapTheory.assign_elim_forwardable_shape, is_terminator_def]) >>
  `LENGTH (FILTER (\i. ~o2AssignElimWindow$ae_deleted fn i) b.bb_instructions) =
    SUC (LENGTH (FILTER (\i. ~o2AssignElimWindow$ae_deleted fn i)
        (TAKE (LENGTH b.bb_instructions - 1) b.bb_instructions)))` by
    (mp_tac (Q.ISPECL [`b.bb_instructions`,
      `\i. ~o2AssignElimWindow$ae_deleted fn i`, `LENGTH b.bb_instructions - 1`]
      passSharedPropsTheory.filter_take_keep) >> simp[]) >>
  simp[TAKE_LENGTH_ID, optionTheory.SOME_11, GSYM o2AssignElimWindowTheory.ae_deleted_def] >>
  rpt strip_tac >>
  FIRST [irule makeSsaOrderDecodeWindowTheory.make_ssa_filter_count_mono,
         irule makeSsaOrderDecodeWindowTheory.make_ssa_filter_count_strict] >>
  fs[] >> decide_tac
QED

(* The copy map sends a name along links to the end of its chain. *)
Theorem ae_copies_links:
  FLOOKUP (assignElimDefs$assign_elim_copies fn) u = SOME (Var w) ==>
  RTC (ae_copy_link fn) u w
Proof
  `!n op w.
      assignElimDefs$assign_elim_resolve (assignElimDefs$assign_elim_copy fn) n op =
        Var w ==> ?x. op = Var x /\ RTC (ae_copy_link fn) x w` by
    (Induct >> simp[assignElimDefsTheory.assign_elim_resolve_def, relationTheory.RTC_REFL] >>
     Cases >> simp[assignElimDefsTheory.assign_elim_resolve_def] >>
     gen_tac >> CASE_TAC >> simp[relationTheory.RTC_REFL] >>
     strip_tac >> first_x_assum drule >> strip_tac >> gvs[] >>
     irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> BETA_TAC >> metis_tac[]) >>
  simp[assignElimDefsTheory.assign_elim_copies_def, FLOOKUP_o_f, AllCaseEqs()] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[] >>
  irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> BETA_TAC >> metis_tac[]
QED

(* The same along one link: the second hypothesis of
   inl_restore_links_redefined_before_use. *)
Theorem ae_copy_link_pointer_derived:
  ae_copy_link fn u x /\ x IN pointer_derived_vars fn (set roots) ==>
  u IN pointer_derived_vars fn (set roots)
Proof
  strip_tac >> drule assignElimMapTheory.assign_elim_copy_lookup >>
  strip_tac >> irule lowerDloadPtrClosureTheory.pointer_derived_vars_edge >> simp[] >>
  rename1 `MEM inst bb.bb_instructions` >>
  qexistsl_tac [`inst`, `x`] >> simp[] >>
  drule assignElimMapTheory.assign_elim_forwardable_shape >>
  simp[is_pointer_preserving_op_def] >> metis_tac[MEM_fn_insts]
QED

(* Membership back through a copy pair: a name whose copy source is derived
   from the roots is derived from them. *)
Theorem ae_copies_pointer_derived:
  FLOOKUP (assignElimDefs$assign_elim_copies fn) x = SOME (Var y) /\
  y IN pointer_derived_vars fn (set roots) ==>
  x IN pointer_derived_vars fn (set roots)
Proof
  strip_tac >> drule ae_copies_links >> strip_tac >>
  mp_tac (Q.ISPECL [`ae_copy_link fn`,
    `\z. z IN pointer_derived_vars fn (set roots)`, `y:string`]
    relationTheory.RTC_ALT_INDUCT) >>
  BETA_TAC >> impl_tac >- metis_tac[ae_copy_link_pointer_derived] >>
  metis_tac[]
QED

Triviality ae_window_operand_origin:
  passSharedDefs$subst_op_map (assignElimDefs$assign_elim_copies fn) op = Var w ==>
  op = Var w \/
  ?u. op = Var u /\ FLOOKUP (assignElimDefs$assign_elim_copies fn) u = SOME (Var w)
Proof
  Cases_on `op` >> simp[passSharedDefsTheory.subst_op_map_def,AllCaseEqs()] >> metis_tac[]
QED

(* The first condition of partition_alignment_readers, and with the other two
   conclusions the one of partition_alignment_pointer_subset. *)
Theorem ae_window_rewrite_reader:
  ae_window_rewrite fn (pointer_derived_vars fn (set roots)) i j /\
  w IN pointer_derived_vars fn (set roots) /\ MEM (Var w) j.inst_operands ==>
  (?u. u IN pointer_derived_vars fn (set roots) /\ MEM (Var u) i.inst_operands) /\
  (is_pointer_preserving_op j.inst_opcode ==>
   is_pointer_preserving_op i.inst_opcode) /\
  set j.inst_outputs SUBSET set i.inst_outputs
Proof
  BETA_TAC >> strip_tac >>
  conj_tac
  >- (Cases_on `i.inst_opcode = PHI` >- metis_tac[] >>
      `?op. MEM op i.inst_operands /\
            passSharedDefs$subst_op_map (assignElimDefs$assign_elim_copies fn) op = Var w`
        by metis_tac[MEM_MAP] >>
      pop_assum strip_assume_tac >> drule_all ae_window_operand_origin >>
      metis_tac[ae_copies_pointer_derived]) >>
  asm_rewrite_tac[SUBSET_REFL]
QED

(* inl_restore_links_redefined_before_use at ae_copy_link: on a path from the
   restore that does not write w, no position reads a name whose copy chain
   ends in w.  ssa_form: R8, at 20 R9.  It gives a link's name one writer, the
   removed ASSIGN. *)
Theorem ae_copies_redefined_before_use:
  ssa_form fn /\
  inl_restore_redefined_before_use fn closing r
    (pointer_derived_vars fn (set roots)) /\
  FLOOKUP (assignElimDefs$assign_elim_copies fn) u = SOME (Var w) /\
  w IN pointer_derived_vars fn (set roots) /\
  RTC (inl_restore_unwritten_edge fn w) (closing.bb_label,SUC r) (lbl,k) /\
  lookup_block lbl fn.fn_blocks = SOME b /\ k < LENGTH b.bb_instructions ==>
  ~MEM (Var u) (EL k b.bb_instructions).inst_operands
Proof
  strip_tac >> drule ae_copies_links >> strip_tac >>
  `!u x i. ae_copy_link fn u x /\ MEM i (fn_insts fn) /\ MEM u i.inst_outputs ==>
           MEM (Var x) i.inst_operands` by
    (MAP_EVERY qx_gen_tac [`src`, `x`, `i`] >> strip_tac >>
     drule assignElimMapTheory.assign_elim_copy_lookup >> strip_tac >>
     rename1 `MEM writer bb.bb_instructions` >>
     `MEM writer (fn_insts fn) /\ MEM src writer.inst_outputs` by metis_tac[MEM_fn_insts, MEM] >>
     `i = writer` by metis_tac[ssa_unique_output] >> gvs[]) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `closing` |-> `closing`, `r` |-> `r`,
    `D` |-> `pointer_derived_vars fn (set roots)`, `link` |-> `ae_copy_link fn`,
    `w` |-> `w`, `lbl` |-> `lbl`, `u` |-> `u`, `k` |-> `k`, `b` |-> `b`]
    inl_restore_links_redefined_before_use) >>
  BETA_TAC >> asm_rewrite_tac[] >> metis_tac[ae_copy_link_pointer_derived]
QED

Triviality ae_restore_positions:
  wf_function fn /\
  partition_alignment (ae_window_rewrite fn) (\D i. F) c (\l i. F)
    (ae_window_dropped fn) D fn g /\
  (!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label g.fn_blocks = SOME (B b)) ==>
  (!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions /\
     ~ae_window_dropped fn b.bb_label i ==>
     c b.bb_label i < LENGTH (B b).bb_instructions /\
     ae_window_rewrite fn D (EL i b.bb_instructions)
       (EL (c b.bb_label i) (B b).bb_instructions)) /\
  (!b k. MEM b fn.fn_blocks /\ k < LENGTH (B b).bb_instructions ==>
     ?i. i < LENGTH b.bb_instructions /\ ~ae_window_dropped fn b.bb_label i /\
         k = c b.bb_label i) /\
  (!b i j. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions /\
     j < LENGTH b.bb_instructions /\ ~ae_window_dropped fn b.bb_label i /\
     ~ae_window_dropped fn b.bb_label j ==>
     (c b.bb_label i < c b.bb_label j <=> i < j))
Proof
  simp[partition_alignment_def, prefix_crossed_def] >> strip_tac >>
  `!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label fn.fn_blocks = SOME b`
    by metis_tac[wf_lookup_block] >>
  `!b. MEM b fn.fn_blocks ==>
     (!i j. i < j /\ j < LENGTH b.bb_instructions /\ ~ae_window_dropped fn b.bb_label i /\
         ~ae_window_dropped fn b.bb_label j ==> c b.bb_label i < c b.bb_label j) /\
     (!i. i < LENGTH b.bb_instructions /\ ~ae_window_dropped fn b.bb_label i ==>
       c b.bb_label i < LENGTH (B b).bb_instructions /\
       ae_window_rewrite fn D (EL i b.bb_instructions)
         (EL (c b.bb_label i) (B b).bb_instructions)) /\
     (!k. k < LENGTH (B b).bb_instructions ==>
       ?i. i < LENGTH b.bb_instructions /\ ~ae_window_dropped fn b.bb_label i /\ k = c b.bb_label i)` by
    (gen_tac >> strip_tac >>
     `lookup_block b.bb_label fn.fn_blocks = SOME b /\
      lookup_block b.bb_label g.fn_blocks = SOME (B b)` by metis_tac[] >>
     qpat_assum `!l b t. _` (qspecl_then [`b.bb_label`, `b`, `(B:basic_block -> basic_block) b`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     BETA_TAC >> asm_rewrite_tac[optionTheory.SOME_11] >> metis_tac[]) >>
  rpt conj_tac >- metis_tac[] >- metis_tac[] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!b. MEM b fn.fn_blocks ==> (!i j. _) /\ _` (qspec_then `b` mp_tac) >>
  asm_rewrite_tac[] >> disch_then (assume_tac o CONJUNCT1) >>
  eq_tac >> strip_tac
  >- (CCONTR_TAC >> `i <> j` by (strip_tac >> gvs[]) >>
      `j < i` by decide_tac >>
      `c b.bb_label j < c b.bb_label i` by (first_x_assum irule >> simp[]) >>
      decide_tac) >>
  first_x_assum irule >> simp[]
QED

Theorem ae_restore_geometry:
  g = assignElimDefs$assign_elim_function fn /\
  wf_function fn /\ wf_function g /\ fn_labels g = fn_labels fn /\ ssa_form fn /\
  B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) /\
  partition_alignment (ae_window_rewrite fn) (\D i. F) c (\l i. F)
    (ae_window_dropped fn) D fn g /\
  ^(nb ``^phi_window fn oa a om oc r v``) /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} /\
  a' = c oa.bb_label a /\ r' = c oc.bb_label r ==>
  ^(nb ``^phi_window g ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r' v``)
Proof
  disch_then (fn th => assume_tac (CONJUNCT1 (funpow 6 CONJUNCT2 th)) >>
    strip_assume_tac th) >>
  RULE_ASSUM_TAC BETA_RULE >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  qpat_x_assum `B = _` kall_tac >>
  `!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label g.fn_blocks = SOME (B b)` by metis_tac[] >>
  drule_all ae_restore_positions >> strip_tac >>
  `~ae_window_dropped fn oa.bb_label a /\ ~ae_window_dropped fn oc.bb_label r`
    by metis_tac[ae_window_ends_not_dropped] >>
  `c oa.bb_label a < LENGTH (B oa).bb_instructions /\
   ae_window_rewrite fn D (EL a oa.bb_instructions) (EL (c oa.bb_label a) (B oa).bb_instructions) /\
   c oc.bb_label r < LENGTH (B oc).bb_instructions /\
   ae_window_rewrite fn D (EL r oc.bb_instructions) (EL (c oc.bb_label r) (B oc).bb_instructions)`
    by metis_tac[] >>
  `v NOTIN FDOM (assignElimDefs$assign_elim_copies fn)` by metis_tac[ae_window_root_nondomain] >>
  `(EL (c oc.bb_label r) (B oc).bb_instructions).inst_operands = [Var v]` by
    (RULE_ASSUM_TAC BETA_RULE >>
     fs[passSharedDefsTheory.subst_op_map_def, FLOOKUP_DEF] >> metis_tac[]) >>
  `!d. MEM d fn.fn_blocks ==> (MEM (B d) (MAP B om) <=> MEM d om)` by
    (fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `!d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\
     ~ae_window_dropped fn d.bb_label i ==>
     (^(nb ``^phi_region oa a om oc r d (i:num)``) <=>
      ^(nb ``^phi_region ((B:basic_block -> basic_block) oa) a' (MAP B om)
        (B oc) r' (B d) ((c:string -> num -> num) d.bb_label i)``))` by
    (rpt gen_tac >> strip_tac >>
     irule makeSsaRestoreCarryScratchTheory.restore_window_region_at_rank >>
     rpt conj_tac >| [metis_tac[], metis_tac[], metis_tac[], metis_tac[],
       disch_then SUBST_ALL_TAC >> metis_tac[],
       disch_then SUBST_ALL_TAC >> metis_tac[arithmeticTheory.NOT_LESS]]) >>
  `!b k. ^(nb ``^phi_region ((B:basic_block -> basic_block) oa) a' (MAP B om)
        (B oc) r' b (k:num)``) ==> MEM b g.fn_blocks` by
    (rpt gen_tac >> IF_CASES_TAC >> strip_tac >> fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `!b k. MEM b g.fn_blocks /\ k < LENGTH b.bb_instructions ==>
     ?d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\
       ~ae_window_dropped fn d.bb_label i /\ b = B d /\ k = c d.bb_label i /\
       ae_window_rewrite fn D (EL i d.bb_instructions) (EL k b.bb_instructions) /\
       (^(nb ``^phi_region oa a om oc r d (i:num)``) <=>
        ^(nb ``^phi_region ((B:basic_block -> basic_block) oa) a' (MAP B om)
            (B oc) r' b (k:num)``))` by
    (rpt strip_tac >> `?d. MEM d fn.fn_blocks /\ b = B d` by metis_tac[MEM_MAP] >>
     pop_assum strip_assume_tac >> qpat_x_assum `b = B d` SUBST_ALL_TAC >>
     `?i. i < LENGTH d.bb_instructions /\ ~ae_window_dropped fn d.bb_label i /\
          k = c d.bb_label i` by metis_tac[] >>
     pop_assum strip_assume_tac >> qexistsl_tac [`d`, `i`] >>
     asm_rewrite_tac[] >> conj_tac >- metis_tac[] >>
     qpat_assum `!d i. MEM d fn.fn_blocks /\ _ ==> (_ <=> _)`
       (qspecl_then [`d`, `i`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (fn th => qpat_assum `a' = _` (fn ha =>
       qpat_assum `r' = _` (fn hr => REWRITE_TAC[REWRITE_RULE [ha,hr] th])))) >>
  `(B oa = B oc <=> oa = oc) /\ ~MEM (B oa) (MAP B om) /\ ~MEM (B oc) (MAP B om) /\
   (oa = oc ==> c oa.bb_label a < c oc.bb_label r)` by metis_tac[] >>
  `MAP (\b. b.bb_label) (MAP B om) = MAP (\b. b.bb_label) om` by
    (simp[MAP_MAP_o, MAP_EQ_f] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `oa <> oc ==> ~MEM (HD g.fn_blocks) (B oc::MAP B om)` by
    (`MEM (HD fn.fn_blocks) fn.fn_blocks` by
       (Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def]) >>
     fs[MEM_MAP, EVERY_MEM] >> metis_tac[]) >>
  `MEM (B oa) g.fn_blocks /\ MEM (B oc) g.fn_blocks /\
   EVERY (\b. MEM b g.fn_blocks) (MAP B om) /\ (B oc).bb_label = oc.bb_label` by
    (simp[EVERY_MAP, EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  qpat_x_assum `g.fn_blocks = MAP B _` kall_tac >>
  qpat_x_assum `HD g.fn_blocks = _` kall_tac >>
  qpat_x_assum `g = assignElimDefs$assign_elim_function fn` kall_tac >>
  ASM_REWRITE_TAC[] >> BETA_TAC >>
  conj_tac
  >- (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_assum `!b k. MEM b g.fn_blocks /\ _ ==> ?d i. _` (qspecl_then [`b`,`j`] mp_tac) >>
      impl_tac >- (conj_tac >- (first_assum irule >> qexists_tac `j` >> asm_rewrite_tac[]) >> asm_rewrite_tac[]) >> strip_tac >>
      `d <> oc \/ i <> r` by metis_tac[] >>
      `^(nb ``^phi_clean fn v (EL (i:num) d.bb_instructions)``)` by
        (qpat_assum `!b j. _ ==> ~MEM v _ /\ _` (qspecl_then [`d`, `i`] mp_tac) >>
         impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> DISCH_THEN ACCEPT_TAC) >>
      RULE_ASSUM_TAC BETA_RULE >> metis_tac[SUBSET_DEF]) >>
  conj_tac
  >- (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_assum `!b k. MEM b g.fn_blocks /\ _ ==> ?d i. _` (qspecl_then [`b`,`j`] mp_tac) >>
      impl_tac >- (conj_tac >- (first_assum irule >> qexists_tac `j` >> asm_rewrite_tac[]) >> asm_rewrite_tac[]) >>
      strip_tac >> RULE_ASSUM_TAC BETA_RULE >> metis_tac[]) >>
  strip_tac >> conj_tac >- metis_tac[] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `!b k. MEM b g.fn_blocks /\ _ ==> ?d i. _` (qspecl_then [`b`,`j`] mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  RULE_ASSUM_TAC BETA_RULE >>
  `is_terminator (EL i d.bb_instructions).inst_opcode` by
    (fs[MEM] >> gvs[is_terminator_def]) >>
  qpat_assum `oa <> oc ==> ~MEM (HD fn.fn_blocks) _ /\ _` (mp_tac o CONJUNCT2 o
    C MATCH_MP (ASSUME ``(oa:basic_block) <> oc``)) >>
  disch_then (qspecl_then [`d`, `i`, `lbl`] mp_tac) >>
  impl_tac >- metis_tac[] >> simp[] >> metis_tac[]
QED

Triviality ae_restore_confined:
  wf_function fn /\ wf_function g /\ ^(nb ``^phi_window fn oa a om oc r v``) /\
  ^(nb ``^phi_window g ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r' v``) /\
  inl_restore_confined fn oa a om oc r /\
  fn_labels g = fn_labels fn /\ B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) /\
  partition_alignment (ae_window_rewrite fn) (\D i. F) c (\l i. F)
    (ae_window_dropped fn) D fn g /\
  a' = c oa.bb_label a /\ r' = c oc.bb_label r /\
  ~ae_window_dropped fn oa.bb_label a /\ ~ae_window_dropped fn oc.bb_label r /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} ==>
  inl_restore_confined g (B oa) a' (MAP B om) (B oc) r'
Proof
  strip_tac >> drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  qpat_x_assum `B = _` kall_tac >>
  `!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label g.fn_blocks = SOME (B b)` by
    metis_tac[] >>
  drule_all ae_restore_positions >> strip_tac >>
  PURE_REWRITE_TAC[inl_restore_confined_at_positions] >> qexists_tac `v` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  `?d. b = B d /\ MEM d fn.fn_blocks` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >> qpat_x_assum `b = B d` SUBST_ALL_TAC >>
  `?i. i < LENGTH d.bb_instructions /\ ~ae_window_dropped fn d.bb_label i /\ k = c d.bb_label i`
    by metis_tac[] >>
  rename1 `k = c d.bb_label idx` >>
  `ae_window_rewrite fn (pointer_derived_vars fn {v}) (EL idx d.bb_instructions)
     (EL k (B d).bb_instructions) /\ w IN pointer_derived_vars fn {v}` by metis_tac[SUBSET_DEF] >>
  mp_tac (Q.INST [`roots` |-> `[v]`, `i` |-> `EL idx d.bb_instructions`,
    `j` |-> `EL k ((B:basic_block -> basic_block) d).bb_instructions`] ae_window_rewrite_reader) >>
  simp[] >> strip_tac >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_confined_reader_position >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac) >- fs[] >>
  DISJ2_TAC >>
  irule (DISCH_ALL (snd (EQ_IMP_RULE (UNDISCH (Q.INST [`fn` |-> `g`]
    makeSsaRestoreCarryScratchTheory.restore_interior_position))))) >>
  `inl_restore_inside oa a om oc r d idx <=>
   inl_restore_inside (B oa) a' (MAP B om) (B oc) r' (B d) k` by
    (irule o2RestoreInterfaceScratchTheory.restore_inside_at_rank >>
     `!m. MEM m om ==> (B m = B d <=> m = d)` by
       (rpt strip_tac >>
        qpat_assum `!b e. MEM b fn.fn_blocks /\ MEM e fn.fn_blocks ==> _`
          (qspecl_then [`m`, `d`] mp_tac) >>
        qpat_assum `EVERY (\b. MEM b fn.fn_blocks) om`
          (mp_tac o Q.SPEC `m` o PURE_REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
     `MEM d om <=> MEM (B d) (MAP B om)` by
       (simp[MEM_MAP] >> eq_tac >- (disch_tac >> qexists_tac `d` >> simp[]) >>
        disch_then (qx_choose_then `mid` strip_assume_tac) >>
        qpat_assum `!m. MEM m om ==> _` (qspec_then `mid` (fn inj =>
          qpat_assum `MEM mid om` (fn member =>
            qpat_assum `B d = B mid`
              (SUBST_ALL_TAC o MATCH_MP (fst (EQ_IMP_RULE (MATCH_MP inj member))) o SYM)))) >>
        simp[]) >>
     simp[] >> conj_tac
     >- (disch_then SUBST_ALL_TAC >>
         qpat_assum `!b i j. MEM b fn.fn_blocks /\ _ ==> (_ < _ <=> i < j)`
           (qspecl_then [`oa`, `a`, `idx`] mp_tac) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then (ACCEPT_TAC o SYM)) >>
     disch_then SUBST_ALL_TAC >>
     qpat_assum `!b i j. MEM b fn.fn_blocks /\ _ ==> (_ < _ <=> i < j)`
       (qspecl_then [`oc`, `idx`, `r`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (ACCEPT_TAC o SYM)) >>
  conj_tac >- metis_tac[] >>
  conj_tac >- (qexists_tac `g` >> asm_rewrite_tac[] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality ae_restore_redefined:
  g = assignElimDefs$assign_elim_function fn /\ wf_function fn /\ wf_function g /\
  fn_labels g = fn_labels fn /\ ssa_form fn /\
  B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) /\
  partition_alignment (ae_window_rewrite fn) (\D i. F) cur (\l i. F)
    (ae_window_dropped fn) D fn g /\
  (!l b t. lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t ==>
     cur l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
     cur l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1 /\
     ~ae_window_dropped fn l (LENGTH b.bb_instructions - 1) /\
     !i k. i < k /\ k < LENGTH b.bb_instructions /\
           (ae_window_dropped fn l i \/ ae_window_dropped fn l k) ==>
           cur l i <= cur l k /\ (~ae_window_dropped fn l i ==> cur l i < cur l k)) /\
  ^(nb ``^phi_window fn oa a om oc r v``) /\
  r' = cur oc.bb_label r /\ ~ae_window_dropped fn oc.bb_label r /\
  inl_restore_redefined_before_use fn oc r (pointer_derived_vars fn {v}) /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} ==>
  inl_restore_redefined_before_use g (B oc) r' (pointer_derived_vars g {v})
Proof
  strip_tac >> drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  qpat_x_assum `B = _` kall_tac >>
  `!d. MEM d fn.fn_blocks ==> lookup_block d.bb_label g.fn_blocks = SOME (B d)`
    by metis_tac[] >>
  drule_all ae_restore_positions >> strip_tac >>
  PURE_REWRITE_TAC[inl_restore_redefined_before_use_at_positions] >>
  rpt gen_tac >> strip_tac >>
  `?old. lookup_block lbl fn.fn_blocks = SOME old` by
    metis_tac[fn_labels_def,lookup_block_labels_agree,optionTheory.IS_SOME_EXISTS] >>
  pop_assum strip_assume_tac >>
  `MEM old fn.fn_blocks /\ old.bb_label = lbl /\ B old = b` by
    metis_tac[lookup_block_MEM, lookup_block_label,optionTheory.SOME_11] >>
  `?i. i < LENGTH old.bb_instructions /\ ~ae_window_dropped fn lbl i /\ k = cur lbl i`
    by metis_tac[] >>
  pop_assum strip_assume_tac >>
  `ae_window_rewrite fn D (EL i old.bb_instructions) (EL k b.bb_instructions)` by metis_tac[] >>
  `!l b i. lookup_block l fn.fn_blocks = SOME b /\ i < LENGTH b.bb_instructions /\
     ae_window_dropped fn l i ==> ~MEM w (EL i b.bb_instructions).inst_outputs` by
    (mp_tac (Q.INST [`opening` |-> `oa`] ae_dropped_not_derived_writer) >> asm_rewrite_tac[] >> metis_tac[]) >>
  mp_tac (Q.INST [`T1` |-> `\i j. !dst. MEM dst (extend_window_targets j) ==> MEM dst (extend_window_targets i)`,
    `rewrite` |-> `ae_window_rewrite fn`, `inserted` |-> `\(D:string set) (i:instruction). F`,
    `dropped` |-> `ae_window_dropped fn`, `cursor` |-> `cur`, `closing` |-> `oc`, `v` |-> `w`]
    makeSsaRestoreCarryScratchTheory.partition_alignment_path_premises_unmoved) >>
  BETA_TAC >> impl_tac >- (asm_rewrite_tac[] >> rpt conj_tac >> rpt gen_tac >> simp[]) >>
  strip_tac >>
  `(B oc).bb_label = oc.bb_label` by metis_tac[] >>
  `RTC (inl_restore_unwritten_edge fn w) (oc.bb_label,SUC r) (lbl,i)` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `g`, `v` |-> `w`, `n` |-> `w`,
       `c` |-> `oc.bb_label`, `h` |-> `lbl`, `source` |-> `old`, `target` |-> `b`,
       `j` |-> `i`, `j'` |-> `k`, `r` |-> `r`, `r'` |-> `r'`, `cursor` |-> `cur`]
      makeSsaRestoreCarryScratchTheory.restore_unwritten_path_pullback_targets) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `w IN pointer_derived_vars fn {v}` by metis_tac[SUBSET_DEF] >>
  strip_tac >> RULE_ASSUM_TAC BETA_RULE >>
  `~MEM (Var w) (EL i old.bb_instructions).inst_operands` by
    metis_tac[inl_restore_redefined_before_use_at_positions] >>
  Cases_on `(EL i old.bb_instructions).inst_opcode = PHI` >- metis_tac[] >>
  `?op. MEM op (EL i old.bb_instructions).inst_operands /\
     passSharedDefs$subst_op_map (assignElimDefs$assign_elim_copies fn) op = Var w` by
    metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >> drule ae_window_operand_origin >> strip_tac >- metis_tac[] >>
  mp_tac (Q.INST [`roots` |-> `[v]`, `closing` |-> `oc`, `b` |-> `old`, `k` |-> `i`]
    ae_copies_redefined_before_use) >>
  simp[] >> metis_tac[]
QED

(* AssignElimination at positions 8, 14, 19, 21 and 32.  R8 (R9 at 20)
   gives SSA: the DALLOCA output v is no ASSIGN's output, so v is outside
   the copy map and SETFMP [Var v] stays; dropped ASSIGNs are no window
   opcode and output no v; a use rewritten through the map is derived iff
   the use it replaces was.  PHI operands are not rewritten. *)
Theorem ae_o2_restore_discipline:
  ^(restore_carry ``CFP_Simple VP_AssignElimination`` ``[7; 13; 18; 20; 31]`` ``T``)
Proof
  strip_tac >> drule o2RunAssignElimTheory.ae_stage_functions >> strip_tac >>
  qpat_assum `C'.ctx_functions = MAP _ _` (fn th => PURE_REWRITE_TAC [th, EVERY_MAP]) >>
  ONCE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >> qx_gen_tac `fn` >> strip_tac >>
  `o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row j fn`
    by metis_tac[o1_ctx_shape_at_def, o2_fn_row_djmp_inv_def, EVERY_MEM] >>
  qpat_assum `EVERY (\f. !closing r. _) C.ctx_functions`
    (qspec_then `fn` mp_tac o ONCE_REWRITE_RULE [EVERY_MEM]) >>
  BETA_TAC >> impl_tac >- first_assum ACCEPT_TAC >> disch_tac >>
  `ssa_form fn` by
    (qpat_assum `MEM j [7; 13; 18; 20; 31]` mp_tac >> PURE_REWRITE_TAC [MEM] >>
     strip_tac >> gvs[o2_fn_row_def, wf_ssa_def, venomWeakSsaDefsTheory.ssa_weak_def]) >>
  qabbrev_tac `g = assignElimDefs$assign_elim_function fn` >>
  qpat_assum `Abbrev (g = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  `wf_function fn /\ fn_inst_wf fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)`
    by fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `wf_function g /\ fn_labels g = fn_labels fn` by
    metis_tac[markerTheory.Abbrev_def,assignElimPassProofsTheory.assign_elim_pin_preserves_wf_function,
      assignElimPassProofsTheory.assign_elim_pin_shape_o2_label_safe,assignElimPreserveTheory.pin_labels] >>
  qabbrev_tac `B = \b. THE (lookup_block b.bb_label g.fn_blocks)` >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  mp_tac (Q.INST [`D` |-> `{}:string set`] ae_function_partition_alignment) >>
  impl_tac >- asm_rewrite_tac[] >>
  qpat_assum `g = _` (fn th =>
    disch_then (Q.X_CHOOSE_THEN `c` (strip_assume_tac o PURE_REWRITE_RULE [GSYM th]))) >>
  `!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label g.fn_blocks = SOME (B b)` by metis_tac[] >>
  drule_all ae_restore_positions >> strip_tac >>
  MAP_EVERY qx_gen_tac [`closing`, `r'`] >> strip_tac >>
  `?oc. closing = B oc /\ MEM oc fn.fn_blocks` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >> qpat_x_assum `closing = B oc` SUBST_ALL_TAC >>
  `?r. r < LENGTH oc.bb_instructions /\ ~ae_window_dropped fn oc.bb_label r /\
       r' = c oc.bb_label r` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  `ae_window_rewrite fn {} (EL r oc.bb_instructions) (EL r' (B oc).bb_instructions)` by metis_tac[] >>
  `(EL r oc.bb_instructions).inst_opcode = SETFMP` by (RULE_ASSUM_TAC BETA_RULE >> metis_tac[]) >>
  qpat_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`oc`,`r`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (Q.X_CHOOSE_THEN `oa` (Q.X_CHOOSE_THEN `a` (Q.X_CHOOSE_THEN `om`
    (Q.X_CHOOSE_THEN `v` (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac th))))) >>
  `pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v}` by
    (mp_tac (INST [mk_var ("pairing", ``:string -> num -> num``) |-> ``c:string -> num -> num``]
      (Q.INST [`roots` |-> `{v}`, `rewrite` |-> `ae_window_rewrite fn`,
       `inserted` |-> `\(D:string set) (i:instruction). F`,
       `moved` |-> `\(l:string) (i:num). F`, `dropped` |-> `ae_window_dropped fn`,
       `D` |-> `pointer_derived_vars fn {v}`]
      partition_alignment_pointer_subset)) >>
     BETA_TAC >> simp[] >> impl_tac
     >- (conj_tac
         >- (MAP_EVERY qx_gen_tac [`inst`, `out`, `w`] >> strip_tac >>
             mp_tac (Q.INST [`roots` |-> `[v]`, `i` |-> `inst`, `j` |-> `out`]
               ae_window_rewrite_reader) >> simp[] >> metis_tac[]) >>
         qpat_assum `partition_alignment _ _ c _ _ {} fn g` mp_tac >>
         qpat_assum `g = _` (fn th => PURE_REWRITE_TAC[GSYM th, partition_alignment_def]) >>
         BETA_TAC >> REWRITE_TAC[]) >> DISCH_THEN ACCEPT_TAC) >>
  qabbrev_tac `a' = c oa.bb_label a` >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
  mp_tac (BETA_RULE (Q.INST [`D` |-> `{}:string set`] ae_restore_geometry)) >>
  impl_tac >- rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >>
  disch_then assume_tac >>
  `~ae_window_dropped fn oa.bb_label a /\ ~ae_window_dropped fn oc.bb_label r`
    by metis_tac[ae_window_ends_not_dropped] >>
  qexistsl_tac [`(B:basic_block -> basic_block) oa`, `a':num`, `MAP B om`, `v`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (mp_tac (BETA_RULE (Q.INST [`D` |-> `{}:string set`] ae_restore_confined)) >>
      impl_tac >- rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> DISCH_THEN ACCEPT_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`D` |-> `{}:string set`, `cur` |-> `c`] ae_restore_redefined)) >>
  impl_tac >- rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> DISCH_THEN ACCEPT_TAC
QED

(* ru_lookup_block_filter and ru_kept_position (o2RemoveUnusedKeepOrder) at
   the pass's own keep predicate: remove_unused_function is
   remove_unused_function_with at it, by remove_unused_function_instance.
   STATED, NOT PROVED. *)
Theorem ru_must_preserve_lookup_block_filter:
  fn' = removeUnusedProofs$remove_unused_function_with
          removeUnusedDefs$remove_unused_must_preserve_op fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  lookup_block l fn.fn_blocks = SOME bb ==>
  ?bb'. lookup_block l fn'.fn_blocks = SOME bb' /\
        bb'.bb_instructions = FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule_all ru_function_block_filter >> strip_tac >>
  qexists_tac `bb'` >> simp[] >>
  `bb'.bb_label = l` by
    (qpat_assum `bb' = _` (mp_tac o Q.AP_TERM `\b. b.bb_label`) >> simp[] >> metis_tac[lookup_block_label]) >>
  irule venomExecPropsTheory.MEM_lookup_block >> metis_tac[ru_function_wf,wf_function_def,fn_labels_def]
QED

Theorem ru_must_preserve_kept_position:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn' = removeUnusedProofs$remove_unused_function_with
          removeUnusedDefs$remove_unused_must_preserve_op fn /\
  lookup_block l fn.fn_blocks = SOME bb /\ lookup_block l fn'.fn_blocks = SOME bb' /\
  k < LENGTH bb.bb_instructions /\ j < LENGTH bb'.bb_instructions /\
  (EL k bb.bb_instructions).inst_id = (EL j bb'.bb_instructions).inst_id ==>
  bb'.bb_instructions = FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions /\
  EL k bb.bb_instructions = EL j bb'.bb_instructions /\
  j = LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE k bb.bb_instructions)) /\
  TAKE j bb'.bb_instructions =
    FILTER (\i. MEM i (fn_insts fn')) (TAKE k bb.bb_instructions) /\
  DROP j bb'.bb_instructions =
    FILTER (\i. MEM i (fn_insts fn')) (DROP k bb.bb_instructions)
Proof
  strip_tac >>
  drule_all ru_must_preserve_lookup_block_filter >> strip_tac >>
  `bb'.bb_instructions = FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions` by metis_tac[optionTheory.SOME_11] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `MEM (EL j bb'.bb_instructions) bb.bb_instructions` by
    (`MEM (EL j bb'.bb_instructions) bb'.bb_instructions` by simp[EL_MEM] >>
     metis_tac[MEM_FILTER]) >>
  `MEM (EL k bb.bb_instructions) (fn_insts fn) /\ MEM (EL j bb'.bb_instructions) (fn_insts fn)` by
    metis_tac[MEM_fn_insts,EL_MEM] >>
  `EL k bb.bb_instructions = EL j bb'.bb_instructions` by
    metis_tac[ao_fn_inst_id_injective,wf_function_def] >>
  `ALL_DISTINCT bb.bb_instructions` by
    metis_tac[fn_inst_ids_block_distinct,ALL_DISTINCT_MAP,wf_function_def] >>
  metis_tac[ru_filter_position]
QED

(* The two ends of a window are kept, unchanged. *)
Theorem ru_must_preserve_window_ends_kept:
  fn' = removeUnusedProofs$remove_unused_function_with
          removeUnusedDefs$remove_unused_must_preserve_op fn /\
  MEM i (fn_insts fn) /\ (i.inst_opcode = DALLOCA \/ i.inst_opcode = SETFMP) ==>
  MEM i (fn_insts fn')
Proof
  strip_tac >> drule ru_function_inst_members >>
  simp[remove_unused_must_preserve_op_def] >> metis_tac[]
QED

Overload "ru_window_dropped"[local] = ``
  \fn l i. ?b. lookup_block l fn.fn_blocks = SOME b /\
    i < LENGTH b.bb_instructions /\
    ~MEM (EL i b.bb_instructions)
       (fn_insts (removeUnusedDefs$remove_unused_function fn))``;

(* RemoveUnusedVariables keeps an instruction as it is or drops it.  The facts
   beside the alignment are the ones partition_alignment_path_premises_targets
   asks of its cursor, but for the one on dropped writers.  The hypotheses are
   in ru_o2_restore_discipline: the first two by the shape, wf_ssa by the row
   (R8 at 27 and 32). *)
Triviality ru_rank_strict:
  i < k /\ k <= LENGTH xs /\ P (EL i xs) ==>
  LENGTH (FILTER P (TAKE i xs)) < LENGTH (FILTER P (TAKE k xs))
Proof
  strip_tac >> mp_tac (Q.SPECL [`xs`,`P`,`i`] filter_take_keep) >>
  mp_tac (Q.SPECL [`xs`,`P`,`SUC i`,`k`] make_ssa_filter_count_mono) >> asm_simp_tac (srw_ss()) [] >> decide_tac
QED

Theorem ru_function_partition_alignment:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  ?pairing.
    partition_alignment (\D i j. j = i) (\D i. F) pairing (\l i. F)
      (ru_window_dropped fn) D fn (removeUnusedDefs$remove_unused_function fn) /\
    !l b t.
      lookup_block l fn.fn_blocks = SOME b /\
      lookup_block l (removeUnusedDefs$remove_unused_function fn).fn_blocks = SOME t ==>
      pairing l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
      pairing l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1 /\
      ~ru_window_dropped fn l (LENGTH b.bb_instructions - 1) /\
      !i k. i < k /\ k < LENGTH b.bb_instructions /\
            (ru_window_dropped fn l i \/ ru_window_dropped fn l k) ==>
            pairing l i <= pairing l k /\
            (~ru_window_dropped fn l i ==> pairing l i < pairing l k)
Proof
  strip_tac >>
  qabbrev_tac `g = remove_unused_function fn` >>
  qabbrev_tac `keep = \i. MEM i (fn_insts g)` >>
  qexists_tac `\l k. case lookup_block l fn.fn_blocks of NONE => 0
      | SOME b => LENGTH (FILTER keep (TAKE k b.bb_instructions))` >>
  rewrite_tac[partition_alignment_def] >> conj_tac >> rpt gen_tac >> strip_tac >>
  `t.bb_instructions = FILTER keep b.bb_instructions` by
    (fs[Abbr `keep`,Abbr `g`,remove_unused_function_instance] >>
     metis_tac[ru_must_preserve_lookup_block_filter,optionTheory.SOME_11]) >>
  `!i. i < LENGTH b.bb_instructions ==>
       (ru_window_dropped fn l i <=> ~keep (EL i b.bb_instructions))` by
    simp[Abbr `keep`,Abbr `g`]
  >- (simp[prefix_crossed_def] >> rpt conj_tac >> rpt strip_tac >> gvs[]
      >- metis_tac[ru_rank_strict,arithmeticTheory.LESS_IMP_LESS_OR_EQ,arithmeticTheory.LESS_TRANS]
      >- metis_tac[filter_take_lt]
      >- metis_tac[filter_take_el]
      >> metis_tac[make_ssa_filter_index_back]) >>
  `b.bb_instructions <> [] /\ is_terminator (LAST b.bb_instructions).inst_opcode` by
    metis_tac[lookup_block_MEM,wf_function_def,EVERY_MEM,bb_well_formed_def] >>
  `LENGTH b.bb_instructions - 1 < LENGTH b.bb_instructions` by
    (Cases_on `b.bb_instructions` >> fs[]) >>
  `keep (LAST b.bb_instructions)` by
    (fs[Abbr `keep`,Abbr `g`,remove_unused_function_instance] >>
     irule (cj 2 (MATCH_MP ru_function_inst_members (REFL
       ``remove_unused_function_with remove_unused_must_preserve_op fn``))) >>
     fs[is_removable_def] >> conj_tac
     >- (strip_tac >> fs[is_terminator_def]) >> irule MEM_fn_insts >> qexists_tac `b` >>
     simp[LAST_EL,EL_MEM] >> metis_tac[lookup_block_MEM,EL_MEM,arithmeticTheory.PRE_SUB1]) >>
  `keep (EL (LENGTH b.bb_instructions - 1) b.bb_instructions)` by
    metis_tac[LAST_EL,arithmeticTheory.PRE_SUB1] >>
  mp_tac (Q.SPECL [`b.bb_instructions`,`keep`,`LENGTH b.bb_instructions - 1`] (INST_TYPE [alpha |-> ``:instruction``] filter_take_keep)) >> simp[] >>
  `SUC (LENGTH b.bb_instructions - 1) = LENGTH b.bb_instructions` by decide_tac >>
  simp[] >> strip_tac >> rpt strip_tac >>
  metis_tac[make_ssa_filter_count_mono,ru_rank_strict,arithmeticTheory.LESS_IMP_LESS_OR_EQ,
            arithmeticTheory.LESS_TRANS,arithmeticTheory.SUC_SUB1]
QED

local open makeSsaRestoreCarryScratchTheory in
Triviality ru_window_transport:
  wf_function fn /\ wf_function g /\ fn_labels g = fn_labels fn /\
  partition_alignment (\D i j. j = i) (\D i. F) c (\l i. F) (ru_window_dropped fn) D fn g /\
  B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) /\
  (!u. pointer_derived_vars g {u} SUBSET pointer_derived_vars fn {u}) /\
  ^(nb ``^phi_window fn oa a om oc r v``) /\ inl_restore_confined fn oa a om oc r /\
  ~ru_window_dropped fn oa.bb_label a /\ ~ru_window_dropped fn oc.bb_label r ==>
  ^(nb ``^phi_window g ((B:basic_block->basic_block) oa) ((c:string->num->num) oa.bb_label a)
        (MAP B om) (B oc) (c oc.bb_label r) v``) /\
  inl_restore_confined g (B oa) (c oa.bb_label a) (MAP B om) (B oc) (c oc.bb_label r)
Proof
  strip_tac >> drule_all restore_aligned_block_map >> strip_tac >>
  qpat_x_assum `B = _` kall_tac >>
  `!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label fn.fn_blocks = SOME b` by metis_tac[wf_lookup_block] >>
  `!d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\ ~ru_window_dropped fn d.bb_label i ==>
       c d.bb_label i < LENGTH (B d).bb_instructions /\
       EL (c d.bb_label i) (B d).bb_instructions = EL i d.bb_instructions` by
    (qpat_assum `partition_alignment _ _ _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC[partition_alignment_def] >> BETA_TAC >> metis_tac[]) >>
  `!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions ==>
      ?d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\ ~ru_window_dropped fn d.bb_label i /\
            b = B d /\ j = c d.bb_label i` by
    (rpt gen_tac >> strip_tac >>  `?d. MEM d fn.fn_blocks /\ b = B d` by metis_tac[MEM_MAP] >>
     qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
       (mp_tac o PART_MATCH (fst o dest_conj o fst o dest_imp)
          (Q.INST [`l` |-> `d.bb_label`,`b` |-> `d`,`t` |-> `b`,`k` |-> `j`]
             partition_alignment_source) o concl) >>
     impl_tac >- metis_tac[] >> simp[] >> strip_tac >> qexistsl_tac [`d`,`i`] >> simp[]) >>
  `!d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\ ~ru_window_dropped fn d.bb_label i ==>
    (d = oa <=> B d = B oa) /\ (d = oc <=> B d = B oc) /\
    (MEM d om <=> MEM (B d) (MAP B om)) /\
    (d = oa ==> (a < i <=> c oa.bb_label a < c d.bb_label i)) /\
    (d = oc ==> (i < r <=> c d.bb_label i < c oc.bb_label r)) /\
    (d = oc ==> (i = r <=> c d.bb_label i = c oc.bb_label r))` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
       (mp_tac o PART_MATCH (el 2 o strip_conj o fst o dest_imp)
          (Q.INST [`B` |-> `B`,`a` |-> `a`,`r` |-> `r`,`om` |-> `om`,`oa` |-> `oa`,`oc` |-> `oc`]
            partition_alignment_restore_interior) o concl) >>
     impl_tac >- (simp[prefix_crossed_def] >> metis_tac[]) >>
     PURE_REWRITE_TAC[MEM_MAP] >> strip_tac >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     strip_tac >> metis_tac[fn_inst_ids_distinct_position_unique,wf_function_def]) >>
  `c oa.bb_label a < LENGTH (B oa).bb_instructions /\ c oc.bb_label r < LENGTH (B oc).bb_instructions /\
   EL (c oa.bb_label a) (B oa).bb_instructions = EL a oa.bb_instructions /\
   EL (c oc.bb_label r) (B oc).bb_instructions = EL r oc.bb_instructions` by metis_tac[] >>
  `EVERY (\b. MEM b g.fn_blocks) (MAP B om) /\
   MAP (\b. b.bb_label) (MAP B om) = MAP (\b. b.bb_label) om` by
    (simp[EVERY_MEM,MEM_MAP,MAP_MAP_o] >> fs[EVERY_MEM] >> metis_tac[MAP_CONG,combinTheory.o_DEF]) >>
  `!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions ==>
     ?d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\
       EL j b.bb_instructions = EL i d.bb_instructions /\ (b = B oc <=> d = oc) /\
       (b = B oc /\ j = c oc.bb_label r <=> d = oc /\ i = r) /\
       (^(nb ``^phi_region oa a om oc r d i``) <=>
        ^(nb ``^phi_region ((B:basic_block->basic_block) oa) ((c:string->num->num) oa.bb_label a) (MAP B om)
          (B oc) (c oc.bb_label r) b j``)) /\
       (inl_restore_inside oa a om oc r d i <=>
        inl_restore_inside (B oa) (c oa.bb_label a) (MAP B om) (B oc) (c oc.bb_label r) b j)` by
    (rpt gen_tac >> strip_tac >> qpat_assum `!b j. MEM b g.fn_blocks /\ _ ==> ?d i. _` (qspecl_then [`b`,`j`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >> qexistsl_tac [`d`,`i`] >>
     qpat_assum `!d i. _ ==> (d = oa <=> _ ) /\ _` (qspecl_then [`d`,`i`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >> PURE_REWRITE_TAC[ASSUME ``b = (B:basic_block->basic_block) d``,ASSUME ``j = (c:string->num->num) d.bb_label i``] >>
     rpt conj_tac >> TRY (irule restore_inside_at_rank ORELSE irule restore_window_region_at_rank) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> PURE_REWRITE_TAC[arithmeticTheory.LESS_OR_EQ] >> metis_tac[]) >>
  `MEM (B oa) g.fn_blocks /\ MEM (B oc) g.fn_blocks /\ (B oc).bb_label = oc.bb_label /\
   (B oa = B oc <=> oa = oc) /\ ~MEM (B oc) (MAP B om) /\ ~MEM (B oa) (MAP B om)` by
    (fs[MEM_MAP,EVERY_MEM] >> metis_tac[]) >>
  `B oa <> B oc ==> ~MEM (HD g.fn_blocks) (B oc::MAP B om)` by
    (MAP_EVERY (fn p => qpat_assum p mp_tac)
       [`MEM oa fn.fn_blocks`, `MEM oc fn.fn_blocks`, `EVERY (\b. MEM b fn.fn_blocks) om`,
        `HD g.fn_blocks = _`, `!b d. MEM b fn.fn_blocks /\ _ ==> (B b = B d <=> _)`,
        `oa <> oc ==> ~MEM (HD fn.fn_blocks) _ /\ _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM, MEM_MAP] >> rpt strip_tac >>
     Cases_on `fn.fn_blocks` >> fs[] >> metis_tac[]) >>
  `B oa = B oc ==> c oa.bb_label a < c oc.bb_label r` by metis_tac[] >>
  `!u w. w IN pointer_derived_vars g {u} ==> w IN pointer_derived_vars fn {u}` by metis_tac[SUBSET_DEF] >>
  qpat_x_assum `g.fn_blocks = _` kall_tac >>
  conj_tac
  >- (rpt conj_tac >> TRY (ASM_REWRITE_TAC[] >> NO_TAC) >> TRY (disch_tac >> conj_tac >- simp[]) >>
      rpt gen_tac >> strip_tac >>
      `MEM b g.fn_blocks` by (TRY (first_assum ACCEPT_TAC) >>
        qpat_assum `if _ then _ else _` mp_tac >> qpat_assum `EVERY _ (MAP B om)` mp_tac >>
        qpat_assum `MEM (B oa) g.fn_blocks` mp_tac >> qpat_assum `MEM (B oc) g.fn_blocks` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM] >> IF_CASES_TAC >> metis_tac[]) >>
      qpat_assum `!b j. _ ==> ?d i. _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _` (qspecl_then [`b`,`j`] mp_tac) >>
      impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >>
      qpat_assum `EL _ _ = EL _ _` (fn th => PURE_REWRITE_TAC[th]) >>
      qpat_assum `!b j. _ ==> ~MEM _ _ /\ _ /\ _` (qspecl_then [`d`,`i`] assume_tac) >>
      TRY (qpat_assum `oa <> oc ==> _ /\ _` (fn th =>
        assume_tac (DISCH (fst (dest_imp (concl th))) (Q.SPECL [`d`,`i`,`lbl`] (CONJUNCT2 (UNDISCH th)))))) >>
      qpat_assum `!b j. _ ==> ~MEM _ [JMP;JNZ;DJMP]` (qspecl_then [`d`,`i`] assume_tac) >>
      qpat_assum `!u w. _ ==> _` mp_tac >> rpt (qpat_x_assum `!x. _` kall_tac) >>
      qpat_x_assum `oa <> oc ==> _ /\ _` kall_tac >>
      qpat_x_assum `inl_restore_confined _ _ _ _ _ _` kall_tac >>
      disch_tac >> POP_ASSUM_LIST (fn ths => MAP_EVERY assume_tac (rev (List.take(ths,32)))) >>
      Cases_on `oa = oc` >> fs[Once COND_CLAUSES] >>
      Cases_on `d = oc` >> Cases_on `d = oa` >> gvs[SF CONJ_ss] >> metis_tac[]) >>
  PURE_REWRITE_TAC[inl_restore_confined_at_positions] >> qexists_tac `v` >>
  ASM_REWRITE_TAC[] >> rpt gen_tac >> strip_tac >>
  qpat_assum `!b j. _ ==> ?d i. _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _` (qspecl_then [`b`,`k`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >>
  `w IN pointer_derived_vars fn {v} /\ MEM (Var w) (EL i d.bb_instructions).inst_operands` by metis_tac[] >>
  drule_all restore_confined_reader_position >> strip_tac
  >- metis_tac[] >>
  disj2_tac >> irule (DISCH_ALL (snd (EQ_IMP_RULE (UNDISCH (Q.INST [`fn` |-> `g`] restore_interior_position))))) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]
QED

(* RemoveUnusedVariables at positions 28 and 33: dead removable
   instructions become NOPs, then every NOP is deleted, so indices move;
   DALLOCA and SETFMP are kept. *)
Theorem ru_o2_restore_discipline:
  ^(restore_carry ``CFP_Simple VP_RemoveUnusedVariables`` ``[27; 32]`` ``T``)
Proof
  strip_tac >> drule ru_stage_functions >> disch_then SUBST1_TAC >>
  PURE_REWRITE_TAC[EVERY_MAP,combinTheory.o_DEF,Once EVERY_MEM] >> BETA_TAC >>
  qx_gen_tac `fn` >> disch_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    (fs[o1_ctx_shape_at_def,EVERY_MEM] >> res_tac >>
     fs[o1_fn_shape_at_def,MEM,o2_fn_row_djmp_inv_def,o2_fn_row_def,wf_ssa_def]) >>
  qpat_x_assum `EVERY (\fn. !closing r. _) _` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `fn` mp_tac) >> BETA_TAC >> impl_tac >- ASM_REWRITE_TAC[] >>
  disch_tac >> qabbrev_tac `g = remove_unused_function fn` >>
  qabbrev_tac `B = \b. THE (lookup_block b.bb_label g.fn_blocks)` >>
  `g = remove_unused_function_with remove_unused_must_preserve_op fn` by simp[Abbr `g`,remove_unused_function_instance] >>
  `wf_function g /\ fn_labels g = fn_labels fn` by metis_tac[ru_function_wf,ru_function_labels] >>
  `!u. pointer_derived_vars g {u} SUBSET pointer_derived_vars fn {u}` by
    (gen_tac >> irule ru_pointer_subset >> simp[] >> metis_tac[ru_function_inst_members]) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE[markerTheory.Abbrev_def]) >>
  drule_all restore_aligned_block_map >> disch_then (strip_assume_tac o CONJUNCT2) >>
  `!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label fn.fn_blocks = SOME b` by metis_tac[wf_lookup_block] >>
  drule_all (Q.INST [`D` |-> `{}`] ru_function_partition_alignment) >>
  disch_then (Q.X_CHOOSE_THEN `ranker` strip_assume_tac o PURE_REWRITE_RULE [GSYM (ASSUME ``g = removeUnusedDefs$remove_unused_function fn``)]) >>
  `!lbl out k. lookup_block lbl g.fn_blocks = SOME out /\ k < LENGTH out.bb_instructions ==>
     ?old i. lookup_block lbl fn.fn_blocks = SOME old /\ MEM old fn.fn_blocks /\
      old.bb_label = lbl /\ B old = out /\ i < LENGTH old.bb_instructions /\
      ~ru_window_dropped fn lbl i /\ k = ranker lbl i /\ EL k out.bb_instructions = EL i old.bb_instructions` by
    (rpt gen_tac >> strip_tac >>
     `?old. lookup_block lbl fn.fn_blocks = SOME old` by
       metis_tac[fn_labels_def,lookup_block_labels_agree,optionTheory.IS_SOME_EXISTS] >>
     pop_assum strip_assume_tac >> drule_all partition_alignment_source >> simp[] >>
     strip_tac >> qexists_tac `i` >> metis_tac[lookup_block_MEM,lookup_block_label,optionTheory.SOME_11]) >>
  rpt gen_tac >> strip_tac >>
  `lookup_block closing.bb_label g.fn_blocks = SOME closing` by metis_tac[wf_lookup_block] >>
  qpat_assum `!lbl out k. _` (qspecl_then [`closing.bb_label`,`closing`,`r`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >>
  rename1 `lookup_block closing.bb_label fn.fn_blocks = SOME oc` >>
  `(EL i oc.bb_instructions).inst_opcode = SETFMP` by metis_tac[] >>
  qpat_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`oc`,`i`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >>
  disch_then (Q.X_CHOOSE_THEN `oa` (Q.X_CHOOSE_THEN `a` (Q.X_CHOOSE_THEN `om`
    (Q.X_CHOOSE_THEN `v` (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac th))))) >>
  `~ru_window_dropped fn oa.bb_label a /\ ~ru_window_dropped fn oc.bb_label i` by
    (simp[] >> metis_tac[ru_must_preserve_window_ends_kept,EL_MEM,MEM_fn_insts]) >>
  qexistsl_tac [`B oa`,`ranker oa.bb_label a`,`MAP B om`,`v`] >>
  mp_tac (Q.INST [`r` |-> `i`,`c` |-> `ranker`,`D` |-> `{}`] ru_window_transport) >>
  impl_tac >- (BETA_TAC >> PURE_REWRITE_TAC[EVERY_MEM] >> BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qpat_assum `partition_alignment _ _ _ _ _ _ _ _` mp_tac >> BETA_TAC >> PURE_REWRITE_TAC[ASSUME ``g = removeUnusedDefs$remove_unused_function fn``] >> simp[NoAsms]) >> disch_then (fn th => assume_tac (CONJUNCT1 th) >> assume_tac (CONJUNCT2 th)) >>
  qpat_assum `B oc = closing` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  qpat_assum `r = ranker _ _` (fn th => PURE_REWRITE_TAC[th]) >>
  qpat_assum `oc.bb_label = closing.bb_label` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  PURE_REWRITE_TAC[inl_restore_redefined_before_use_at_positions] >> rpt gen_tac >> strip_tac >>
  qpat_assum `!lbl out k. _` (qspecl_then [`lbl`,`b`,`k`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >> disch_then (Q.X_CHOOSE_THEN `old` (Q.X_CHOOSE_THEN `srcidx` strip_assume_tac)) >>
  strip_tac >>
  `MEM w (fn_ir_vars g) /\ MEM (Var w) (EL srcidx old.bb_instructions).inst_operands` by
    metis_tac[fn_ir_vars_operand,MEM_fn_insts,lookup_block_MEM,EL_MEM] >>
  `!l b t. lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t ==>
     !u. u < LENGTH b.bb_instructions /\ ru_window_dropped fn l u ==> ~MEM w (EL u b.bb_instructions).inst_outputs` by
    (rpt gen_tac >> strip_tac >> simp[] >> rpt strip_tac >>
     `MEM (EL u b'.bb_instructions) (fn_insts fn)` by metis_tac[MEM_fn_insts,lookup_block_MEM,EL_MEM] >>
     qpat_x_assum `~MEM _ (fn_insts _)` mp_tac >> PURE_REWRITE_TAC[GSYM (ASSUME ``g = removeUnusedDefs$remove_unused_function fn``)] >> metis_tac[ru_deleted_outputs]) >>
  qpat_assum `partition_alignment _ _ _ _ _ _ _ _` (mp_tac o PART_MATCH (el 3 o strip_conj o fst o dest_imp)
    (Q.INST [`T1` |-> `(\x y. y = x)`,`closing` |-> `oc`,`v` |-> `w`,`r` |-> `i`,
       `r'` |-> `r`] partition_alignment_path_premises_targets) o concl) >>
  BETA_TAC >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    ((rpt gen_tac >> disch_tac >> qpat_assum `!l b t. _ ==> ranker _ _ = _ /\ _` (qspecl_then [`l`,`b'`,`t`] mp_tac) >>
      qpat_assum `!l b t. _ ==> !u. _` (qspecl_then [`l`,`b'`,`t`] mp_tac) >>
      rpt (qpat_x_assum `!x. _` kall_tac) >> metis_tac[]) ORELSE (simp[] >> metis_tac[]))) >>
  strip_tac >>
  `RTC (inl_restore_unwritten_edge fn w) (oc.bb_label,SUC i) (lbl,srcidx)` by
    (mp_tac (Q.INST [`g` |-> `g`,`target` |-> `b`,`source` |-> `old`,`cursor` |-> `ranker`,
        `j` |-> `srcidx`,`j'` |-> `k`,`r'` |-> `r`,`r` |-> `i`,`c` |-> `(oc:basic_block).bb_label`,`moved` |-> `\l i. F`,
        `v` |-> `w`,`n` |-> `w`,`h` |-> `lbl`,`fn` |-> `fn`] restore_unwritten_path_pullback_partition) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
        >- (MAP_EVERY qx_gen_tac [`ll`,`tt`] >> disch_tac >>
          qpat_assum `!l out. _ ==> ?old. _ /\ ranker _ _ = _ /\ _` (qspecl_then [`ll`,`tt`] mp_tac) >>
          impl_tac >- first_assum ACCEPT_TAC >> disch_then (Q.X_CHOOSE_THEN `orig` strip_assume_tac) >> qexists_tac `orig` >>
          rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
          TRY (qpat_assum `LAST tt.bb_instructions = _` (fn th => PURE_REWRITE_TAC[th]) >> simp[NoAsms] >> NO_TAC) >>
          qx_gen_tac `idx` >> strip_tac >> conj_tac >- metis_tac[] >> qx_gen_tac `lastidx` >> strip_tac >>
          `~ru_window_dropped fn ll idx` by
            (qpat_assum `!l b t. _ ==> !u. _` (qspecl_then [`ll`,`orig`,`tt`] mp_tac) >>
             simp[] >> metis_tac[]) >>
          qpat_assum `!i k. _ ==> ranker _ _ < _` (qspecl_then [`idx`,`lastidx`] mp_tac) >>
          impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> BETA_TAC >> metis_tac[]) >> disch_then ACCEPT_TAC) >>
        simp[NoAsms,prefix_reader_clear_def,prefix_crossed_def] >> metis_tac[]) >> disch_then ACCEPT_TAC) >>
  `w IN pointer_derived_vars fn {v}` by metis_tac[SUBSET_DEF] >>
  qpat_assum `inl_restore_redefined_before_use fn _ _ _`
    (qspecl_then [`w`,`lbl`,`srcidx`,`old`] mp_tac o PURE_REWRITE_RULE [inl_restore_redefined_before_use_at_positions]) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac
QED
end

(* At the forwarding pass's input, the base-pointer analysis gives each
   variable derived from a DALLOCA output that DALLOCA's base alone; the
   offset is existential since normalization merges two offsets of one
   base.  Cited by the keep at 25 and the forwarding pass's site lemma. *)
Theorem dalloca_derived_bp_singleton_at_ssa:
  dalloca_root_isolated P fn da /\ o2_ptr_ok P fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
  all_reachable fn /\
  MEM da (fn_insts fn) /\ da.inst_opcode = DALLOCA /\ inst_output da = SOME rd /\
  w IN pointer_derived_vars fn {rd} ==>
  (?off. bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) w =
         [Ptr (Allocation da.inst_id) off]) /\
  dfg_get_inst_by_id (dfg_build_function fn) da.inst_id = SOME da
Proof
  cheat
QED

(* The window's root is isolated: its derived variables are used only
   inside the window or at the closing SETFMP (inl_restore_confined),
   where phi_clean bars INVOKE and PHI uses; affine_pointer_ops bars ADD
   and SUB of two pointer-derived operands; SSA keeps the roots apart. *)
Theorem window_root_isolated:
  o2_ptr_ok P fn /\ wf_ssa fn /\
  ^(nb ``^phi_window fn opening a mids closing r v``) /\
  inl_restore_confined fn opening a mids closing r ==>
  dalloca_root_isolated P fn (EL a opening.bb_instructions)
Proof
  cheat
QED

(* The keep at 25 cites window_root_isolated for the window's root, whose
   window the kept discipline supplies, then dalloca_derived_bp_singleton_at_ssa
   at each forward site: a copy source derived from that root has one
   dynamic base and ricf_dynamic_source refuses the copy.  The pass
   changes only INVOKE operands and NOPs copies, so later rounds keep the
   derived sets, the DALLOCA and its id. *)
Theorem ricf_o2_restore_discipline:
  ^(restore_carry ``CFP_Simple VP_ReadonlyInvokeArgCopyForwarding`` ``[24]``
      ``?P. EVERY (o2_ptr_ok P) C.ctx_functions``)
Proof
  cheat
QED

(* The carries of the ten passes above that have none, at the pass's function
   transform: a function at the walk's row and shape keeps the discipline.
   C is the pass's input context.  Suppliers: o1_fn_shape_at from
   o1_ctx_shape_at ShapeO2 C; the row from the walk's row family at j; the
   transform's equation and the supply clause from fn_pass_step; the pointer
   row, at each of the 20 positions, from ptr_discipline_of in the walk stage's
   src_inv_of F o2_ptr_ok D C vs, or from the same conjunct of o2_safe_cut. *)
fun transform_keep js hyps result = ``
  MEM j ^js /\ o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row_djmp_inv j fn /\
  (?P. o2_ptr_ok P fn) /\ ^hyps /\ ^(nb ``^o2_restore_discipline fn``) ==>
  ^(nb ``^o2_restore_discipline ^result``)``;

(* SCCP rewrites each instruction at its own position in its own block.
   Supplier: sccp_block_image (sccpWeakSsa), read at one position. *)
Theorem sccp_function_block_positions:
  sccpDefs$sccp_function fn = SOME fn' ==>
  LIST_REL (\b b'.
      b'.bb_label = b.bb_label /\
      LENGTH b'.bb_instructions = LENGTH b.bb_instructions /\
      !k. k < LENGTH b.bb_instructions ==>
        EL k b'.bb_instructions =
          if (df_at sccp_bottom (sccp_df_analyze fn) b.bb_label k).sl_executable
          then sccp_inst
            (df_at sccp_bottom (sccp_df_analyze fn) b.bb_label k).sl_vals
            (EL k b.bb_instructions)
          else EL k b.bb_instructions)
    fn.fn_blocks fn'.fn_blocks
Proof
  strip_tac >> drule sccp_block_image >>
  disch_then (fn th => PURE_REWRITE_TAC [th]) >>
  simp[LIST_REL_EL_EQN, EL_MAP, indexedListsTheory.LENGTH_MAPi, indexedListsTheory.EL_MAPi]
QED

(* What SCCP does to one instruction, as the restore carry reads it. *)
Overload "sccp_window_rewrite"[local] = ``
  \(D:string set) i j. j.inst_outputs = i.inst_outputs /\
    (!v. MEM (Var v) j.inst_operands ==> MEM (Var v) i.inst_operands) /\
    (j.inst_opcode = DALLOCA <=> i.inst_opcode = DALLOCA) /\
    (j.inst_opcode = SETFMP <=> i.inst_opcode = SETFMP) /\
    (i.inst_opcode = SETFMP ==> j = i) /\
    (is_terminator i.inst_opcode ==>
       !dst. MEM dst (extend_window_targets j) ==>
             MEM dst (extend_window_targets i))``

Triviality sccp_restore_targets_subset:
  fn_inst_wf fn /\ MEM i (fn_insts fn) /\ inst_shape_ok_at ShapeO2 i /\
  inst_shape_ok_at ShapeO2 j /\
  j = (if (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label k).sl_executable
       then sccp_inst (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label k).sl_vals i
       else i) /\
  MEM dst (extend_window_targets j) ==>
  MEM dst (extend_window_targets i)
Proof
  metis_tac[inst_shape_ok_at_full_targets, sccp_inst_successor]
QED

Triviality sccp_restore_instruction:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  pre_fmp_syntax_ok fn /\ fn_shape_ok_at ShapeO2 fn /\ MEM i (fn_insts fn) /\
  j = (if (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label k).sl_executable
       then sccp_inst (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label k).sl_vals i
       else i) ==>
  sccp_window_rewrite D i j
Proof
  strip_tac >>
  `inst_wf i /\ inst_shape_ok_at ShapeO2 i` by
    (fs[fn_shape_ok_at_def, EVERY_MEM] >> metis_tac[fn_inst_wf_def, fn_insts_mem_block]) >>
  `inst_shape_ok_at ShapeO2 j` by metis_tac[sccp_image_inst_shape] >>
  drule_all sccp_rewrite_vars >> strip_tac >>
  `i.inst_opcode = SETFMP ==> j = i` by metis_tac[sccp_setfmp_unchanged] >>
  `j.inst_opcode = SETFMP ==> i.inst_opcode = SETFMP` by
    (mp_tac (Q.INST [`inst` |-> `i`, `fn` |-> `fn`, `bb` |-> `bb`, `idx` |-> `k`]
       sccp_rewrite_form) >>
     asm_rewrite_tac[] >> strip_tac >> fs[passSharedDefsTheory.mk_nop_inst_def]) >>
  metis_tac[sccp_restore_targets_subset]
QED

(* SCCP pairs each instruction with the one at its own index and inserts
   none.  Suppliers: sccp_rewrite_vars and sccp_setfmp_unchanged (o2SccpPtr);
   for the targets sccp_inst_successor (sccpWeakSsa) with
   inst_shape_ok_at_full_targets (firstRepeatTargetScope), whose hypothesis
   is a conjunct of fn_shape_ok_at_def. *)
Theorem sccp_function_position_alignment:
  sccpDefs$sccp_function fn = SOME fn' /\
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  pre_fmp_syntax_ok fn /\ fn_shape_ok_at ShapeO2 fn ==>
  position_alignment sccp_window_rewrite (\D i. F) (\l n. n) D fn fn'
Proof
  strip_tac >> simp[position_alignment_def] >> rpt gen_tac >> strip_tac >>
  `t = sccp_transform_block fn b` by
    (mp_tac (Q.SPECL [`l`, `fn`, `b`] lookup_block_sccp_fn_some) >>
     simp[sccp_fn_def]) >>
  `MEM b fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  simp[scfg_sccp_block_image, LENGTH_MAPi, EL_MAPi] >>
  gen_tac >> disch_tac >> rename1 `k < LENGTH b.bb_instructions` >>
  irule (Q.INST [`fn` |-> `fn`, `P` |-> `P`, `bb` |-> `b`, `k` |-> `k`]
    sccp_restore_instruction) >>
  simp[] >> metis_tac[MEM_fn_insts, EL_MEM]
QED

Overload sccp_restore_opcode[local] = ``\i j.
  j.inst_opcode = i.inst_opcode \/
  (j.inst_opcode = JMP /\ i.inst_opcode = JNZ) \/ j.inst_opcode = NOP``

Triviality sccp_restore_block_slots:
  sccp_function fn = SOME g /\ wf_function fn /\ fn_inst_wf fn /\
  position_alignment sccp_window_rewrite (\D i. F) (\l n. n) D fn g /\
  lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t ==>
  LENGTH t.bb_instructions = LENGTH b.bb_instructions /\
  !k. k < LENGTH b.bb_instructions ==>
    sccp_window_rewrite D (EL k b.bb_instructions) (EL k t.bb_instructions) /\
    sccp_restore_opcode (EL k b.bb_instructions) (EL k t.bb_instructions)
Proof
  strip_tac >>
  `t = sccp_transform_block fn b` by
    (mp_tac (Q.SPECL [`l`, `fn`, `b`] lookup_block_sccp_fn_some) >>
     simp[sccp_fn_def]) >>
  qpat_assum `position_alignment _ _ _ _ _ _`
    (qspecl_then [`l`, `b`, `t`] mp_tac o REWRITE_RULE [position_alignment_def]) >>
  impl_tac >- ASM_REWRITE_TAC[] >> BETA_TAC >> strip_tac >>
  simp[scfg_sccp_block_image, LENGTH_MAPi, EL_MAPi] >>
  gen_tac >> disch_tac >> rename1 `k < LENGTH b.bb_instructions` >>
  `MEM (EL k b.bb_instructions) (fn_insts fn)` by metis_tac[lookup_block_MEM, MEM_fn_insts, EL_MEM] >>
  mp_tac (Q.INST [`inst` |-> `EL k b.bb_instructions`, `fn` |-> `fn`, `bb` |-> `b`, `idx` |-> `k`]
    sccp_rewrite_form) >>
  asm_rewrite_tac[] >> strip_tac >> fs[passSharedDefsTheory.mk_nop_inst_def]
QED

Triviality dse_restore_round_slot:
  MEM sp [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient] /\
  (i.inst_id IN ids ==> i.inst_outputs = []) ==>
  sccp_window_rewrite D i (dse_inst ids sp i) /\
  (dse_inst ids sp i = i \/ (dse_inst ids sp i).inst_opcode = NOP)
Proof
  strip_tac >>
  Cases_on `i.inst_id IN ids /\ is_memory_def_opcode sp i.inst_opcode` >-
    (`~is_terminator i.inst_opcode` by metis_tac[memory_def_opcode_not_terminator] >>
     `dse_inst ids sp i = mk_nop_inst i` by asm_rewrite_tac[dse_inst_def] >>
     `i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP` by
       (conj_tac >> strip_tac >>
        `dse_inst ids sp i = i` by
          (irule dse_fmp_retained >> fs[MEM]) >>
        qpat_assum `dse_inst ids sp i = mk_nop_inst i` (fn th =>
          pop_assum (mp_tac o Q.AP_TERM `\j. j.inst_opcode` o REWRITE_RULE [th])) >>
        simp[mk_nop_inst_def]) >>
     simp[mk_nop_inst_def]) >>
  simp[dse_inst_def]
QED

val dse_restore_alignment = ``\D fn g.
  wf_function g /\ fn_labels g = fn_labels fn /\
  (!l b t. lookup_block l fn.fn_blocks = SOME b /\
           lookup_block l g.fn_blocks = SOME t ==>
    LENGTH t.bb_instructions = LENGTH b.bb_instructions /\
    !k. k < LENGTH b.bb_instructions ==>
      sccp_window_rewrite D (EL k b.bb_instructions) (EL k t.bb_instructions) /\
      (EL k t.bb_instructions = EL k b.bb_instructions \/
       (EL k t.bb_instructions).inst_opcode = NOP))``;

Triviality dse_restore_block_slots:
  wf_function fn /\ fn_inst_wf fn /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn) /\
  MEM sp [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient] ==>
  ^dse_restore_alignment D fn (dse_ref_function_space sp fn)
Proof
  BETA_TAC >> strip_tac >>
  match_mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn`, `space` |-> `sp`,
    `property` |-> `^dse_restore_alignment D fn`] dse_ref_function_space_induct)) >>
  asm_rewrite_tac[] >>
  conj_tac >- (rpt strip_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >>
  `fn_labels (dse_single_pass ids sp f) = fn_labels f` by
    (qpat_x_assum `fn_labels f = fn_labels fn` kall_tac >>
     simp[dse_single_pass_def, function_map_transform_def, fn_labels_def,
          MAP_MAP_o, combinTheory.o_DEF, block_map_transform_label]) >>
  asm_simp_tac bool_ss [dse_single_pass_preserves_wf] >>
  simp[lookup_block_dse_single_pass, CaseEq "option"] >>
  rpt gen_tac >> strip_tac >>
  rename1 `lookup_block l f.fn_blocks = SOME mid` >>
  qpat_x_assum `_ = block_map_transform _ mid` SUBST_ALL_TAC >>
  `LENGTH mid.bb_instructions = LENGTH b.bb_instructions` by metis_tac[] >>
  conj_tac >- simp[block_map_transform_def] >>
  qx_gen_tac `k` >> strip_tac >>
  `k < LENGTH mid.bb_instructions` by metis_tac[] >>
  `EL k (block_map_transform (dse_inst ids sp) mid).bb_instructions =
   dse_inst ids sp (EL k mid.bb_instructions)` by simp[block_map_transform_def, EL_MAP] >>
  asm_rewrite_tac[] >>
  `sccp_window_rewrite {} (EL k b.bb_instructions) (EL k mid.bb_instructions)` by
    metis_tac[] >>
  `EL k mid.bb_instructions = EL k b.bb_instructions \/
   (EL k mid.bb_instructions).inst_opcode = NOP` by metis_tac[] >>
  pop_assum strip_assume_tac
  >- (`MEM (EL k mid.bb_instructions) (fn_insts f)` by
        metis_tac[lookup_block_MEM, MEM_fn_insts, EL_MEM] >>
      qpat_assum `EL k mid.bb_instructions = EL k b.bb_instructions` (SUBST1_TAC o SYM) >>
      match_mp_tac (BETA_RULE dse_restore_round_slot) >> asm_rewrite_tac[] >> metis_tac[]) >>
  `dse_inst ids sp (EL k mid.bb_instructions) = EL k mid.bb_instructions` by
    (Cases_on `sp` >> simp[dse_inst_def, is_memory_def_opcode_def,
      venomEffectsTheory.write_effects_def, venomEffectsTheory.empty_effects_def]) >>
  asm_rewrite_tac[] >> BETA_TAC >> fs[]
QED

Triviality dse_function_position_alignment:
  ^dse_restore_alignment D fn g ==>
  position_alignment sccp_window_rewrite (\D i. F) (\l n. n) D fn g /\
  position_alignment (\D i j. sccp_window_rewrite D i j /\ (j = i \/ j.inst_opcode = NOP))
    (\D i. F) (\l n. n) D fn g
Proof
  BETA_TAC >> simp[position_alignment_def] >> metis_tac[]
QED

Triviality sccp_restore_clean:
  sccp_window_rewrite D i j /\ sccp_restore_opcode i j /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} /\
  ^(nb ``^phi_clean fn v i``) ==> ^(nb ``^phi_clean g v j``)
Proof
  BETA_TAC >> strip_tac >> fs[MEM, SUBSET_DEF] >> metis_tac[]
QED

val restore_slot_carry = nb ``\fn g v (i:instruction) (j:instruction).
  (i.inst_opcode = DALLOCA ==> j.inst_opcode = DALLOCA /\ j.inst_outputs = i.inst_outputs) /\
  (i.inst_opcode = SETFMP ==> j = i) /\
  (^phi_clean fn v i ==> ^phi_clean g v j) /\
  (MEM j.inst_opcode [JMP; JNZ; DJMP] ==>
    MEM i.inst_opcode [JMP; JNZ; DJMP] /\
    !lbl. MEM lbl (extend_window_targets j) ==> MEM lbl (extend_window_targets i))``;

Triviality restore_geometry_in_place:
  ^(nb ``^phi_window fn oa a om oc r v``) /\
  g.fn_blocks = MAP B fn.fn_blocks /\ HD g.fn_blocks = B (HD fn.fn_blocks) /\
  HD fn.fn_blocks IN set fn.fn_blocks /\
  (!b d. MEM b fn.fn_blocks /\ MEM d fn.fn_blocks ==> (B b = B d <=> b = d)) /\
  (!b. MEM b fn.fn_blocks ==> (B b).bb_label = b.bb_label /\
        LENGTH (B b).bb_instructions = LENGTH b.bb_instructions) /\
  (!b k. MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions ==>
    ^(nb ``^restore_slot_carry fn g v (EL (k:num) b.bb_instructions)
      (EL k ((B:basic_block -> basic_block) b).bb_instructions)``)) ==>
  ^(nb ``^phi_window g ((B:basic_block -> basic_block) oa) a (MAP B om) (B oc) r v``)
Proof
  strip_tac >>
  `!d. MEM d fn.fn_blocks ==> (MEM (B d) (MAP B om) <=> MEM d om)` by
    (fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `!d k. MEM d fn.fn_blocks ==>
     (^(nb ``^phi_region oa a om oc r d (k:num)``) <=>
      ^(nb ``^phi_region ((B:basic_block -> basic_block) oa) a (MAP B om) (B oc) r (B d) k``))` by
    (rpt strip_tac >> irule makeSsaRestoreCarryScratchTheory.restore_window_region_at_rank >>
     simp[] >> metis_tac[]) >>
  `!b k. ^(nb ``^phi_region ((B:basic_block -> basic_block) oa) a (MAP B om) (B oc) r b (k:num)``) ==>
     MEM b g.fn_blocks` by (rw[] >> fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `MAP (\b. b.bb_label) (MAP B om) = MAP (\b. b.bb_label) om` by
    (simp[MAP_MAP_o, MAP_EQ_f] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `(B oa = B oc <=> oa = oc) /\ ~MEM (B oa) (MAP B om) /\ ~MEM (B oc) (MAP B om)` by metis_tac[] >>
  `LENGTH (B oa).bb_instructions = LENGTH oa.bb_instructions /\
   LENGTH (B oc).bb_instructions = LENGTH oc.bb_instructions /\ (B oc).bb_label = oc.bb_label` by metis_tac[] >>
  `(EL a (B oa).bb_instructions).inst_opcode = DALLOCA /\
   (EL a (B oa).bb_instructions).inst_outputs = [v] /\
   EL r (B oc).bb_instructions = EL r oc.bb_instructions` by (RULE_ASSUM_TAC BETA_RULE >> metis_tac[]) >>
  asm_rewrite_tac[EVERY_MAP] >> BETA_TAC >> simp[EVERY_MEM] >>
  rpt conj_tac
  >- (simp[MEM_MAP] >> qexists_tac `oa` >> simp[])
  >- (simp[MEM_MAP] >> qexists_tac `oc` >> simp[])
  >- (gen_tac >> disch_tac >> rename1 `MEM d om` >> simp[MEM_MAP] >> qexists_tac `d` >> fs[EVERY_MEM])
  >- (rpt gen_tac >> strip_tac >> rename1 `k < LENGTH b.bb_instructions` >>
      `?d. b = B d /\ MEM d fn.fn_blocks` by metis_tac[MEM_MAP] >>
      pop_assum strip_assume_tac >> qpat_x_assum `b = B d` SUBST_ALL_TAC >>
      `k < LENGTH d.bb_instructions` by metis_tac[] >>
      `^(nb ``^phi_clean fn v (EL (k:num) d.bb_instructions)``)` by
        (qpat_assum `!b j. _ ==> ~MEM v (EL j b.bb_instructions).inst_outputs /\ _`
           (qspecl_then [`d`, `k`] mp_tac) >>
         impl_tac >- (rpt conj_tac >> metis_tac[]) >> DISCH_THEN ACCEPT_TAC) >>
      qpat_assum `!b j. _ ==> ((EL j b.bb_instructions).inst_opcode = DALLOCA ==> _) /\ _`
        (qspecl_then [`d`,`k`] mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (mp_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (strip_assume_tac o SIMP_RULE list_ss [MEM]) >> asm_rewrite_tac[])
  >- (rpt gen_tac >> strip_tac >> rename1 `k < LENGTH b.bb_instructions` >>
      `?d. b = B d /\ MEM d fn.fn_blocks` by metis_tac[MEM_MAP] >>
      pop_assum strip_assume_tac >> qpat_x_assum `b = B d` SUBST_ALL_TAC >>
      `k < LENGTH d.bb_instructions` by metis_tac[] >>
      qpat_assum `!b j. _ ==> ((EL j b.bb_instructions).inst_opcode = DALLOCA ==> _) /\ _`
        (qspecl_then [`d`,`k`] (assume_tac o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
          C MATCH_MP (CONJ (ASSUME ``MEM d fn.fn_blocks``)
                           (ASSUME ``k < LENGTH d.bb_instructions``)))) >>
      `~MEM (EL k d.bb_instructions).inst_opcode [JMP; JNZ; DJMP]` by
        (qpat_assum `!b j. _ ==> ~MEM _ [JMP; JNZ; DJMP]`
           (qspecl_then [`d`,`k`] mp_tac) >>
         impl_tac >- (rpt conj_tac >> metis_tac[]) >> simp[]) >>
      qpat_x_assum `MEM (EL k (B d).bb_instructions).inst_opcode _ ==> _` mp_tac >>
      qpat_x_assum `~MEM (EL k d.bb_instructions).inst_opcode _` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> simp[MEM] >> metis_tac[]) >>
  strip_tac >> conj_tac
  >- (fs[EVERY_MEM, MEM_MAP, MEM] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `k < LENGTH b.bb_instructions` >>
  `?d. b = B d /\ MEM d fn.fn_blocks` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >> qpat_x_assum `b = B d` SUBST_ALL_TAC >>
  `k < LENGTH d.bb_instructions` by metis_tac[] >>
  `MEM (EL k d.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
   MEM lbl (extend_window_targets (EL k d.bb_instructions))` by
    (qpat_assum `!b j. _ ==> ((EL j b.bb_instructions).inst_opcode = DALLOCA ==> _) /\ _`
       (qspecl_then [`d`,`k`] (mp_tac o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
         C MATCH_MP (CONJ (ASSUME ``MEM d fn.fn_blocks``)
                          (ASSUME ``k < LENGTH d.bb_instructions``)))) >>
     impl_tac >- simp[MEM] >> metis_tac[]) >>
  qpat_assum `oa <> oc ==> ~MEM (HD fn.fn_blocks) _ /\ _`
    (qspecl_then [`d`,`k`,`lbl`] mp_tac o CONJUNCT2 o
     C MATCH_MP (ASSUME ``(oa:basic_block) <> oc``)) >>
  qpat_assum `!d k. MEM d fn.fn_blocks ==> (_ <=> _)`
    (qspecl_then [`d`,`k`] mp_tac) >>
  asm_rewrite_tac[] >> simp[]
QED

Triviality sccp_restore_geometry:
  ^(nb ``^phi_window fn oa a om oc r v``) /\
  g.fn_blocks = MAP B fn.fn_blocks /\ HD g.fn_blocks = B (HD fn.fn_blocks) /\
  HD fn.fn_blocks IN set fn.fn_blocks /\
  (!b d. MEM b fn.fn_blocks /\ MEM d fn.fn_blocks ==> (B b = B d <=> b = d)) /\
  (!b. MEM b fn.fn_blocks ==> (B b).bb_label = b.bb_label /\
        LENGTH (B b).bb_instructions = LENGTH b.bb_instructions) /\
  (!b k. MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions ==>
    sccp_window_rewrite D (EL k b.bb_instructions) (EL k (B b).bb_instructions) /\
    sccp_restore_opcode (EL k b.bb_instructions) (EL k (B b).bb_instructions)) /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} ==>
  ^(nb ``^phi_window g ((B:basic_block -> basic_block) oa) a (MAP B om) (B oc) r v``)
Proof
  strip_tac >> mp_tac restore_geometry_in_place >>
  impl_tac >-
    (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >>
     rpt gen_tac >> strip_tac >> rename1 `k < LENGTH b.bb_instructions` >>
     qpat_assum `!b k. _ ==> sccp_window_rewrite _ _ _ /\ _`
       (qspecl_then [`b`,`k`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (CONJUNCTS_THEN2 (strip_assume_tac o BETA_RULE)
                                (assume_tac o BETA_RULE)) >>
     rpt conj_tac
     >- metis_tac[]
     >- metis_tac[]
     >- (mp_tac (Q.INST [`i` |-> `EL k b.bb_instructions`,
           `j` |-> `EL k ((B:basic_block -> basic_block) b).bb_instructions`]
           sccp_restore_clean) >> asm_rewrite_tac[]) >>
     disch_tac >>
     `MEM (EL k b.bb_instructions).inst_opcode [JMP; JNZ; DJMP]` by
       (qpat_assum `sccp_restore_opcode _ _` (mp_tac o BETA_RULE) >>
        qpat_assum `MEM (EL k (B b).bb_instructions).inst_opcode _` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> simp[MEM] >> rpt strip_tac >> gvs[]) >>
     asm_rewrite_tac[] >>
     qpat_assum `is_terminator _ ==> !dst. _` mp_tac >>
     impl_tac >-
       (qpat_assum `MEM (EL k b.bb_instructions).inst_opcode _` mp_tac >>
        simp[MEM] >> rpt strip_tac >> gvs[is_terminator_def]) >>
     DISCH_THEN ACCEPT_TAC) >>
  DISCH_THEN ACCEPT_TAC
QED

Triviality sccp_restore_confined:
  wf_function fn /\ wf_function g /\ ^(nb ``^phi_window fn oa a om oc r v``) /\
  inl_restore_confined fn oa a om oc r /\
  g.fn_blocks = MAP B fn.fn_blocks /\
  (!b d. MEM b fn.fn_blocks /\ MEM d fn.fn_blocks ==> (B b = B d <=> b = d)) /\
  (!b. MEM b fn.fn_blocks ==> LENGTH (B b).bb_instructions = LENGTH b.bb_instructions) /\
  (!b k. MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions ==>
    sccp_window_rewrite D (EL k b.bb_instructions) (EL k (B b).bb_instructions)) /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} ==>
  inl_restore_confined g (B oa) a (MAP B om) (B oc) r
Proof
  strip_tac >> PURE_REWRITE_TAC[inl_restore_confined_at_positions] >> qexists_tac `v` >>
  conj_tac
  >- (`sccp_window_rewrite D (EL a oa.bb_instructions) (EL a (B oa).bb_instructions)` by metis_tac[] >>
      RULE_ASSUM_TAC BETA_RULE >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `?d. b = B d /\ MEM d fn.fn_blocks` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >> qpat_x_assum `b = B d` SUBST_ALL_TAC >>
  `k < LENGTH d.bb_instructions` by metis_tac[] >>
  `w IN pointer_derived_vars fn {v}` by metis_tac[SUBSET_DEF] >>
  `MEM (Var w) (EL k d.bb_instructions).inst_operands` by
    (qpat_assum `!b k. MEM b fn.fn_blocks /\ _ ==> sccp_window_rewrite _ _ _`
       (qspecl_then [`d`,`k`] mp_tac) >> asm_rewrite_tac[] >> BETA_TAC >> metis_tac[]) >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_confined_reader_position >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac) >- simp[] >>
  DISJ2_TAC >>
  irule (DISCH_ALL (snd (EQ_IMP_RULE (UNDISCH (Q.INST [`fn` |-> `g`]
    makeSsaRestoreCarryScratchTheory.restore_interior_position))))) >>
  `inl_restore_inside oa a om oc r d k <=>
   inl_restore_inside (B oa) a (MAP B om) (B oc) r (B d) k` by
    (irule o2RestoreInterfaceScratchTheory.restore_inside_at_rank >>
     simp[MEM_MAP] >> fs[EVERY_MEM] >> rpt conj_tac >> metis_tac[]) >>
  simp[EVERY_MAP, EVERY_MEM] >> conj_tac
  >- (qexists_tac `g` >> simp[MEM_MAP] >> fs[EVERY_MEM] >> rpt conj_tac
      >- (gen_tac >> disch_tac >> rename1 `MEM x om` >> qexists_tac `x` >> simp[])
      >- (qexists_tac `oc` >> simp[]) >>
      qexists_tac `oa` >> simp[]) >>
  metis_tac[]
QED

Triviality sccp_restore_redefined:
  wf_function fn /\ wf_function g /\ fn_inst_wf fn /\ fn_labels g = fn_labels fn /\
  sccp_function fn = SOME g /\
  position_alignment sccp_window_rewrite (\D i. F) (\l n. n) D fn g /\
  MEM oc fn.fn_blocks /\ r < LENGTH oc.bb_instructions /\
  (EL r oc.bb_instructions).inst_opcode = SETFMP /\ tc.bb_label = oc.bb_label /\
  inl_restore_redefined_before_use fn oc r (pointer_derived_vars fn {v}) /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} ==>
  inl_restore_redefined_before_use g tc r (pointer_derived_vars g {v})
Proof
  strip_tac >> PURE_REWRITE_TAC[inl_restore_redefined_before_use_at_positions] >>
  rpt gen_tac >> strip_tac >>
  `w IN pointer_derived_vars fn {v}` by metis_tac[SUBSET_DEF] >>
  `?old. lookup_block lbl fn.fn_blocks = SOME old` by
    metis_tac[fn_labels_def, lookup_block_labels_agree, optionTheory.IS_SOME_EXISTS] >>
  pop_assum strip_assume_tac >>
  `k < LENGTH old.bb_instructions /\ sccp_window_rewrite D (EL k old.bb_instructions) (EL k b.bb_instructions)` by
    (mp_tac (Q.INST [`l` |-> `lbl`, `b` |-> `old`, `t` |-> `b`] sccp_restore_block_slots) >>
     impl_tac >- ASM_REWRITE_TAC[] >> metis_tac[]) >>
  mp_tac (Q.INST [`T1` |-> `\i j. !dst. MEM dst (extend_window_targets j) ==> MEM dst (extend_window_targets i)`,
    `rewrite` |-> `sccp_window_rewrite`, `inserted` |-> `\(D:string set) (i:instruction). F`,
    `cursor` |-> `\(l:string) (n:num). n`, `closing` |-> `oc`, `r'` |-> `r`, `v` |-> `w`]
    makeSsaRestoreCarryScratchTheory.position_alignment_path_premises_targets) >>
  BETA_TAC >> impl_tac >-
    (asm_rewrite_tac[] >> conj_tac
     >- (rpt gen_tac >> strip_tac >> drule_all sccp_restore_block_slots >> simp[]) >>
     simp[]) >>
  strip_tac >>
  `RTC (inl_restore_unwritten_edge g w) (oc.bb_label,SUC r) (lbl,k)` by
    (qpat_assum `tc.bb_label = oc.bb_label` (fn th =>
       qpat_assum `RTC _ (tc.bb_label,_) _` (ACCEPT_TAC o PURE_REWRITE_RULE [th]))) >>
  `RTC (inl_restore_unwritten_edge fn w) (oc.bb_label,SUC r) (lbl,k)` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `g`, `v` |-> `w`, `n` |-> `w`,
      `c` |-> `oc.bb_label`, `h` |-> `lbl`, `source` |-> `old`, `target` |-> `b`,
      `j` |-> `k`, `j'` |-> `k`, `r` |-> `r`, `r'` |-> `r`,
      `cursor` |-> `\(l:string) (n:num). n`]
      makeSsaRestoreCarryScratchTheory.restore_unwritten_path_pullback_targets) >>
     BETA_TAC >> fs[]) >>
  qpat_assum `inl_restore_redefined_before_use fn oc r _`
    (qspecl_then [`w`,`lbl`,`k`,`old`] mp_tac o REWRITE_RULE [inl_restore_redefined_before_use_at_positions]) >>
  ASM_REWRITE_TAC[] >> RULE_ASSUM_TAC BETA_RULE >> metis_tac[]
QED

Triviality dse_restore_redefined:
  wf_function fn /\ ^dse_restore_alignment ({}:string set) fn g /\
  MEM oc fn.fn_blocks /\ r < LENGTH oc.bb_instructions /\
  (EL r oc.bb_instructions).inst_opcode = SETFMP /\ tc.bb_label = oc.bb_label /\
  inl_restore_redefined_before_use fn oc r (pointer_derived_vars fn {v}) /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} ==>
  inl_restore_redefined_before_use g tc r (pointer_derived_vars g {v})
Proof
  BETA_TAC >> strip_tac >>
  `position_alignment sccp_window_rewrite (\D i. F) (\l n. n) {} fn g` by
    (mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn`, `g` |-> `g`, `D` |-> `{}:string set`]
      dse_function_position_alignment)) >> asm_rewrite_tac[] >> metis_tac[]) >>
  PURE_REWRITE_TAC[inl_restore_redefined_before_use_at_positions] >>
  rpt gen_tac >> strip_tac >>
  `?old. lookup_block lbl fn.fn_blocks = SOME old` by
    metis_tac[fn_labels_def, lookup_block_labels_agree, optionTheory.IS_SOME_EXISTS] >>
  pop_assum strip_assume_tac >>
  `k < LENGTH old.bb_instructions /\ sccp_window_rewrite {} (EL k old.bb_instructions) (EL k b.bb_instructions)` by
    (qpat_assum `!l b t. _ ==> LENGTH _ = LENGTH _ /\ _`
      (qspecl_then [`lbl`,`old`,`b`] mp_tac) >> asm_rewrite_tac[] >> metis_tac[]) >>
  mp_tac (Q.INST [`T1` |-> `\i j. !dst. MEM dst (extend_window_targets j) ==> MEM dst (extend_window_targets i)`,
    `rewrite` |-> `sccp_window_rewrite`, `inserted` |-> `\(D:string set) (i:instruction). F`,
    `cursor` |-> `\(l:string) (n:num). n`, `closing` |-> `oc`, `r'` |-> `r`,
    `D` |-> `{}:string set`, `v` |-> `w`]
    makeSsaRestoreCarryScratchTheory.position_alignment_path_premises_targets) >>
  BETA_TAC >> impl_tac >-
    (asm_rewrite_tac[] >> conj_tac >- metis_tac[] >> simp[]) >>
  strip_tac >>
  qpat_assum `tc.bb_label = oc.bb_label` (fn th =>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  sg `RTC (inl_restore_unwritten_edge fn w) (oc.bb_label,SUC r) (lbl,k)`
  >- (mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `g`, `v` |-> `w`, `n` |-> `w`,
      `c` |-> `oc.bb_label`, `h` |-> `lbl`, `source` |-> `old`, `target` |-> `b`,
      `j` |-> `k`, `j'` |-> `k`, `r` |-> `r`, `r'` |-> `r`,
      `cursor` |-> `\(l:string) (n:num). n`]
      makeSsaRestoreCarryScratchTheory.restore_unwritten_path_pullback_targets) >>
      BETA_TAC >> fs[]) >>
  qpat_assum `inl_restore_redefined_before_use fn oc r _`
    (qspecl_then [`w`,`lbl`,`k`,`old`] mp_tac o REWRITE_RULE [inl_restore_redefined_before_use_at_positions]) >>
  ASM_REWRITE_TAC[] >> RULE_ASSUM_TAC BETA_RULE >> metis_tac[SUBSET_DEF]
QED

(* SCCP at positions 6, 12 and 20.  ptr_defs_ok is no second hypothesis: the
   row's wf_ssa (R8) gives it by ssa_form_implies_ptr_defs_ok (o2SccpPtr).
   The closing SETFMP is kept at the same cursor by
   sccp_function_position_alignment, using sccp_setfmp_unchanged. *)
Theorem sccp_function_o2_restore_discipline:
  ^(transform_keep ``[5; 11; 19]`` ``sccpDefs$sccp_function fn = SOME fn'``
      ``fn':ir_function``)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn` by fs[o1_fn_shape_at_def] >>
  `wf_ssa fn /\ pre_fmp_syntax_ok fn` by
    (qpat_assum `MEM j [5; 11; 19]` mp_tac >> simp[MEM] >> strip_tac >>
     gvs[o2_fn_row_djmp_inv_def, o2_fn_row_def, MEM]) >>
  `ptr_defs_ok P fn` by metis_tac[wf_ssa_def, ssa_form_implies_ptr_defs_ok] >>
  `wf_function fn' /\ fn_labels fn' = fn_labels fn` by metis_tac[scfg_sccp_wf, scfg_sccp_labels] >>
  `position_alignment sccp_window_rewrite (\D i. F) (\l n. n) {} fn fn'` by
    metis_tac[sccp_function_position_alignment] >>
  qabbrev_tac `B = \b. THE (lookup_block b.bb_label fn'.fn_blocks)` >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  `!b. MEM b fn.fn_blocks ==>
     LENGTH (B b).bb_instructions = LENGTH b.bb_instructions /\
     !k. k < LENGTH b.bb_instructions ==>
       sccp_window_rewrite {} (EL k b.bb_instructions) (EL k (B b).bb_instructions) /\
       sccp_restore_opcode (EL k b.bb_instructions) (EL k (B b).bb_instructions)` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `fn'`, `l` |-> `b.bb_label`,
       `t` |-> `(B:basic_block -> basic_block) b`, `D` |-> `{}:string set`] sccp_restore_block_slots) >>
     impl_tac >- (rpt conj_tac >> metis_tac[wf_lookup_block]) >> DISCH_THEN ACCEPT_TAC) >>
  `?oc. closing = B oc /\ MEM oc fn.fn_blocks` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >> qpat_x_assum `closing = B oc` SUBST_ALL_TAC >>
  `r < LENGTH oc.bb_instructions` by metis_tac[] >>
  `sccp_window_rewrite {} (EL r oc.bb_instructions) (EL r (B oc).bb_instructions)` by metis_tac[] >>
  `(EL r oc.bb_instructions).inst_opcode = SETFMP` by (RULE_ASSUM_TAC BETA_RULE >> metis_tac[]) >>
  qpat_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`oc`,`r`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >>
  disch_then (Q.X_CHOOSE_THEN `oa` (Q.X_CHOOSE_THEN `a` (Q.X_CHOOSE_THEN `om`
    (Q.X_CHOOSE_THEN `v` (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac th))))) >>
  `pointer_derived_vars fn' {v} SUBSET pointer_derived_vars fn {v}` by
    metis_tac[sccp_derived_subset, FINITE_INSERT, FINITE_EMPTY] >>
  `MEM (HD fn.fn_blocks) fn.fn_blocks` by
    (qpat_assum `MEM oc fn.fn_blocks` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `fn.fn_blocks` >> simp[]) >>
  `!b. MEM b fn.fn_blocks ==>
     (B b).bb_label = b.bb_label /\ LENGTH (B b).bb_instructions = LENGTH b.bb_instructions` by
    (rpt gen_tac >> strip_tac >> conj_tac >> metis_tac[]) >>
  qexistsl_tac [`(B:basic_block -> basic_block) oa`,`a`,`MAP B om`,`v`] >>
  conj_tac
  >- (mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `fn'`, `oa` |-> `oa`, `oc` |-> `oc`,
        `B` |-> `B:basic_block -> basic_block`, `a` |-> `a`, `om` |-> `om`,
        `r` |-> `r`, `v` |-> `v`, `D` |-> `{}:string set`] sccp_restore_geometry) >>
      impl_tac >- (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> metis_tac[]) >>
      DISCH_THEN ACCEPT_TAC) >>
  conj_tac
  >- (mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `fn'`, `oa` |-> `oa`, `oc` |-> `oc`,
        `B` |-> `B:basic_block -> basic_block`, `a` |-> `a`, `om` |-> `om`,
        `r` |-> `r`, `v` |-> `v`, `D` |-> `{}:string set`] sccp_restore_confined) >>
      impl_tac >- (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> metis_tac[]) >>
      DISCH_THEN ACCEPT_TAC) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `fn'`, `oc` |-> `oc`,
    `tc` |-> `(B:basic_block -> basic_block) oc`, `r` |-> `r`,
    `v` |-> `v`, `D` |-> `{}:string set`] sccp_restore_redefined) >>
  impl_tac >- (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> metis_tac[]) >>
  DISCH_THEN ACCEPT_TAC
QED

Triviality dse_restore_function:
  wf_function fn /\ ^dse_restore_alignment ({}:string set) fn g /\
  ^(nb ``^o2_restore_discipline fn``) ==> ^(nb ``^o2_restore_discipline g``)
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `B = \b. THE (lookup_block b.bb_label g.fn_blocks)` >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  `!b. MEM b fn.fn_blocks ==> LENGTH (B b).bb_instructions = LENGTH b.bb_instructions /\
     !k. k < LENGTH b.bb_instructions ==>
       sccp_window_rewrite {} (EL k b.bb_instructions) (EL k (B b).bb_instructions) /\
       sccp_restore_opcode (EL k b.bb_instructions) (EL k (B b).bb_instructions)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!l b t. _ ==> LENGTH _ = LENGTH _ /\ _`
       (qspecl_then [`b.bb_label`,`b`,`(B:basic_block -> basic_block) b`] mp_tac) >>
     impl_tac >- metis_tac[wf_lookup_block] >> BETA_TAC >> metis_tac[]) >>
  `?oc. closing = B oc /\ MEM oc fn.fn_blocks` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >> qpat_x_assum `closing = B oc` SUBST_ALL_TAC >>
  `r < LENGTH oc.bb_instructions` by metis_tac[] >>
  `sccp_window_rewrite {} (EL r oc.bb_instructions) (EL r (B oc).bb_instructions)` by metis_tac[] >>
  `(EL r oc.bb_instructions).inst_opcode = SETFMP` by
    (RULE_ASSUM_TAC BETA_RULE >> metis_tac[]) >>
  qpat_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`oc`,`r`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (Q.X_CHOOSE_THEN `oa` (Q.X_CHOOSE_THEN `a` (Q.X_CHOOSE_THEN `om`
    (Q.X_CHOOSE_THEN `v` (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac th))))) >>
  `pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v}` by
    (mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn`, `g` |-> `g`,
       `D` |-> `pointer_derived_vars fn {v}`] dse_function_position_alignment)) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     mp_tac (INST [mk_var ("pairing", ``:string -> num -> num``) |-> ``\(l:string) (n:num). n``]
       (Q.INST [`fn` |-> `fn`,`g` |-> `g`,`roots` |-> `{v}`,
       `D` |-> `pointer_derived_vars fn {v}`,
       `inserted` |-> `\(D:string set) (i:instruction). F`,
       `rewrite` |-> `\D i j. sccp_window_rewrite D i j /\ (j = i \/ j.inst_opcode = NOP)`]
       position_alignment_pointer_subset)) >>
     BETA_TAC >> impl_tac >-
       (asm_rewrite_tac[FINITE_INSERT, FINITE_EMPTY] >>
        MAP_EVERY qx_gen_tac [`i`,`j`,`w`] >> strip_tac
        >- (qpat_x_assum `j = i` SUBST_ALL_TAC >> asm_rewrite_tac[SUBSET_REFL] >>
            qexists_tac `w` >> asm_rewrite_tac[]) >>
        qpat_x_assum `is_pointer_preserving_op j.inst_opcode` mp_tac >>
        asm_rewrite_tac[] >> simp[is_pointer_preserving_op_def]) >>
     DISCH_THEN ACCEPT_TAC) >>
  `MEM (HD fn.fn_blocks) fn.fn_blocks` by
    (qpat_assum `MEM oc fn.fn_blocks` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `fn.fn_blocks` >> simp[]) >>
  `!b. MEM b fn.fn_blocks ==> (B b).bb_label = b.bb_label /\ LENGTH (B b).bb_instructions = LENGTH b.bb_instructions` by
    (rpt strip_tac >> metis_tac[]) >>
  qexistsl_tac [`(B:basic_block -> basic_block) oa`,`a`,`MAP B om`,`v`] >>
  conj_tac
  >- (mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `g`, `oa` |-> `oa`, `oc` |-> `oc`,
        `B` |-> `B:basic_block -> basic_block`, `a` |-> `a`, `om` |-> `om`,
        `r` |-> `r`, `v` |-> `v`, `D` |-> `{}:string set`] sccp_restore_geometry) >>
      impl_tac >- (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> metis_tac[]) >>
      DISCH_THEN ACCEPT_TAC) >>
  conj_tac
  >- (mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `g`, `oa` |-> `oa`, `oc` |-> `oc`,
        `B` |-> `B:basic_block -> basic_block`, `a` |-> `a`, `om` |-> `om`,
        `r` |-> `r`, `v` |-> `v`, `D` |-> `{}:string set`] sccp_restore_confined) >>
      impl_tac >- (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> metis_tac[]) >>
      DISCH_THEN ACCEPT_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn`, `g` |-> `g`, `oc` |-> `oc`,
    `tc` |-> `(B:basic_block -> basic_block) oc`, `r` |-> `r`, `v` |-> `v`] dse_restore_redefined)) >>
  impl_tac >- (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> metis_tac[]) >>
  DISCH_THEN ACCEPT_TAC
QED

(* The dead stores at positions 29, 30 and 31, any space: a removed store
   becomes a NOP in place, no index moves; nothing is deleted. *)
Theorem dse_o2_restore_discipline:
  ^(restore_carry ``CFP_DeadStoreElimination sp`` ``[28; 29; 30]`` ``T``)
Proof
  strip_tac >>
  qpat_x_assum `ctx_pass_stage _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o REWRITE_RULE [ctx_pass_stage_def, LIST_REL_EL_EQN]) >>
  ONCE_REWRITE_TAC[EVERY_EL] >> BETA_TAC >> qx_gen_tac `k` >> strip_tac >>
  `k < LENGTH C.ctx_functions` by decide_tac >>
  qpat_assum `!n. n < _ ==> ?observed s out. _` (qspec_then `k` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qabbrev_tac `fn = EL k C.ctx_functions` >>
  `MEM fn C.ctx_functions` by simp[Abbr `fn`, EL_MEM] >>
  `wf_function fn /\ fn_inst_wf fn /\ o2_fn_row j fn` by
    metis_tac[o1_ctx_shape_at_def, o1_fn_shape_at_def, o2_fn_row_djmp_inv_def, EVERY_MEM] >>
  `27 <= j /\ j <= 30` by
    (qpat_x_assum `MEM j [28; 29; 30]` mp_tac >> simp[MEM] >> decide_tac) >>
  `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn)` by
    (qpat_x_assum `o2_fn_row j fn` mp_tac >>
     asm_simp_tac bool_ss [o2_fn_row_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `MEM sp [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient] /\
   out.fpo_function = dse_ref_function_space sp fn` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     Cases_on `configured_fn_pass_wf (CFP_DeadStoreElimination sp)` >>
     asm_simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_dead_store] >>
     strip_tac >> gvs[fn_pass_output_def, configured_fn_pass_wf_def]) >>
  `^(nb ``^o2_restore_discipline fn``)` by
    (qpat_assum `EVERY (\f. !closing r. _) C.ctx_functions`
       (qspec_then `fn` mp_tac o ONCE_REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  qpat_assum `out.fpo_function = EL k C'.ctx_functions` (SUBST1_TAC o SYM) >>
  asm_rewrite_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn`, `g` |-> `dse_ref_function_space sp fn`]
    dse_restore_function)) >>
  asm_rewrite_tac[] >> disch_then match_mp_tac >>
  mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn`, `sp` |-> `sp`, `D` |-> `{}:string set`]
    dse_restore_block_slots)) >> asm_rewrite_tac[]
QED

(* What PhiElimination does to one instruction, as the restore carry reads it:
   a PHI stays or becomes an ASSIGN of the same outputs, which reads a name of
   D only if the PHI reads one.  STATED, NOT PROVED. *)
Overload "phi_window_rewrite"[local] = ``
  \(D:string set) i j. j.inst_outputs = i.inst_outputs /\
    (i.inst_opcode <> PHI ==> j = i) /\
    (i.inst_opcode = PHI ==> MEM j.inst_opcode [PHI; ASSIGN]) /\
    (!w. w IN D /\ MEM (Var w) j.inst_operands ==>
         ?u. u IN D /\ MEM (Var u) i.inst_operands)``;

(* The PHIs the pass converts, which its partition puts behind the block's
   other pseudo instructions. *)
Overload "phi_window_moved"[local] = ``
  \fn l i. ?b. lookup_block l fn.fn_blocks = SOME b /\
    i < LENGTH b.bb_instructions /\
    cfg_reachable_of (cfg_analyze fn) l /\
    phiOrigins$phi_single_origin (dfg_build_function fn)
      (EL i b.bb_instructions) <> NONE``;

Theorem phi_restore_inst_rewrite[local]:
  phi_window_rewrite (pointer_derived_vars fn (set roots)) i
    (phiTransform$transform_inst (dfg_build_function fn) i)
Proof
  Cases_on `phiOrigins$phi_single_origin (dfg_build_function fn) i`
  >- (simp[phiTransformTheory.transform_inst_identity] >> metis_tac[]) >>
  rename1 `phiOrigins$phi_single_origin (dfg_build_function fn) i = SOME root` >>
  drule phiOriginsTheory.phi_single_origin_boundary >>
  simp[phiOriginsTheory.compute_origins_def, is_phi_inst_def] >> strip_tac >>
  `root IN phiOrigins$get_origins_list (dfg_build_function fn) {i.inst_id}
               (phiDefs$phi_var_operands i.inst_operands)` by
    (qpat_x_assum `phiOrigins$get_origins _ _ _ = _` mp_tac >>
     ONCE_REWRITE_TAC[phiOriginsTheory.get_origins_set_eqs] >>
     simp[] >> IF_CASES_TAC >> simp[]) >>
  qpat_assum `phiOrigins$phi_single_origin _ _ = SOME _`
    (fn th => REWRITE_TAC[MATCH_MP (SPEC_ALL phiTransformTheory.transform_inst_phi_to_assign) th]) >>
  simp[] >>
  rpt strip_tac >> gvs[] >>
  `?u. MEM u (phiDefs$phi_var_operands i.inst_operands) /\
       u IN pointer_derived_vars fn (set roots)` by
    metis_tac[CONJUNCT1 o2LatePhiElimTheory.get_origins_pointer_mutual, FINITE_LIST_TO_SET] >>
  metis_tac[o2LatePhiElimTheory.phi_var_operands_member]
QED

val phi_restore_rank = nb ``\P (xs:'a list) k.
  if k < LENGTH xs /\ P (EL k xs) then LENGTH (FILTER P (TAKE k xs))
  else LENGTH (FILTER P xs) + LENGTH (FILTER (\i. ~P i) (TAKE k xs))``;

Theorem phi_restore_rank_facts[local]:
  ys = FILTER P xs ++ FILTER (\i. ~P i) xs /\ LENGTH ys = LENGTH xs ==>
  (!i. i < LENGTH xs ==> ^(nb ``^phi_restore_rank P xs i``) < LENGTH ys /\
       EL (^(nb ``^phi_restore_rank P xs i``)) ys = EL i xs) /\
  (!i j. i < j /\ j < LENGTH xs ==>
     if ~P (EL i xs) /\ P (EL j xs) then
       ^(nb ``^phi_restore_rank P xs j``) < ^(nb ``^phi_restore_rank P xs i``)
     else ^(nb ``^phi_restore_rank P xs i``) < ^(nb ``^phi_restore_rank P xs j``)) /\
  (!k. k < LENGTH ys ==> ?i. i < LENGTH xs /\ ^(nb ``^phi_restore_rank P xs i``) = k) /\
  ^(nb ``^phi_restore_rank P xs (LENGTH xs)``) = LENGTH ys /\
  (xs <> [] /\ ~P (LAST xs) ==>
    ^(nb ``^phi_restore_rank P xs (LENGTH xs - 1)``) = LENGTH ys - 1)
Proof
  strip_tac >>
  `LENGTH (FILTER P xs) + LENGTH (FILTER (\i. ~P i) xs) = LENGTH xs` by
    metis_tac[LENGTH_APPEND] >>
  `!Q k. k < LENGTH xs /\ Q (EL k xs) ==>
    LENGTH (FILTER Q (TAKE k xs)) < LENGTH (FILTER Q xs) /\
    EL (LENGTH (FILTER Q (TAKE k xs))) (FILTER Q xs) = EL k xs` by
    (rpt strip_tac >>
     mp_tac (Q.ISPECL [`I:'a -> 'a`, `Q:'a -> bool`, `xs:'a list`, `k:num`]
       (Q.GENL [`R`,`P`,`xs`,`k`]
         concretizeLayoutBlockPairingTheory.layout_filter_rank_lookup)) >>
     simp[concretizeLayoutBlockPairingTheory.layout_filter_rank_def]) >>
  conj_tac >- (
    gen_tac >> strip_tac >> Cases_on `P (EL i xs)`
    >- (qpat_assum `!Q k. _ ==> _` (qspecl_then [`P`,`i`] mp_tac) >>
        impl_tac >- simp[] >> strip_tac >> simp[EL_APPEND1] >> decide_tac) >>
    qpat_assum `!Q k. _ ==> _` (qspecl_then [`\x. ~P x`,`i`] mp_tac) >>
    impl_tac >- simp[] >> strip_tac >> simp[EL_APPEND2] >> decide_tac) >>
  conj_tac >- (
    rpt strip_tac >> `i < LENGTH xs` by decide_tac >>
    Cases_on `P (EL i xs)` >> Cases_on `P (EL j xs)` >> gvs[]
    >- metis_tac[makeSsaRestoreCarryScratchTheory.mssa_filter_cut_order, DECIDE ``j < n ==> j <= n``]
    >- (`LENGTH (FILTER P (TAKE i xs)) < LENGTH (FILTER P xs)` by
         (irule passSharedPropsTheory.filter_take_lt >> simp[] >> decide_tac) >> decide_tac)
    >- (`LENGTH (FILTER P (TAKE j xs)) < LENGTH (FILTER P xs)` by metis_tac[] >> decide_tac) >>
    `LENGTH (FILTER (\x. ~P x) (TAKE i xs)) < LENGTH (FILTER (\x. ~P x) (TAKE j xs))` by
      (irule makeSsaRestoreCarryScratchTheory.mssa_filter_cut_order >> simp[]) >> decide_tac) >>
  conj_tac >- (
    rpt strip_tac >> Cases_on `k < LENGTH (FILTER P xs)`
    >- (drule makeSsaOrderDecodeWindowTheory.make_ssa_filter_index_back >>
        strip_tac >> qexists_tac `i` >> simp[]) >>
    `k - LENGTH (FILTER P xs) < LENGTH (FILTER (\i. ~P i) xs)` by fs[] >>
    drule makeSsaOrderDecodeWindowTheory.make_ssa_filter_index_back >>
    strip_tac >> RULE_ASSUM_TAC BETA_RULE >> qexists_tac `i` >> simp[] >> decide_tac) >>
  simp[] >> strip_tac >>
  `LENGTH xs - 1 < LENGTH xs /\ SUC (LENGTH xs - 1) = LENGTH xs` by
    (Cases_on `xs` >> fs[]) >>
  `~P (EL (LENGTH xs - 1) xs)` by metis_tac[LAST_EL, arithmeticTheory.PRE_SUB1] >>
  mp_tac (Q.SPECL [`xs`, `\i. ~P i`, `LENGTH xs - 1`] passSharedPropsTheory.filter_take_keep) >>
  simp[] >> decide_tac
QED

val phi_restore_image = ``\fn l i.
  if cfg_reachable_of (cfg_analyze fn) l then
    phiTransform$transform_inst (dfg_build_function fn) i else i``;
val phi_restore_pairing = nb ``\fn l k.
  ^(inst [alpha |-> ``:instruction``] phi_restore_rank) (\i:instruction. is_pseudo i.inst_opcode)
    (MAP (^phi_restore_image fn l) (THE (lookup_block l fn.fn_blocks)).bb_instructions) k``;

Theorem phi_restore_block_image[local]:
  lookup_block l fn.fn_blocks = SOME b /\
  lookup_block l (phiTransform$transform_function fn).fn_blocks = SOME t ==>
  t.bb_instructions = phiTransform$phi_partition_insts
    (MAP (^phi_restore_image fn l) b.bb_instructions)
Proof
  strip_tac >>
  qabbrev_tac `bt = \bb. bb with bb_instructions := phiTransform$phi_partition_insts
      (MAP (^phi_restore_image fn bb.bb_label) bb.bb_instructions)` >>
  `!bb. (bt bb).bb_label = bb.bb_label` by simp[Abbr `bt`] >>
  `(phiTransform$transform_function fn).fn_blocks = MAP bt fn.fn_blocks` by
    (simp[phiTransformTheory.transform_function_def, Abbr `bt`] >>
     irule MAP_CONG >> simp[] >> rpt strip_tac >>
     Cases_on `cfg_reachable_of (cfg_analyze fn) x.bb_label` >>
     simp[phiTransformTheory.transform_block_def, phiTransformTheory.transform_insts_def] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[MAP_ID, combinTheory.I_DEF]) >>
  `t = bt b /\ b.bb_label = l` by metis_tac[lookup_block_map, lookup_block_label, OPTION_MAP_DEF, SOME_11] >>
  simp[Abbr `bt`]
QED

Theorem phi_restore_block_alignment[local]:
  wf_function fn /\ fn_pseudos_prefix fn /\
  lookup_block l fn.fn_blocks = SOME b /\
  lookup_block l (phiTransform$transform_function fn).fn_blocks = SOME t ==>
  (!i j. i < j /\ j < LENGTH b.bb_instructions ==>
    if prefix_crossed (phi_window_moved fn) l b i j then
      ^(nb ``^phi_restore_pairing fn l j``) < ^(nb ``^phi_restore_pairing fn l i``)
    else ^(nb ``^phi_restore_pairing fn l i``) < ^(nb ``^phi_restore_pairing fn l j``)) /\
  (!i. i < LENGTH b.bb_instructions ==>
    ^(nb ``^phi_restore_pairing fn l i``) < LENGTH t.bb_instructions /\
    phi_window_rewrite (pointer_derived_vars fn (set roots)) (EL i b.bb_instructions)
      (EL (^(nb ``^phi_restore_pairing fn l i``)) t.bb_instructions)) /\
  (!k. k < LENGTH t.bb_instructions ==> ?i. i < LENGTH b.bb_instructions /\
    ^(nb ``^phi_restore_pairing fn l i``) = k) /\
  ^(nb ``^phi_restore_pairing fn l (LENGTH b.bb_instructions)``) = LENGTH t.bb_instructions /\
  ^(nb ``^phi_restore_pairing fn l (LENGTH b.bb_instructions - 1)``) = LENGTH t.bb_instructions - 1
Proof
  strip_tac >>
  `MEM b fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed b /\ pseudos_prefix b` by metis_tac[wf_function_def, fn_pseudos_prefix_def] >>
  qabbrev_tac `R = ^phi_restore_image fn l` >>
  qabbrev_tac `xs = MAP R b.bb_instructions` >>
  `t.bb_instructions = phiTransform$phi_partition_insts xs` by
    (drule_all phi_restore_block_image >> simp[Abbr `xs`, Abbr `R`]) >>
  `!i. is_terminator (R i).inst_opcode = is_terminator i.inst_opcode` by
    (simp[Abbr `R`] >> gen_tac >> IF_CASES_TAC >>
     simp[phiTransformTheory.transform_inst_preserves_terminator]) >>
  `LENGTH xs = LENGTH b.bb_instructions /\ LENGTH t.bb_instructions = LENGTH xs /\
   xs <> [] /\ is_terminator (LAST xs).inst_opcode` by
    (fs[Abbr `xs`, bb_well_formed_def, phiTransformTheory.phi_partition_insts_length]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT xs)` by
    (drule simplifyCfgStructTheory.bb_well_formed_front_nonterminators >>
     `b.bb_instructions <> []` by fs[bb_well_formed_def] >>
     simp[Abbr `xs`, GSYM MAP_FRONT, EVERY_MAP, combinTheory.o_DEF]) >>
  `!op. is_terminator op ==> ~is_pseudo op` by
    (Cases >> simp[is_terminator_def, is_pseudo_def]) >>
  `FILTER (\i. is_terminator i.inst_opcode) (FRONT xs) = []` by simp[FILTER_EQ_NIL] >>
  `FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) (FRONT xs) =
   FILTER (\i. ~is_pseudo i.inst_opcode) (FRONT xs)` by
    (simp[rich_listTheory.FILTER_EQ] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `t.bb_instructions = FILTER (\i. is_pseudo i.inst_opcode) xs ++
                       FILTER (\i. ~is_pseudo i.inst_opcode) xs` by
    (qpat_x_assum `t.bb_instructions = _` SUBST1_TAC >>
     qpat_assum `xs <> []` (fn th => PURE_ONCE_REWRITE_TAC [GSYM (MATCH_MP APPEND_FRONT_LAST th)]) >>
     simp[phiTransformTheory.phi_partition_insts_def, FILTER_APPEND_DISTRIB]) >>
  `!i. i < LENGTH b.bb_instructions ==>
        (is_pseudo (EL i xs).inst_opcode <=>
          is_pseudo (EL i b.bb_instructions).inst_opcode /\ ~phi_window_moved fn l i)` by
    (simp[Abbr `xs`, Abbr `R`, EL_MAP] >> rpt strip_tac >>
     Cases_on `cfg_reachable_of (cfg_analyze fn) l` >> simp[] >>
     Cases_on `phiOrigins$phi_single_origin (dfg_build_function fn) (EL i b.bb_instructions)` >>
     simp[phiTransformTheory.transform_inst_identity, phiTransformTheory.transform_inst_single_origin_not_pseudo]) >>
  `!i j. i < j /\ j < LENGTH b.bb_instructions ==>
    (prefix_crossed (phi_window_moved fn) l b i j <=>
      ~is_pseudo (EL i xs).inst_opcode /\ is_pseudo (EL j xs).inst_opcode)` by
    (simp[prefix_crossed_def] >> rpt strip_tac >>
     `i < LENGTH b.bb_instructions` by decide_tac >>
     fs[pseudos_prefix_def] >> metis_tac[]) >>
  `!i. phi_window_rewrite (pointer_derived_vars fn (set roots)) i (R i)` by
    (simp[Abbr `R`] >> gen_tac >> IF_CASES_TAC >> simp[]
     >- (mp_tac (Q.INST [`fn` |-> `fn`,`roots` |-> `roots`,`i` |-> `i`] phi_restore_inst_rewrite) >> simp[] >> metis_tac[]) >>
     metis_tac[]) >>
  mp_tac (Q.ISPECL [`\i:instruction. is_pseudo i.inst_opcode`, `xs:instruction list`, `t.bb_instructions`]
    (Q.GENL [`P`,`xs`,`ys`] phi_restore_rank_facts)) >>
  impl_tac >- simp[] >> BETA_TAC >> strip_tac >>
  `!i. i < LENGTH xs ==> EL i xs = R (EL i b.bb_instructions)` by simp[Abbr `xs`, EL_MAP] >>
  `~is_pseudo (LAST xs).inst_opcode` by metis_tac[] >>
  `MAP (^phi_restore_image fn l) (THE (lookup_block l fn.fn_blocks)).bb_instructions = xs` by
    simp[Abbr `xs`, Abbr `R`] >>
  pop_assum (fn th => PURE_REWRITE_TAC [BETA_RULE th]) >>
  conj_tac >- (
    rpt gen_tac >> strip_tac >>
    qpat_assum `!i j. i < j /\ j < LENGTH b.bb_instructions ==> (prefix_crossed _ _ _ _ _ <=> _)`
      (qspecl_then [`i`,`j`] mp_tac) >> impl_tac >- simp[] >>
    disch_then (fn th => PURE_REWRITE_TAC [th]) >>
    qpat_assum `!i j. i < j /\ j < LENGTH xs ==> _`
      (qspecl_then [`i`,`j`] mp_tac) >> impl_tac >- simp[] >> disch_then ACCEPT_TAC) >>
  conj_tac >- (
    gen_tac >> strip_tac >>
    qpat_assum `!i. i < LENGTH xs ==> _ /\ _`
      (qspec_then `i` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
    conj_tac >- first_assum ACCEPT_TAC >>
    qpat_assum `!i. i < LENGTH xs ==> EL i xs = _` (qspec_then `i` mp_tac) >>
    impl_tac >- simp[] >> strip_tac >>
    qpat_assum `EL _ t.bb_instructions = EL i xs` (fn th => PURE_REWRITE_TAC [th]) >>
    qpat_assum `EL i xs = _` (fn th => PURE_REWRITE_TAC [th]) >>
    qpat_assum `!i. phi_window_rewrite _ i (R i)` (qspec_then `EL i b.bb_instructions` ACCEPT_TAC)) >>
  conj_tac >- (
    rpt strip_tac >>
    qpat_assum `LENGTH xs = LENGTH b.bb_instructions` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
    qpat_assum `!k. k < LENGTH t.bb_instructions ==> _`
      (qspec_then `k` mp_tac) >> impl_tac >- simp[] >> disch_then ACCEPT_TAC) >>
  qpat_assum `LENGTH xs = LENGTH b.bb_instructions` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `xs <> [] /\ ~is_pseudo (LAST xs).inst_opcode ==> _` mp_tac >>
  impl_tac >- simp[] >> disch_then ACCEPT_TAC
QED

(* The two end facts are the ones partition_alignment_path_premises_targets
   asks of its cursor.  Both hypotheses are in
   phi_transform_function_o2_restore_discipline: wf_function by the shape,
   fn_pseudos_prefix by the row (R10 at 2, 10 and 17). *)
Theorem phi_transform_function_partition_alignment:
  wf_function fn /\ fn_pseudos_prefix fn ==>
  ?pairing.
    partition_alignment phi_window_rewrite (\D i. F) pairing
      (phi_window_moved fn) (\l i. F) (pointer_derived_vars fn (set roots)) fn
      (phiTransform$transform_function fn) /\
    !l b t.
      lookup_block l fn.fn_blocks = SOME b /\
      lookup_block l (phiTransform$transform_function fn).fn_blocks = SOME t ==>
      pairing l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
      pairing l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1
Proof
  strip_tac >> qexists_tac `^phi_restore_pairing fn` >>
  PURE_REWRITE_TAC [partition_alignment_def] >> BETA_TAC >>
  PURE_REWRITE_TAC [NOT_CLAUSES, AND_CLAUSES] >>
  conj_tac >>
  (rpt gen_tac >> strip_tac >>
   mp_tac (Q.INST [`fn` |-> `fn`, `l` |-> `l`, `b` |-> `b`, `t` |-> `t`,
     `roots` |-> `roots`] phi_restore_block_alignment) >>
   impl_tac >- simp[] >> strip_tac)
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      gen_tac >> strip_tac >>
      qpat_assum `!k. k < LENGTH t.bb_instructions ==> _` (qspec_then `k` mp_tac) >>
      impl_tac >- simp[] >> strip_tac >>
      first_x_assum (qspec_then `i` mp_tac) >> simp[]) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

val phi_restore_aligned = nb ``\fn g c D.
  wf_function fn /\ wf_function g /\ fn_labels g = fn_labels fn /\
  partition_alignment phi_window_rewrite (\D i. F) c
    (phi_window_moved fn) (\l i. F) D fn g``;

Theorem phi_restore_pointer_subset[local]:
  ^(nb ``^phi_restore_aligned fn g c (pointer_derived_vars fn {v})``) ==>
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v}
Proof
  strip_tac >>
  mp_tac (Q.INST [`rewrite` |-> `phi_window_rewrite`, `inserted` |-> `\D i. F`,
    `moved` |-> `phi_window_moved fn`, `dropped` |-> `\l i. F`,
    `D` |-> `pointer_derived_vars fn {v}`, `roots` |-> `{v}`]
    (INST [mk_var ("pairing", ``:string -> num -> num``) |-> ``c:string -> num -> num``]
      partition_alignment_pointer_subset)) >> BETA_TAC >>
  impl_tac >- (
    simp[] >> rpt strip_tac >> Cases_on `i.inst_opcode = PHI` >>
    gvs[is_pointer_preserving_op_def] >> metis_tac[]) >> disch_then ACCEPT_TAC
QED

val phi_restore_slots = nb ``\fn g B c D.
  (!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions ==>
    c b.bb_label i < LENGTH (B b).bb_instructions /\
    phi_window_rewrite D (EL i b.bb_instructions) (EL (c b.bb_label i) (B b).bb_instructions)) /\
  (!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions ==>
    ?d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\ b = B d /\
      j = c d.bb_label i /\ phi_window_rewrite D (EL i d.bb_instructions) (EL j b.bb_instructions))``;

Theorem phi_restore_layout_slots[local]:
  ^(nb ``^phi_restore_aligned fn g c D``) /\
  B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) ==>
  ^(nb ``^phi_restore_slots fn g B c D``)
Proof
  strip_tac >> drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  qpat_x_assum `B = _` kall_tac >>
  `!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label fn.fn_blocks = SOME b` by
    metis_tac[wf_lookup_block] >>
  conj_tac >- (
    rpt gen_tac >> strip_tac >>
    qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
      (qspecl_then [`b.bb_label`,`b`,`B b`] mp_tac o SIMP_RULE (srw_ss()) [partition_alignment_def]) >>
    impl_tac >- metis_tac[] >> strip_tac >>
    qpat_assum `!i. i < LENGTH b.bb_instructions ==> c b.bb_label i < _ /\ _`
      (qspec_then `i` mp_tac) >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `?d. MEM d fn.fn_blocks /\ b = B d` by metis_tac[MEM_MAP] >>
  qpat_x_assum `b = B d` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`rewrite` |-> `phi_window_rewrite`, `inserted` |-> `\D i. F`,
    `moved` |-> `phi_window_moved fn`, `dropped` |-> `\l i. F`,
    `l` |-> `d.bb_label`, `b` |-> `d`, `t` |-> `(B:basic_block -> basic_block) d`, `k` |-> `j`]
    (INST [mk_var ("pairing", ``:string -> num -> num``) |-> ``c:string -> num -> num``]
      partition_alignment_source)) >>
  impl_tac >- metis_tac[] >> BETA_TAC >> strip_tac >>
  qexistsl_tac [`d`,`i`] >> simp[] >> metis_tac[]
QED

Theorem phi_restore_endpoint[local]:
  ^(nb ``^phi_restore_aligned fn g c D``) /\
  (!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label g.fn_blocks = SOME (B b)) /\
  MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions /\ i < LENGTH b.bb_instructions /\
  ~is_pseudo (EL k b.bb_instructions).inst_opcode ==>
  (i < k <=> c b.bb_label i < c b.bb_label k) /\
  (k < i <=> c b.bb_label k < c b.bb_label i)
Proof
  strip_tac >>
  mp_tac (Q.INST [`rewrite` |-> `phi_window_rewrite`, `inserted` |-> `\D i. F`,
    `moved` |-> `phi_window_moved fn`, `dropped` |-> `\l i. F`,
    `oa` |-> `b`, `oc` |-> `b`, `om` |-> `[]:basic_block list`,
    `a` |-> `k`, `r` |-> `k`, `d` |-> `b`]
    makeSsaRestoreCarryScratchTheory.partition_alignment_restore_interior) >> BETA_TAC >>
  impl_tac >- simp[prefix_crossed_def] >> simp[]
QED

Theorem phi_restore_read_slot[local]:
  wf_function fn /\ ^(nb ``^phi_window fn oa a om oc r v``) /\
  inl_restore_confined fn oa a om oc r /\
  MEM i (fn_insts fn) /\ phi_window_rewrite (pointer_derived_vars fn {v}) i j /\
  w IN pointer_derived_vars fn {v} /\ MEM (Var w) j.inst_operands ==>
  j = i /\ i.inst_opcode <> PHI
Proof
  disch_then (fn th => assume_tac (CONJUNCT1 (CONJUNCT2 th)) >> strip_assume_tac th) >>
  `?u. u IN pointer_derived_vars fn {v} /\ MEM (Var u) i.inst_operands` by metis_tac[] >>
  `i.inst_opcode <> PHI` by (
    strip_tac >> mp_tac (Q.INST [`opening` |-> `oa`, `closing` |-> `oc`,
      `mids` |-> `om`, `j` |-> `a`, `w` |-> `u`] o2_restore_window_phi_no_read) >>
    impl_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >> simp[]
QED

val phi_restore_window_pair = nb ``\fn g B c oa a om oc r v.
  ^phi_restore_aligned fn g c (pointer_derived_vars fn {v}) /\
  B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) /\
  ^phi_window fn oa a om oc r v /\ inl_restore_confined fn oa a om oc r``;

Theorem phi_restore_window_order[local]:
  ^(nb ``^phi_restore_window_pair fn g B c oa a om oc r v``) /\
  MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions ==>
  (d = oa <=> B d = B oa) /\ (d = oc <=> B d = B oc) /\
  (MEM d om <=> MEM (B d) (MAP B om)) /\
  (d = oa ==> (a < i <=> c oa.bb_label a < c d.bb_label i)) /\
  (d = oc ==> (i < r <=> c d.bb_label i < c oc.bb_label r) /\
             (i <= r <=> c d.bb_label i <= c oc.bb_label r) /\
             (i = r <=> c d.bb_label i = c oc.bb_label r))
Proof
  strip_tac >> drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  qpat_x_assum `B = _` kall_tac >>
  `!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label g.fn_blocks = SOME (B b)` by metis_tac[] >>
  `~is_pseudo (EL a oa.bb_instructions).inst_opcode /\
   ~is_pseudo (EL r oc.bb_instructions).inst_opcode` by simp[is_pseudo_def] >>
  `d = oa <=> B d = B oa` by metis_tac[] >>
  `d = oc <=> B d = B oc` by metis_tac[] >>
  `MEM d om <=> MEM (B d) (MAP B om)` by (fs[EVERY_MEM,MEM_MAP] >> metis_tac[]) >>
  ASM_REWRITE_TAC[] >> conj_tac >- (
    strip_tac >> `d = oa` by metis_tac[] >> qpat_x_assum `d = oa` SUBST_ALL_TAC >>
    mp_tac (Q.INST [`b` |-> `oa`, `k` |-> `a`, `D` |-> `pointer_derived_vars fn {v}`]
      phi_restore_endpoint) >> impl_tac >- simp[] >> simp[]) >>
  strip_tac >> `d = oc` by metis_tac[] >> qpat_x_assum `d = oc` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`b` |-> `oc`, `k` |-> `r`, `D` |-> `pointer_derived_vars fn {v}`]
    phi_restore_endpoint) >> impl_tac >- simp[] >> decide_tac
QED

Theorem phi_restore_geometry[local]:
  ^(nb ``^phi_restore_window_pair fn g B c oa a om oc r v``) /\ ssa_form fn /\
  a' = c oa.bb_label a /\ r' = c oc.bb_label r ==>
  ^(nb ``^phi_window g ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r' v``)
Proof
  strip_tac >>
  `^(nb ``^phi_restore_slots fn g B c (pointer_derived_vars fn {v})``)` by
    (irule phi_restore_layout_slots >> simp[]) >> strip_assume_tac (ASSUME
      ``^(nb ``^phi_restore_slots fn g B c (pointer_derived_vars fn {v})``)``) >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  `^(nb ``^phi_window fn oa a om oc r v``)` by (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v}` by
    (mp_tac phi_restore_pointer_subset >> impl_tac >- simp[] >> simp[]) >>
  `!d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions ==>
    (d = oa <=> B d = B oa) /\ (d = oc <=> B d = B oc) /\
    (MEM d om <=> MEM (B d) (MAP B om)) /\
    (d = oa ==> (a < i <=> a' < c d.bb_label i)) /\
    (d = oc ==> (i < r <=> c d.bb_label i < r') /\ (i <= r <=> c d.bb_label i <= r') /\
               (i = r <=> c d.bb_label i = r'))` by
      (rpt gen_tac >> strip_tac >> mp_tac phi_restore_window_order >>
       impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
       qpat_assum `a' = c oa.bb_label a` (fn th => PURE_REWRITE_TAC [th]) >>
       qpat_assum `r' = c oc.bb_label r` (fn th => PURE_REWRITE_TAC [th]) >>
       disch_then ACCEPT_TAC) >>
  qpat_x_assum `B = _` kall_tac >>
  `EVERY (\b. MEM (B b) g.fn_blocks /\ (B b).bb_label = b.bb_label) om` by
    (qpat_assum `EVERY (\b. MEM b fn.fn_blocks) om` mp_tac >>
     qpat_assum `!b. MEM b fn.fn_blocks ==> _ /\ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\b. MEM b g.fn_blocks) (MAP B om) /\
   MAP (\b. b.bb_label) (MAP B om) = MAP (\b. b.bb_label) om` by
    (qpat_assum `EVERY (\b. MEM (B b) g.fn_blocks /\ _) om` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM, EVERY_MAP, MAP_MAP_o, MAP_EQ_f]) >>
  `B oa <> B oc ==> ~MEM (HD g.fn_blocks) (B oc::MAP B om)` by
    (strip_tac >> `oa <> oc` by metis_tac[] >>
     `MEM (HD fn.fn_blocks) fn.fn_blocks` by
       (Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def]) >>
     fs[MEM_MAP, EVERY_MEM] >> metis_tac[]) >>
  `B oa = B oc ==> a' < r'` by metis_tac[] >>
  `~MEM (B oa) (MAP B om) /\ ~MEM (B oc) (MAP B om) /\ (B oa = B oc <=> oa = oc)` by
    (fs[MEM_MAP, EVERY_MEM] >> metis_tac[]) >>
  `a' < LENGTH (B oa).bb_instructions /\ r' < LENGTH (B oc).bb_instructions /\
    EL a' (B oa).bb_instructions = EL a oa.bb_instructions /\
    EL r' (B oc).bb_instructions = EL r oc.bb_instructions` by (
      qpat_assum `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions ==> c b.bb_label i < _ /\ _`
        (fn th => MAP_EVERY (mp_tac o (C Q.SPECL) th) [[`oa`,`a`],[`oc`,`r`]]) >> simp[] >> metis_tac[]) >>
  `!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions /\ (b <> B oa \/ j <> a') ==>
    ~MEM v (EL j b.bb_instructions).inst_outputs` by (
      rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> strip_tac >>
      qpat_assum `!b j. MEM b g.fn_blocks /\ _ ==> ?d i. _` (qspecl_then [`b`,`j`] mp_tac) >>
      impl_tac >- simp[] >> BETA_TAC >> strip_tac >>
      `MEM v (EL i d.bb_instructions).inst_outputs` by
        (qpat_assum `(EL j b.bb_instructions).inst_outputs = _` (fn th =>
          PURE_ONCE_REWRITE_TAC [GSYM th]) >> first_assum ACCEPT_TAC) >>
      `EL i d.bb_instructions = EL a oa.bb_instructions` by
        metis_tac[ssa_unique_output, mem_fn_insts_intro, EL_MEM, MEM] >>
      `d = oa /\ i = a` by metis_tac[fn_inst_ids_distinct_position_unique,wf_function_def] >> metis_tac[]) >>
  `!b j w. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions /\
      (EL j b.bb_instructions).inst_opcode = PHI /\ w IN pointer_derived_vars g {v} ==>
      ~MEM (Var w) (EL j b.bb_instructions).inst_operands` by (
    rpt gen_tac >> strip_tac >> strip_tac >>
    qpat_assum `!b j. MEM b g.fn_blocks /\ _ ==> ?d i. _` (qspecl_then [`b`,`j`] mp_tac) >>
    impl_tac >- simp[] >> BETA_TAC >> strip_tac >>
    `w IN pointer_derived_vars fn {v}` by
      (qpat_assum `_ SUBSET _` (qspec_then `w` mp_tac o REWRITE_RULE [SUBSET_DEF]) >> simp[]) >>
    `MEM (EL i d.bb_instructions) (fn_insts fn)` by
      (irule mem_fn_insts_intro >> qexists_tac `d` >> simp[EL_MEM]) >>
    mp_tac (INST [``i:instruction`` |-> ``EL (i:num) d.bb_instructions``,
      ``j:instruction`` |-> ``EL (j:num) b.bb_instructions``] phi_restore_read_slot) >> impl_tac >- (
      BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
    strip_tac >> qpat_x_assum `EL j b.bb_instructions = _` SUBST_ALL_TAC >>
    metis_tac[]) >>
  `!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions ==>
    (is_pseudo (EL j b.bb_instructions).inst_opcode \/ MEM (EL j b.bb_instructions).inst_opcode [ASSIGN; NOP]) \/
    ?d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\
      (EL i d.bb_instructions).inst_opcode = (EL j b.bb_instructions).inst_opcode /\
      (d = oc <=> b = B oc) /\ (d = oc /\ i = r <=> b = B oc /\ j = r') /\
      (^(nb ``^phi_region oa a om oc r d i``) <=>
       ^(nb ``^phi_region ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r' b j``)) /\
      (MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP] ==>
       extend_window_targets (EL i d.bb_instructions) = extend_window_targets (EL j b.bb_instructions))` by (
    rpt gen_tac >> strip_tac >>
    qpat_assum `!b j. MEM b g.fn_blocks /\ _ ==> ?d i. _` (qspecl_then [`b`,`j`] mp_tac) >>
    impl_tac >- simp[] >> strip_tac >>
    Cases_on `(EL i d.bb_instructions).inst_opcode = PHI` >- fs[is_pseudo_def,MEM] >>
    DISJ2_TAC >> qexistsl_tac [`d`,`i`] >>
    `EL j b.bb_instructions = EL i d.bb_instructions` by metis_tac[] >>
    qpat_assum `!d i. MEM d fn.fn_blocks /\ _ ==> _` (qspecl_then [`d`,`i`] mp_tac) >>
    impl_tac >- simp[] >> strip_tac >>
    ASM_REWRITE_TAC[] >> Cases_on `oa = oc` >> Cases_on `d = oa` >> Cases_on `d = oc` >> fs[]) >>
  qpat_assum `!b. MEM b fn.fn_blocks ==> _ /\ _`
    (fn th => MAP_EVERY (strip_assume_tac o MATCH_MP th)
       [ASSUME ``MEM oa fn.fn_blocks``,ASSUME ``MEM oc fn.fn_blocks``]) >>
  match_mp_tac (Q.INST [`fn` |-> `fn`, `oa` |-> `oa`, `oc` |-> `oc`,
    `om` |-> `om`, `a` |-> `a`, `r` |-> `r`, `v` |-> `v`]
      makeSsaRestoreCarryScratchTheory.restore_window_geometry) >>
  ASM_REWRITE_TAC[]
QED

Theorem phi_restore_reader_position[local]:
  ^(nb ``^phi_restore_window_pair fn g B c oa a om oc r v``) /\
  MEM b g.fn_blocks /\ k < LENGTH b.bb_instructions /\
  w IN pointer_derived_vars g {v} /\ MEM (Var w) (EL k b.bb_instructions).inst_operands ==>
  ?d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\ b = B d /\
    k = c d.bb_label i /\ w IN pointer_derived_vars fn {v} /\
    EL k b.bb_instructions = EL i d.bb_instructions /\ (EL i d.bb_instructions).inst_opcode <> PHI
Proof
  strip_tac >> drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  `pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v}` by
    (mp_tac phi_restore_pointer_subset >> impl_tac >- simp[] >> simp[]) >>
  `w IN pointer_derived_vars fn {v}` by metis_tac[SUBSET_DEF] >>
  `MEM (EL k b.bb_instructions) (fn_insts g)` by metis_tac[mem_fn_insts_intro,EL_MEM] >>
  mp_tac (Q.INST [`rewrite` |-> `phi_window_rewrite`, `inserted` |-> `\D i. F`,
    `moved` |-> `phi_window_moved fn`, `dropped` |-> `\l i. F`,
    `D` |-> `pointer_derived_vars fn {v}`, `inst` |-> `EL k b.bb_instructions`]
    (INST [mk_var ("pairing", ``:string -> num -> num``) |-> ``c:string -> num -> num``]
      partition_alignment_readers)) >> BETA_TAC >>
  impl_tac >- (simp[] >> metis_tac[]) >> simp[NoAsms] >> strip_tac >>
  rename1 `lookup_block d.bb_label g.fn_blocks = SOME t` >>
  rename1 `EL k b.bb_instructions = EL (c d.bb_label i) t.bb_instructions` >>
  `t = B d` by metis_tac[optionTheory.SOME_11] >>
  `b = t /\ k = c d.bb_label i` by
    metis_tac[fn_inst_ids_distinct_position_unique,wf_function_def,lookup_block_MEM] >>
  `MEM (EL i d.bb_instructions) (fn_insts fn)` by
    (irule mem_fn_insts_intro >> qexists_tac `d` >> simp[EL_MEM]) >>
  mp_tac (INST [``i:instruction`` |-> ``EL (i:num) d.bb_instructions``,
    ``j:instruction`` |-> ``EL (k:num) b.bb_instructions``] phi_restore_read_slot) >>
  impl_tac >- (BETA_TAC >> rpt conj_tac >>
    FIRST [first_assum ACCEPT_TAC, PURE_REWRITE_TAC [MEM,OR_CLAUSES] >> first_assum ACCEPT_TAC]) >>
  strip_tac >> qexistsl_tac [`d`,`i`] >> rpt conj_tac >> metis_tac[]
QED

Theorem phi_restore_confined[local]:
  ^(nb ``^phi_restore_window_pair fn g B c oa a om oc r v``) /\
  a' = c oa.bb_label a /\ r' = c oc.bb_label r /\
  ^(nb ``^phi_window g ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r' v``) ==>
  inl_restore_confined g (B oa) a' (MAP B om) (B oc) r'
Proof
  strip_tac >> PURE_REWRITE_TAC [inl_restore_confined_at_positions] >>
  qexists_tac `v` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  mp_tac phi_restore_reader_position >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `MEM (Var w) (EL i d.bb_instructions).inst_operands` by metis_tac[] >>
  mp_tac (Q.INST [`opening` |-> `oa`, `closing` |-> `oc`, `mids` |-> `om`,
    `bb` |-> `d`, `k` |-> `i`, `x` |-> `w`] makeSsaRestoreCarryScratchTheory.restore_confined_reader_position) >>
  impl_tac >- simp[] >> strip_tac
  >- (DISJ1_TAC >> metis_tac[]) >>
  mp_tac phi_restore_window_order >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `B oa = B oc <=> oa = oc` by
    (drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> metis_tac[]) >>
  DISJ2_TAC >> PURE_REWRITE_TAC [makeSsaRestoreCarryScratchTheory.restore_interior_as_positions] >>
  qexistsl_tac [`b`,`k`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`ta` |-> `(B:basic_block -> basic_block) oa`, `tc` |-> `(B:basic_block -> basic_block) oc`,
    `tm` |-> `MAP (B:basic_block -> basic_block) om`, `ob` |-> `d`, `tb` |-> `b`, `j` |-> `k`]
    (INST_TYPE [alpha |-> ``:basic_block``, beta |-> ``:basic_block``]
      o2RestoreInterfaceScratchTheory.restore_inside_at_rank)) >> impl_tac >- (rpt conj_tac >> metis_tac[]) >> metis_tac[]
QED

Theorem phi_restore_redefined[local]:
  ^(nb ``^phi_restore_window_pair fn g B c oa a om oc r v``) /\ fn_inst_wf fn /\
  inl_restore_redefined_before_use fn oc r (pointer_derived_vars fn {v}) /\
  (!l b t. lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t ==>
    c l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
    c l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1) /\
  r' = c oc.bb_label r ==>
  inl_restore_redefined_before_use g (B oc) r' (pointer_derived_vars g {v})
Proof
  strip_tac >> drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  `(B oc).bb_label = oc.bb_label` by metis_tac[] >>
  PURE_REWRITE_TAC [inl_restore_redefined_before_use_at_positions] >> rpt gen_tac >> strip_tac >> strip_tac >>
  `MEM b g.fn_blocks` by metis_tac[lookup_block_MEM] >>
  mp_tac phi_restore_reader_position >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `MEM (Var w) (EL i d.bb_instructions).inst_operands` by metis_tac[] >>
  `lbl = d.bb_label` by metis_tac[lookup_block_label] >>
  `lookup_block lbl fn.fn_blocks = SOME d` by metis_tac[wf_lookup_block] >>
  `~is_pseudo (EL i d.bb_instructions).inst_opcode` by (
    `inst_wf (EL i d.bb_instructions)` by metis_tac[fn_inst_wf_def,EL_MEM] >>
    ASM_REWRITE_TAC[fmpStepContractTheory.is_pseudo_param_or_phi,is_param_opcode_iff] >> strip_tac >>
    `?idx. (EL i d.bb_instructions).inst_operands = [Lit idx]` by
      (qpat_x_assum `inst_wf (EL i d.bb_instructions)` mp_tac >>
       simp[inst_wf_def] >> POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >> fs[]) >>
  `prefix_reader_clear (phi_window_moved fn) w lbl d i` by simp[prefix_reader_clear_def,prefix_crossed_def] >>
  mp_tac (Q.INST [`rewrite` |-> `phi_window_rewrite`, `inserted` |-> `\D i. F`,
    `moved` |-> `phi_window_moved fn`, `dropped` |-> `\l i. F`,
    `D` |-> `pointer_derived_vars fn {v}`, `v` |-> `w`, `cursor` |-> `c`, `closing` |-> `oc`,
    `T1` |-> `\i j. !dst. MEM dst (extend_window_targets j) ==> MEM dst (extend_window_targets i)`]
    makeSsaRestoreCarryScratchTheory.partition_alignment_path_premises_targets) >> BETA_TAC >>
  impl_tac >- (PURE_REWRITE_TAC [NOT_CLAUSES, AND_CLAUSES, OR_CLAUSES, IMP_CLAUSES] >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    simp[NoAsms] >- metis_tac[] >> rpt strip_tac >> rename1 `is_terminator src.inst_opcode` >>
    `src.inst_opcode <> PHI` by metis_tac[is_terminator_not_phi] >> metis_tac[]) >> strip_tac >>
  mp_tac (Q.INST [`h` |-> `lbl`, `source` |-> `d`, `target` |-> `b`,
    `j` |-> `i`, `j'` |-> `k`, `v` |-> `w`, `n` |-> `w`, `moved` |-> `phi_window_moved fn`]
    (INST [``c:string`` |-> ``oc.bb_label``, ``cursor:string -> num -> num`` |-> ``c:string -> num -> num``]
      makeSsaRestoreCarryScratchTheory.restore_unwritten_path_pullback_partition)) >>
  impl_tac >- (
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- metis_tac[]
    >- (qpat_assum `!l out. lookup_block l g.fn_blocks = SOME out ==> ?old. _` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> PURE_REWRITE_TAC [NOT_CLAUSES, AND_CLAUSES] >>
        strip_tac >> rpt gen_tac >> strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
        qexists_tac `old` >> rpt conj_tac >> metis_tac[])
    >> metis_tac[]) >> strip_tac >>
  qpat_assum `inl_restore_redefined_before_use fn oc r _`
    (qspecl_then [`w`,`lbl`,`i`,`d`] mp_tac o REWRITE_RULE [inl_restore_redefined_before_use_at_positions]) >>
  ASM_REWRITE_TAC[]
QED

(* PhiElimination at positions 3, 11 and 18. *)
Theorem phi_transform_function_o2_restore_discipline:
  ^(transform_keep ``[2; 10; 17]`` ``T``
      ``phiTransform$transform_function fn``)
Proof
  strip_tac >> qabbrev_tac `g = phiTransform$transform_function fn` >>
  qabbrev_tac `B = \b. THE (lookup_block b.bb_label g.fn_blocks)` >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  `ssa_form fn /\ fn_pseudos_prefix fn` by fs[o2_fn_row_djmp_inv_def,o2_fn_row_def,wf_ssa_def,MEM] >>
  `wf_function g /\ fn_labels g = fn_labels fn` by
    simp[Abbr `g`,phiElimCorrectnessTheory.phi_elim_preserves_wf_function,
      phiElimCorrectnessTheory.phi_elim_preserves_fn_labels] >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `!roots. ?c. partition_alignment phi_window_rewrite (\D i. F) c
       (phi_window_moved fn) (\l i. F) (pointer_derived_vars fn (set roots)) fn g /\
     !l b t. lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t ==>
       c l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
       c l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1` by (
    gen_tac >> mp_tac phi_transform_function_partition_alignment >>
    impl_tac >- simp[] >> qpat_assum `g = phiTransform$transform_function fn`
      (fn th => PURE_REWRITE_TAC [GSYM th]) >> disch_then ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!roots. ?c. _` (qspec_then `[]:string list` (Q.X_CHOOSE_THEN `c0` strip_assume_tac)) >>
  mp_tac (Q.INST [`D` |-> `pointer_derived_vars fn (set ([]:string list))`, `c` |-> `c0`]
      phi_restore_layout_slots) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `!b j. MEM b g.fn_blocks /\ _ ==> ?d i. _`
    (qspecl_then [`closing`,`r`] mp_tac) >> impl_tac >- simp[] >> BETA_TAC >> strip_tac >>
  rename1 `closing = B oc` >> rename1 `r = c0 oc.bb_label old_r` >>
  `(EL old_r oc.bb_instructions).inst_opcode = SETFMP` by (
    MAP_EVERY (fn p => qpat_assum p mp_tac)
      [`(EL r closing.bb_instructions).inst_opcode = SETFMP`,
       `(EL old_r oc.bb_instructions).inst_opcode <> PHI ==> _`,
       `(EL old_r oc.bb_instructions).inst_opcode = PHI ==> _`] >>
    POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
    Cases_on `(EL old_r oc.bb_instructions).inst_opcode = PHI` >> gvs[MEM] >> metis_tac[]) >>
  qpat_assum `!closing r. MEM closing fn.fn_blocks /\ _ ==> ?opening a mids v. _`
    (qspecl_then [`oc`,`old_r`] mp_tac) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (Q.X_CHOOSE_THEN `oa` (Q.X_CHOOSE_THEN `a` (Q.X_CHOOSE_THEN `om`
    (Q.X_CHOOSE_THEN `v` strip_assume_tac)))) >>
  qpat_assum `!roots. ?c. _` (qspec_then `[v]` (Q.X_CHOOSE_THEN `c` strip_assume_tac)) >>
  `set [v] = {v}` by simp[] >>
  qpat_x_assum `partition_alignment _ _ c _ _ _ _ _`
    (assume_tac o PURE_REWRITE_RULE [ASSUME ``set [v:string] = {v}``]) >>
  `^(nb ``^phi_restore_window_pair fn g B c oa a om oc old_r v``)` by
    (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`D` |-> `pointer_derived_vars fn {v}`] phi_restore_layout_slots) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `!b i. MEM b fn.fn_blocks /\ _ ==> c b.bb_label i < _ /\ _`
    (qspecl_then [`oc`,`old_r`] mp_tac) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> strip_tac >>
  `EL r closing.bb_instructions = EL (c oc.bb_label old_r) closing.bb_instructions` by (
    MAP_EVERY (fn p => qpat_assum p mp_tac)
      [`(EL old_r oc.bb_instructions).inst_opcode = SETFMP`, `closing = B oc`,
       `(EL old_r oc.bb_instructions).inst_opcode <> PHI ==> EL r closing.bb_instructions = _`,
       `(EL old_r oc.bb_instructions).inst_opcode <> PHI ==> EL (c oc.bb_label old_r) (B oc).bb_instructions = _`] >>
    POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `r = c oc.bb_label old_r` by metis_tac[fn_inst_ids_distinct_position_unique,wf_function_def] >>
  qpat_assum `closing = B oc` (fn th => PURE_REWRITE_TAC [th]) >>
  qexistsl_tac [`B oa`,`c oa.bb_label a`,`MAP B om`,`v`] >>
  mp_tac (Q.INST [`r` |-> `old_r`, `r'` |-> `r`, `a'` |-> `c oa.bb_label a`] phi_restore_geometry) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, REFL_TAC]) >> strip_tac >>
  conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> conj_tac
  >- (match_mp_tac (Q.INST [`r` |-> `old_r`, `r'` |-> `r`, `a'` |-> `c oa.bb_label a`]
        phi_restore_confined) >> rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, REFL_TAC]) >>
  match_mp_tac (Q.INST [`r` |-> `old_r`, `r'` |-> `r`] phi_restore_redefined) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* What AffineFolding does to one instruction, as the restore carry reads it:
   sccp_window_rewrite with the operand clause widened by the one new name, the
   effective base of a name the source instruction reads. *)
Overload "af_window_rewrite"[local] = ``
  \fn (D:string set) i j. j.inst_outputs = i.inst_outputs /\
    (!w. MEM (Var w) j.inst_operands ==>
         MEM (Var w) i.inst_operands \/
         ?gn u target. MEM (Var u) i.inst_operands /\
           (!x. MEM x (fn_insts gn) ==>
                MEM x (fn_insts fn) \/ MEM x (fn_insts (af_transform_function fn))) /\
           af_effective_base (dfg_build_function gn) {} (Var u) target = Var w) /\
    (j.inst_opcode = DALLOCA <=> i.inst_opcode = DALLOCA) /\
    (j.inst_opcode = SETFMP <=> i.inst_opcode = SETFMP) /\
    (i.inst_opcode = SETFMP ==> j = i) /\
    (is_terminator i.inst_opcode ==>
       !dst. MEM dst (extend_window_targets j) ==>
             MEM dst (extend_window_targets i))``

Theorem af_restore_instruction[local]:
  af_inst_image fn i t ==>
  af_window_rewrite fn D i t
Proof
  strip_tac >>
  qpat_x_assum `t = af_transform_inst _ _ i` (mp_tac o MATCH_MP af_ptr_inst_cases) >>
  disch_then (DISJ_CASES_THEN2 SUBST1_TAC
    (Q.X_CHOOSE_THEN `src` (Q.X_CHOOSE_THEN `goal_base` strip_assume_tac))) >- simp[] >>
  simp[is_terminator_def] >> rpt strip_tac >>
  `?u. src = Var u` by
    (CCONTR_TAC >> gvs[] >>
     mp_tac (Q.INST [`P` |-> `\op. !u. op <> Var u`] af_effective_base_property |>
       Q.SPECL [`dfg_build_function cur`,`{}:num set`,`src:operand`,`goal_base:operand`] |>
       BETA_RULE) >>
     simp[] >> metis_tac[]) >>
  metis_tac[]
QED

(* AffineFolding maps each block's instructions in place and inserts none. *)
Theorem af_transform_function_position_alignment:
  position_alignment (af_window_rewrite fn) (\D i. F) (\l n. n) D fn
    (affineFoldingDefs$af_transform_function fn)
Proof
  simp[position_alignment_def] >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`fn.fn_blocks`, `(af_transform_function fn).fn_blocks`,
    `\b t. t.bb_label = b.bb_label /\
           LIST_REL (af_inst_image fn) b.bb_instructions t.bb_instructions`, `l`]
    branchOptCheckProofsTheory.lookup_block_LIST_REL) >>
  simp[af_transform_blocks, LIST_REL_EL_EQN] >> strip_tac >>
  gen_tac >> disch_tac >> irule (BETA_RULE af_restore_instruction) >> metis_tac[]
QED

(* On a path from the restore that does not write the effective base, no
   position reads the name the base was found from.  R8 gives ssa_form. *)
Theorem af_effective_base_redefined_before_use:
  wf_function fn /\ ssa_form fn /\
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v}) /\
  (!x. MEM x (fn_insts gn) ==>
       MEM x (fn_insts fn) \/ MEM x (fn_insts (af_transform_function fn))) /\
  af_effective_base (dfg_build_function gn) {} (Var u) target = Var w /\
  w IN pointer_derived_vars fn {v} /\
  RTC (inl_restore_unwritten_edge fn w) (closing.bb_label,SUC r) (lbl,k) /\
  lookup_block lbl fn.fn_blocks = SOME b /\ k < LENGTH b.bb_instructions ==>
  ~MEM (Var u) (EL k b.bb_instructions).inst_operands
Proof
  strip_tac >>
  qabbrev_tac `edge = \a b. ?i v l.
    MEM i (fn_insts fn) /\ b = Var v /\ MEM v i.inst_outputs /\
    (i.inst_opcode = ASSIGN /\ i.inst_operands = [a] \/
     i.inst_opcode = ADD /\ ~is_lit_op a /\
       (i.inst_operands = [a; Lit l] \/ i.inst_operands = [Lit l; a]) \/
     i.inst_opcode = SUB /\ ~is_lit_op a /\ i.inst_operands = [a; Lit l])` >>
  qabbrev_tac `link = \x y. ?prod.
    MEM prod (fn_insts fn) /\ MEM x prod.inst_outputs /\
    is_pointer_preserving_op prod.inst_opcode /\ MEM (Var y) prod.inst_operands` >>
  `!a y. edge a y ==> ?x. y = Var x` by simp[Abbr `edge`, PULL_EXISTS] >>
  `!x y. edge (Var y) (Var x) ==> link x y` by
    (rw[Abbr `edge`, Abbr `link`] >> qexists_tac `i` >>
     simp[is_pointer_preserving_op_def]) >>
  `!z. RTC edge (Var w) z ==> ?p. z = Var p /\ RTC link p w` by
    (ho_match_mp_tac relationTheory.RTC_ALT_RIGHT_INDUCT >>
     simp[] >> rpt strip_tac >> metis_tac[relationTheory.RTC_RULES]) >>
  `RTC link u w` by
    (mp_tac (Q.SPECL [`fn`, `gn`, `{}:num set`, `Var u`, `target`]
       af_effective_base_chain) >>
     qpat_assum `Abbrev (edge = _)` (fn th =>
       simp[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
     disch_then (fn th => qpat_assum `!z. RTC edge (Var w) z ==> _`
       (strip_assume_tac o C MATCH_MP th)) >> fs[]) >>
  `!x y i. link x y /\ MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==>
      MEM (Var y) i.inst_operands` by
    (rw[Abbr `link`] >> metis_tac[ssa_unique_output]) >>
  `!x y. link x y /\ y IN pointer_derived_vars fn {v} ==>
     x IN pointer_derived_vars fn {v}` by
    (rw[Abbr `link`] >> irule lowerDloadPtrClosureTheory.pointer_derived_vars_edge >>
     simp[] >> qexistsl_tac [`prod`, `y`] >> simp[]) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `closing` |-> `closing`, `r` |-> `r`,
    `D` |-> `pointer_derived_vars fn {v}`, `link` |-> `link:string -> string -> bool`,
    `w` |-> `w`, `lbl` |-> `lbl`, `u` |-> `u`, `k` |-> `k`, `b` |-> `b`]
    inl_restore_links_redefined_before_use) >>
  asm_rewrite_tac[]
QED

Theorem af_restore_slot_carry[local]:
  t = af_transform_inst dfg info i /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} ==>
  ^(nb ``^restore_slot_carry fn g v i t``)
Proof
  strip_tac >> drule af_ptr_inst_cases >>
  disch_then (DISJ_CASES_THEN2 SUBST_ALL_TAC strip_assume_tac)
  >- metis_tac[SUBSET_DEF] >>
  simp[MEM]
QED

Triviality af_restore_confined:
  wf_function fn /\ wf_function g /\ ^(nb ``^phi_window fn oa a om oc r v``) /\
  inl_restore_confined fn oa a om oc r /\
  g.fn_blocks = MAP B fn.fn_blocks /\
  (!b d. MEM b fn.fn_blocks /\ MEM d fn.fn_blocks ==> (B b = B d <=> b = d)) /\
  (!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label g.fn_blocks = SOME (B b) /\
    LENGTH (B b).bb_instructions = LENGTH b.bb_instructions) /\
  position_alignment (af_window_rewrite fn) (\D i. F) (\l n. n) D fn g /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} ==>
  inl_restore_confined g (B oa) a (MAP B om) (B oc) r
Proof
  strip_tac >>
  `!b k. MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions ==>
    af_window_rewrite fn D (EL k b.bb_instructions) (EL k (B b).bb_instructions)` by
    (rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
     `lookup_block b.bb_label fn.fn_blocks = SOME b` by simp[wf_lookup_block] >>
     qpat_assum `position_alignment _ _ _ _ _ _`
       (mp_tac o Q.SPECL [`b.bb_label`, `b`, `(B:basic_block -> basic_block) b`] o BETA_RULE o REWRITE_RULE [position_alignment_def]) >>
     impl_tac >- (simp[] >> metis_tac[]) >>
     disch_then (mp_tac o Q.SPEC `k` o CONJUNCT1 o CONJUNCT2) >> simp[]) >>
  PURE_REWRITE_TAC[inl_restore_confined_at_positions] >> qexists_tac `v` >>
  conj_tac
  >- (`af_window_rewrite fn D (EL a oa.bb_instructions) (EL a (B oa).bb_instructions)` by
        metis_tac[] >> RULE_ASSUM_TAC BETA_RULE >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `?d. b = B d /\ MEM d fn.fn_blocks` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >> qpat_x_assum `b = B d` SUBST_ALL_TAC >>
  `k < LENGTH d.bb_instructions /\ w IN pointer_derived_vars fn {v}` by metis_tac[SUBSET_DEF] >>
  `?u. u IN pointer_derived_vars fn {v} /\
       MEM (Var u) (EL k d.bb_instructions).inst_operands` by
    (qpat_assum `!b k. _ ==> af_window_rewrite _ _ _ _` (qspecl_then [`d`,`k`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (mp_tac o CONJUNCT1 o CONJUNCT2 o BETA_RULE) >>
     disch_then (qspec_then `w` mp_tac) >>
     asm_rewrite_tac[] >> strip_tac >- metis_tac[] >>
     rename1 `af_effective_base (dfg_build_function gn) {} (Var u) target = Var w` >>
     mp_tac (Q.INST [`fn` |-> `fn`, `gn` |-> `gn`, `roots` |-> `{v}:string set`,
       `src` |-> `Var u`, `seen` |-> `{}:num set`, `target` |-> `target`,
       `w` |-> `w`] af_effective_base_derived) >>
     simp[] >> disch_tac >> qexists_tac `u` >> simp[]) >>
  pop_assum strip_assume_tac >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_confined_reader_position >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac) >- simp[] >>
  DISJ2_TAC >>
  mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `g`, `oa` |-> `oa`, `oc` |-> `oc`,
    `om` |-> `om`, `B` |-> `B:basic_block -> basic_block`, `d` |-> `d`,
    `a` |-> `a`, `r` |-> `r`, `i` |-> `k`, `D` |-> `D`,
    `rewrite` |-> `af_window_rewrite fn`, `inserted` |-> `\(D:string set) (i:instruction). F`,
    `c` |-> `\(l:string) (n:num). n`] makeSsaRestoreCarryScratchTheory.position_alignment_restore_interior) >>
  BETA_TAC >> impl_tac >- (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> metis_tac[]) >>
  strip_tac >>
  irule (DISCH_ALL (snd (EQ_IMP_RULE (UNDISCH (Q.INST [`fn` |-> `g`]
    makeSsaRestoreCarryScratchTheory.restore_interior_position))))) >>
  simp[EVERY_MAP, EVERY_MEM] >> conj_tac
  >- (qexists_tac `g` >> simp[MEM_MAP] >> fs[EVERY_MEM] >> rpt conj_tac
      >- (gen_tac >> disch_tac >> rename1 `MEM x om` >> qexists_tac `x` >> simp[])
      >- (qexists_tac `oc` >> simp[]) >> qexists_tac `oa` >> simp[]) >>
  `inl_restore_inside oa a om oc r d k <=>
   inl_restore_inside (B oa) a (MAP B om) (B oc) r (B d) k` by
    (irule o2RestoreInterfaceScratchTheory.restore_inside_at_rank >>
     PURE_REWRITE_TAC[MEM_MAP] >> asm_rewrite_tac[] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality af_restore_redefined:
  g = af_transform_function fn /\ wf_function fn /\ wf_function g /\
  ssa_form fn /\ fn_labels g = fn_labels fn /\
  position_alignment (af_window_rewrite fn) (\D i. F) (\l n. n) D fn g /\
  MEM oc fn.fn_blocks /\ r < LENGTH oc.bb_instructions /\
  (EL r oc.bb_instructions).inst_opcode = SETFMP /\ tc.bb_label = oc.bb_label /\
  inl_restore_redefined_before_use fn oc r (pointer_derived_vars fn {v}) /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} ==>
  inl_restore_redefined_before_use g tc r (pointer_derived_vars g {v})
Proof
  strip_tac >> PURE_REWRITE_TAC[inl_restore_redefined_before_use_at_positions] >>
  rpt gen_tac >> strip_tac >>
  `w IN pointer_derived_vars fn {v}` by metis_tac[SUBSET_DEF] >>
  `?old. lookup_block lbl fn.fn_blocks = SOME old` by
    metis_tac[fn_labels_def,lookup_block_labels_agree,optionTheory.IS_SOME_EXISTS] >>
  pop_assum strip_assume_tac >>
  `!l old out. lookup_block l fn.fn_blocks = SOME old /\
               lookup_block l g.fn_blocks = SOME out ==>
               LENGTH out.bb_instructions = LENGTH old.bb_instructions` by
    (rpt strip_tac >>
     mp_tac (Q.SPECL [`fn.fn_blocks`, `(af_transform_function fn).fn_blocks`,
       `\b t. t.bb_label = b.bb_label /\
              LIST_REL (af_inst_image fn) b.bb_instructions t.bb_instructions`, `l`]
       branchOptCheckProofsTheory.lookup_block_LIST_REL) >>
     simp[af_transform_blocks, LIST_REL_EL_EQN] >>
     qpat_assum `g = af_transform_function fn` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
     strip_tac >> fs[]) >>
  `k < LENGTH old.bb_instructions` by metis_tac[] >>
  mp_tac (Q.INST [`T1` |-> `\i j. !dst. MEM dst (extend_window_targets j) ==> MEM dst (extend_window_targets i)`,
    `rewrite` |-> `af_window_rewrite fn`, `inserted` |-> `\(D:string set) (i:instruction). F`,
    `cursor` |-> `\(l:string) (n:num). n`, `closing` |-> `oc`, `r'` |-> `r`, `v` |-> `w`]
    makeSsaRestoreCarryScratchTheory.position_alignment_path_premises_targets) >>
  BETA_TAC >> impl_tac >-
    (asm_rewrite_tac[] >> conj_tac
     >- metis_tac[] >>
     simp[]) >>
  strip_tac >>
  `RTC (inl_restore_unwritten_edge g w) (oc.bb_label,SUC r) (lbl,k)` by
    (qpat_assum `tc.bb_label = oc.bb_label` (fn th =>
       qpat_assum `RTC _ (tc.bb_label,_) _` (ACCEPT_TAC o PURE_REWRITE_RULE [th]))) >>
  `RTC (inl_restore_unwritten_edge fn w) (oc.bb_label,SUC r) (lbl,k)` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `g`, `v` |-> `w`, `n` |-> `w`,
      `c` |-> `oc.bb_label`, `h` |-> `lbl`, `source` |-> `old`, `target` |-> `b`,
      `j` |-> `k`, `j'` |-> `k`, `r` |-> `r`, `r'` |-> `r`,
      `cursor` |-> `\(l:string) (n:num). n`]
      makeSsaRestoreCarryScratchTheory.restore_unwritten_path_pullback_targets) >>
     BETA_TAC >> fs[]) >>
  qpat_assum `position_alignment _ _ _ _ _ _`
    (mp_tac o Q.SPECL [`lbl`, `old`, `b`] o BETA_RULE o REWRITE_RULE [position_alignment_def]) >>
  impl_tac >- simp[] >>
  disch_then (mp_tac o Q.SPEC `k` o CONJUNCT1 o CONJUNCT2) >>
  impl_tac >- simp[] >>
  disch_then (mp_tac o Q.SPEC `w` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) >>
  CCONTR_TAC >> fs[] >>
  qpat_x_assum `MEM (Var w) (EL k b.bb_instructions).inst_operands ==> _` drule >> strip_tac
  >- metis_tac[inl_restore_redefined_before_use_at_positions] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `gn` |-> `gn`, `closing` |-> `oc`, `r` |-> `r`,
    `v` |-> `v`, `u` |-> `u`, `target` |-> `target`, `w` |-> `w`,
    `lbl` |-> `lbl`, `k` |-> `k`, `b` |-> `old`]
    af_effective_base_redefined_before_use) >>
  asm_rewrite_tac[]
QED

(* AffineFolding at positions 4 and 15. *)
Theorem af_transform_function_o2_restore_discipline:
  ^(transform_keep ``[3; 14]`` ``T``
      ``affineFoldingDefs$af_transform_function fn``)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_at_def] >>
  `ssa_form fn` by
    (qpat_assum `MEM j [3; 14]` (strip_assume_tac o SIMP_RULE list_ss [MEM]) >>
     gvs[o2_fn_row_djmp_inv_def, o2_fn_row_def, MEM, wf_ssa_def]) >>
  qabbrev_tac `g = af_transform_function fn` >>
  `wf_function g /\ fn_labels g = fn_labels fn` by
    simp[Abbr `g`, affineFoldingProofsTheory.af_preserves_wf_function,
         fn_labels_def, af_transform_function_labels] >>
  `position_alignment (af_window_rewrite fn) (\D i. F) (\l n. n) {} fn g` by
    simp[Abbr `g`, af_transform_function_position_alignment] >>
  qabbrev_tac `B = \b. THE (lookup_block b.bb_label g.fn_blocks)` >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  qpat_x_assum `B = _` kall_tac >>
  `!b. MEM b fn.fn_blocks ==>
     LENGTH (B b).bb_instructions = LENGTH b.bb_instructions /\
     !k. k < LENGTH b.bb_instructions ==>
       af_inst_image fn (EL k b.bb_instructions) (EL k (B b).bb_instructions)` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.SPEC `fn` af_transform_blocks) >>
     qpat_assum `g = af_transform_function fn` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
     qpat_assum `g.fn_blocks = MAP B fn.fn_blocks` (fn th => PURE_REWRITE_TAC[th]) >>
     simp_tac (srw_ss()) [LIST_REL_EL_EQN, EL_MAP] >>
     strip_tac >> metis_tac[MEM_EL]) >>
  `MEM (HD fn.fn_blocks) fn.fn_blocks` by
    (Cases_on `fn.fn_blocks` >> fs[wf_function_def,fn_has_entry_def]) >>
  `?oc. closing = B oc /\ MEM oc fn.fn_blocks` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >> qpat_x_assum `closing = B oc` SUBST_ALL_TAC >>
  `r < LENGTH oc.bb_instructions` by metis_tac[] >>
  `af_window_rewrite fn {} (EL r oc.bb_instructions) (EL r (B oc).bb_instructions)` by
    (irule (BETA_RULE af_restore_instruction) >> metis_tac[]) >>
  `(EL r oc.bb_instructions).inst_opcode = SETFMP` by metis_tac[] >>
  qpat_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`oc`,`r`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (Q.X_CHOOSE_THEN `oa` (Q.X_CHOOSE_THEN `a` (Q.X_CHOOSE_THEN `om`
    (Q.X_CHOOSE_THEN `v` (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac th))))) >>
  `MEM (EL a oa.bb_instructions) (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  `pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v}` by
    (mp_tac (Q.INST [`roots` |-> `{v}:string set`, `fn` |-> `fn`] af_ptr_closure) >>
     simp[] >> impl_tac >- metis_tac[MEM] >>
     qpat_assum `g = af_transform_function fn` (fn th => REWRITE_TAC[GSYM th]) >> simp[]) >>
  qexistsl_tac [`(B:basic_block -> basic_block) oa`,`a`,`MAP B om`,`v`] >>
  conj_tac
  >- (mp_tac restore_geometry_in_place >> impl_tac >-
      (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac])
       >- (rpt strip_tac >> metis_tac[]) >>
       rpt gen_tac >> strip_tac >> rename1 `k < LENGTH b.bb_instructions` >>
       qpat_assum `!b. _ ==> LENGTH _ = _ /\ !k. _ ==> af_inst_image fn _ _`
         (drule_then (fn th => qpat_assum `k < LENGTH b.bb_instructions`
            (strip_assume_tac o MATCH_MP (Q.SPEC `k` (CONJUNCT2 th))))) >>
       irule af_restore_slot_carry >> metis_tac[]) >>
      DISCH_THEN ACCEPT_TAC) >>
  conj_tac
  >- (mp_tac (Q.INST [`D` |-> `{}:string set`] af_restore_confined) >>
      impl_tac >- (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> metis_tac[]) >>
      DISCH_THEN ACCEPT_TAC) >>
  mp_tac (Q.INST [`tc` |-> `(B:basic_block -> basic_block) oc`, `D` |-> `{}:string set`]
    af_restore_redefined) >>
  impl_tac >- (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> metis_tac[]) >>
  DISCH_THEN ACCEPT_TAC
QED

(* AlgebraicOptimization at positions 5 and 16.  ir_supply_inst_ok: the
   ok_supply_steps clause of the prefix's hypotheses, asked at every
   position. *)
val ao_restore_slots = subst [“ao_pairing fn g” |-> “c:string -> num -> num”]
  (snd (dest_conj (snd (dest_imp (concl o2AlgebraicAlignmentScratchTheory.ao_position_alignment)))));
val ao_restore_geometry = Q.INST [`ta` |-> `(B:basic_block -> basic_block) oa`,`tc` |-> `(B:basic_block -> basic_block) oc`,
  `tm` |-> `MAP (B:basic_block -> basic_block) om`,`n` |-> `v:string`] makeSsaRestoreCarryScratchTheory.restore_window_geometry_insert;
val ao_restore_prems = strip_conj (snd (dest_conj (fst (dest_imp (concl ao_restore_geometry)))));
val [ao_restore_writer,ao_restore_phi,ao_restore_opcode] = List.drop (ao_restore_prems,16);
val ao_restore_case = nb ``wf_function fn /\ wf_function g /\ ssa_form g /\ fn_labels g = fn_labels fn /\
  B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) /\ a' = c oa.bb_label a /\ r' = c oc.bb_label r /\
  ^phi_window fn oa a om oc r v /\ inl_restore_confined fn oa a om oc r /\
  inl_restore_redefined_before_use fn oc r (pointer_derived_vars fn {v}) /\
  ^(list_mk_conj (List.take (List.drop (ao_restore_prems,3),6))) /\
  D = pointer_derived_vars fn {v} /\ position_alignment R (ao_inserted fn) c D fn g /\ ^ao_restore_slots /\
  pointer_derived_vars g {v} SUBSET D /\ (!w. w IN D ==> MEM w (fn_ir_vars fn)) /\
  (!i j. R D i j ==> MEM i (fn_insts fn) /\ j.inst_outputs = i.inst_outputs) /\
  (!i j w. R D i j /\ w IN D /\ MEM (Var w) j.inst_operands ==> MEM (Var w) i.inst_operands) /\
  (!i j. R D i j /\ is_terminator i.inst_opcode ==>
       j.inst_opcode = i.inst_opcode /\ extend_window_targets i = extend_window_targets j) /\
  (!i out. R D i out /\ MEM out.inst_opcode [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
     INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI] ==> i.inst_opcode = out.inst_opcode)``;

Triviality ao_restore_positions:
  ^ao_restore_case ==> ^(list_mk_conj (List.take (ao_restore_prems,16)))
Proof
  strip_tac >> drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  qpat_x_assum `B = _` kall_tac >>
  `!b i k. MEM b fn.fn_blocks /\ i < k /\ k < LENGTH b.bb_instructions ==>
      c b.bb_label i < c b.bb_label k` by
    (qpat_assum `position_alignment R _ c D fn g` (mp_tac o REWRITE_RULE [position_alignment_def]) >>
     metis_tac[wf_lookup_block]) >>
  `!b. MEM b fn.fn_blocks ==> (MEM (B b) (MAP B om) <=> MEM b om)` by
    (qpat_assum `EVERY _ om` mp_tac >> qpat_assum `!b d. _ ==> (B b = B d <=> _)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[MEM_MAP,EVERY_MEM] >> metis_tac[]) >>
  `MEM (HD fn.fn_blocks) fn.fn_blocks` by
    (qpat_assum `wf_function fn` (mp_tac o REWRITE_RULE [wf_function_def,fn_has_entry_def]) >>
     Cases_on `fn.fn_blocks` >> simp[]) >>
  qpat_x_assum `g.fn_blocks = MAP B fn.fn_blocks` kall_tac >>
  qpat_assum `EVERY _ om` (assume_tac o SIMP_RULE bool_ss [EVERY_MEM,BETA_THM]) >>
  ASM_REWRITE_TAC[] >> rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC)
  >~ [`EVERY _ (MAP B om)`] >- (simp[EVERY_MAP,EVERY_MEM] >> metis_tac[])
  >~ [`MAP _ (MAP B om) = _`] >- (simp[MAP_MAP_o,MAP_EQ_f] >> metis_tac[])
  >~ [`B oa <> B oc ==> _`] >-
    (simp[] >> qpat_assum `oa <> oc ==> ~MEM (HD fn.fn_blocks) _ /\ _` mp_tac >> simp[NoAsms])
  >> metis_tac[]
QED

Triviality ao_restore_writer_exclusion:
  ^ao_restore_case ==> ^ao_restore_writer
Proof
  strip_tac >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  `MEM (B oa) g.fn_blocks` by metis_tac[] >>
  qx_genl_tac [`dst`,`k`] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  disch_tac >>
  `MEM v (EL a' (B oa).bb_instructions).inst_outputs` by
    (qpat_assum `(EL a' (B oa).bb_instructions).inst_outputs = [v]` (fn th => simp[NoAsms,th])) >>
  mp_tac (Q.SPECL [`g`,`(B:basic_block -> basic_block) oa`,`a':num`,`dst`,`k:num`,`v:string`]
    removeUnusedProofsTheory.ssa_form_position) >>
  impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  qpat_assum `dst <> B oa \/ k <> a'` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]
QED

Triviality ao_restore_phi_exclusion:
  ^ao_restore_case ==> ^ao_restore_phi
Proof
  strip_tac >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  qx_genl_tac [`dst`,`k`,`w`] >> strip_tac >>
  `?src. MEM src fn.fn_blocks /\ dst = B src` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >>
  qpat_assum `position_alignment R _ c D fn g` (fn th =>
    mp_tac (Q.INST [`l` |-> `src.bb_label`,`b` |-> `src`,`t` |-> `dst`,`k` |-> `k:num`]
      (PART_MATCH (hd o strip_conj o fst o dest_imp) position_alignment_source (concl th)))) >>
  impl_tac >- (rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >> metis_tac[wf_lookup_block]) >>
  qpat_assum `(EL k dst.bb_instructions).inst_opcode = PHI` (fn th =>
    CONV_TAC (LAND_CONV (SIMP_CONV (srw_ss()) [th,o2AlgebraicAlignmentScratchTheory.ao_inserted_def]))) >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  `w IN D` by metis_tac[SUBSET_DEF] >>
  `(EL i src.bb_instructions).inst_opcode = PHI` by
    (qpat_assum `!i out. R D i out /\ MEM _ _ ==> _` (qspecl_then [`EL i src.bb_instructions`,`EL k dst.bb_instructions`] mp_tac) >>
     qpat_assum `R D _ _` (fn rel =>
       qpat_assum `(EL k dst.bb_instructions).inst_opcode = PHI` (fn th => simp[NoAsms,rel,th]))) >>
  mp_tac (Q.INST [`opening` |-> `oa`,`mids` |-> `om`,`closing` |-> `oc`,`j` |-> `a:num`,
     `w` |-> `w:string`] (INST [mk_var ("i", “:instruction”) |-> “EL (i:num) (src:basic_block).bb_instructions”]
       o2_restore_window_phi_no_read)) >>
  qpat_assum `D = pointer_derived_vars fn {v}` (fn th =>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM th]) >> PURE_REWRITE_TAC [GSYM th]) >>
  impl_tac >- (rpt conj_tac >> TRY (FIRST_ASSUM (FIRST o map ACCEPT_TAC o CONJUNCTS)) >>
    metis_tac[EL_MEM,MEM_fn_insts]) >>
  qpat_assum `!i j w. R D i j /\ _ ==> _`
    (qspecl_then [`EL i src.bb_instructions`,`EL k dst.bb_instructions`,`w`] mp_tac) >>
  qpat_assum `R D _ _` mp_tac >> qpat_assum `w IN D` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]
QED

Triviality ao_restore_protected_origin:
  ^ao_restore_case ==> ^ao_restore_opcode
Proof
  strip_tac >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  qpat_x_assum `B = _` kall_tac >>
  `!b k. MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions ==>
      c b.bb_label k < LENGTH (B b).bb_instructions` by
    (qpat_assum `position_alignment R _ c D fn g` (mp_tac o REWRITE_RULE [position_alignment_def]) >>
     metis_tac[wf_lookup_block]) >>
  `!b i k. MEM b fn.fn_blocks /\ i < k /\ k < LENGTH b.bb_instructions ==>
      c b.bb_label i < c b.bb_label k` by
    (qpat_assum `position_alignment R _ c D fn g` (mp_tac o REWRITE_RULE [position_alignment_def]) >>
     metis_tac[wf_lookup_block]) >>
  `!b. MEM b fn.fn_blocks ==> bb_well_formed b /\ bb_well_formed (B b)`
    by metis_tac[wf_function_def] >>
  `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions /\
     is_terminator (EL (c b.bb_label i) (B b).bb_instructions).inst_opcode ==>
     is_terminator (EL i b.bb_instructions).inst_opcode` by
    (rpt gen_tac >> strip_tac >>
     `c b.bb_label i < LENGTH (B b).bb_instructions /\
      bb_well_formed b /\ bb_well_formed (B b)` by metis_tac[] >>
     `c b.bb_label i = PRE (LENGTH (B b).bb_instructions)` by metis_tac[bb_well_formed_def] >>
     `c b.bb_label (LENGTH b.bb_instructions - 1) = LENGTH (B b).bb_instructions - 1` by
       (qpat_assum `!l b t. _ ==> c l (LENGTH b.bb_instructions) = _ /\ _`
          (qspecl_then [`b.bb_label`,`b`,`B b`] mp_tac) >>
        impl_tac >- metis_tac[wf_lookup_block] >> simp[NoAsms]) >>
     `b.bb_instructions <> [] /\ is_terminator (LAST b.bb_instructions).inst_opcode`
       by metis_tac[bb_well_formed_def] >>
     `i = LENGTH b.bb_instructions - 1` by
       (Cases_on `i = LENGTH b.bb_instructions - 1` >> ASM_REWRITE_TAC[] >>
        `i < LENGTH b.bb_instructions - 1` by
          (qpat_assum `i < LENGTH b.bb_instructions` mp_tac >>
           qpat_assum `i <> LENGTH b.bb_instructions - 1` mp_tac >> decide_tac) >>
        `c b.bb_label i < c b.bb_label (LENGTH b.bb_instructions - 1)` by
          (qpat_assum `!b i k. _ ==> c b.bb_label i < c b.bb_label k` match_mp_tac >> simp[]) >>
        qpat_assum `c b.bb_label i = PRE _` (mp_tac o REWRITE_RULE [arithmeticTheory.PRE_SUB1]) >>
        qpat_assum `c b.bb_label (LENGTH b.bb_instructions - 1) = _` mp_tac >>
        qpat_assum `c b.bb_label i < c b.bb_label (LENGTH b.bb_instructions - 1)` mp_tac >> decide_tac) >>
     map_every (C qpat_assum mp_tac) [`is_terminator (LAST b.bb_instructions).inst_opcode`,
       `i = LENGTH b.bb_instructions - 1`,`b.bb_instructions <> []`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[LAST_EL,arithmeticTheory.PRE_SUB1]) >>
  `!t k. MEM t g.fn_blocks /\ k < LENGTH t.bb_instructions ==>
      ao_inserted fn D (EL k t.bb_instructions) \/
      ?b i. MEM b fn.fn_blocks /\ t = B b /\ i < LENGTH b.bb_instructions /\
        k = c b.bb_label i /\ R D (EL i b.bb_instructions) (EL k t.bb_instructions)` by
    (rpt gen_tac >> strip_tac >>
     `?b. MEM b fn.fn_blocks /\ t = B b` by metis_tac[MEM_MAP] >> pop_assum strip_assume_tac >>
     `lookup_block b.bb_label fn.fn_blocks = SOME b /\ lookup_block b.bb_label g.fn_blocks = SOME t`
       by metis_tac[wf_lookup_block] >>
     qpat_assum `position_alignment R _ c D fn g` (fn th =>
       mp_tac (Q.INST [`l` |-> `b.bb_label`,`k` |-> `k:num`]
         (PART_MATCH (hd o strip_conj o fst o dest_imp) position_alignment_source (concl th)))) >>
     impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (DISJ_CASES_THEN2 (fn th => disj1_tac >> ACCEPT_TAC th) (qx_choose_then `i` strip_assume_tac)) >>
     disj2_tac >> qexistsl_tac [`b`,`i`] >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  `!b. MEM b fn.fn_blocks ==> (MEM (B b) (MAP B om) <=> MEM b om)` by
    (qpat_assum `EVERY _ om` mp_tac >> qpat_assum `!b d. _ ==> (B b = B d <=> _)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[MEM_MAP,EVERY_MEM] >> metis_tac[]) >>
  `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions ==>
     (b = oc <=> B b = B oc) /\ (b = oc /\ i = r <=> B b = B oc /\ c b.bb_label i = r') /\
     (^(nb ``^phi_region oa a om oc r b (i:num)``) <=>
      ^(nb ``^phi_region ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r' (B b) ((c:string -> num -> num) b.bb_label i)``))` by
    (rpt gen_tac >> strip_tac >>
     `(b = oa ==> (a < i <=> a' < c b.bb_label i)) /\
      (b = oc ==> (i <= r <=> c b.bb_label i <= r') /\ (i = r <=> c b.bb_label i = r'))` by
       (ASM_REWRITE_TAC[] >> metis_tac[arithmeticTheory.LESS_CASES,
         DECIDE “x < y:num ==> ~(y <= x) /\ x <> y”,arithmeticTheory.LESS_OR_EQ]) >>
     conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
     match_mp_tac makeSsaRestoreCarryScratchTheory.restore_window_region_at_rank >> metis_tac[]) >>
  qx_genl_tac [`dst`,`k`] >> strip_tac >>
  qpat_assum `!t k. MEM t g.fn_blocks /\ k < _ ==> _` (qspecl_then [`dst`,`k:num`] mp_tac) >>
  impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2 ASSUME_TAC (qx_choosel_then [`src`,`i`] strip_assume_tac))
  >- (disj1_tac >> qpat_assum `ao_inserted fn D (EL k dst.bb_instructions)` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> simp[o2AlgebraicAlignmentScratchTheory.ao_inserted_def]) >>
  Cases_on `MEM (EL k dst.bb_instructions).inst_opcode
    [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
     INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; JMP; JNZ; DJMP]` >>
  TRY (disj1_tac >> FIRST_ASSUM ACCEPT_TAC) >> disj2_tac >>
  qexistsl_tac [`src`,`i:num`] >>
  qpat_x_assum `dst = B src` SUBST_ALL_TAC >> qpat_x_assum `k = c _ _` SUBST_ALL_TAC >>
  qpat_assum `!b i. _ ==> (b = oc <=> _) /\ _` (qspecl_then [`src`,`i:num`] mp_tac) >>
  impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> strip_tac >>
  rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >>
  IF_CASES_TAC
  >- (`is_terminator (EL i src.bb_instructions).inst_opcode` by
        (first_x_assum match_mp_tac >> fs[MEM,is_terminator_def]) >>
      metis_tac[]) >>
  qpat_assum `!i out. R D i out /\ MEM _ _ ==> _` match_mp_tac >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  qpat_assum `MEM _ (DALLOCA::_)` mp_tac >>
  qpat_assum `~MEM _ [JMP;JNZ;DJMP]` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> tautLib.TAUT_TAC
QED

Triviality ao_restore_confinement:
  ^ao_restore_case /\ ^(nb ``^phi_window g ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r' v``) ==>
  inl_restore_confined g (B oa) a' (MAP B om) (B oc) r'
Proof
  disch_then (CONJUNCTS_THEN2 (fn th => assume_tac th >> strip_assume_tac th) ASSUME_TAC) >>
  `partition_alignment R (ao_inserted fn) c (\l i. F) (\l i. F) D fn g`
    by metis_tac[position_alignment_partition] >>
  match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`oa` |-> `oa`,`om` |-> `om`,`oc` |-> `oc`,
      `a` |-> `a:num`,`r` |-> `r:num`,`v` |-> `v:string`,`cursor` |-> `c`,`rewrite` |-> `R`,
      `inserted` |-> `ao_inserted fn`,`dropped` |-> `\l i. F`] makeSsaRestoreCarryScratchTheory.restore_confined_insert) >>
  qpat_assum `D = pointer_derived_vars fn {v}` (fn th =>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM th]) >> PURE_REWRITE_TAC [GSYM th]) >>
  BETA_TAC >> PURE_REWRITE_TAC [NOT_CLAUSES,AND_CLAUSES] >>
  rpt conj_tac >> TRY (FIRST_ASSUM (FIRST o map ACCEPT_TAC o CONJUNCTS)) >>
  qx_genl_tac [`lbl`,`src`,`dst`,`k`,`w`] >> strip_tac >>
  qpat_assum `!l b t. _ ==> c l (LENGTH b.bb_instructions) = _ /\ _`
    (qspecl_then [`lbl`,`src`,`dst`] mp_tac) >>
  impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspecl_then [`k`,`w`] match_mp_tac o List.last o CONJUNCTS) >>
  rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED

Triviality ao_restore_redefinition:
  ^ao_restore_case ==> inl_restore_redefined_before_use g (B oc) r' (pointer_derived_vars g {v})
Proof
  strip_tac >>
  `partition_alignment R (ao_inserted fn) c (\l i. F) (\l i. F) D fn g`
    by metis_tac[position_alignment_partition] >>
  match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`oc` |-> `oc`,`r` |-> `r:num`,
      `cursor` |-> `c`,`rewrite` |-> `R`,`inserted` |-> `ao_inserted fn`,`dropped` |-> `\l i. F`]
    makeSsaRestoreCarryScratchTheory.restore_redefined_insert) >>
  qpat_assum `D = pointer_derived_vars fn {v}` (fn th =>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM th]) >> PURE_REWRITE_TAC [GSYM th]) >>
  BETA_TAC >> PURE_REWRITE_TAC [NOT_CLAUSES,AND_CLAUSES,OR_CLAUSES,IMP_CLAUSES,FORALL_SIMP] >>
  rpt conj_tac >> TRY (FIRST_ASSUM (FIRST o map ACCEPT_TAC o CONJUNCTS))
  >- (qx_genl_tac [`lbl`,`src`,`dst`] >> strip_tac >>
      qpat_assum `!l b t. _ ==> c l (LENGTH b.bb_instructions) = _ /\ _`
        (qspecl_then [`lbl`,`src`,`dst`] mp_tac) >>
      impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
      disch_then (fn th => conj_tac >- ACCEPT_TAC (CONJUNCT1 th) >>
        ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 th))))
  >- (qx_genl_tac [`src`,`dst`] >> disch_tac >>
      qpat_assum `!i j. R D i j ==> MEM i _ /\ _` (qspecl_then [`src`,`dst`] mp_tac) >>
      impl_tac >- FIRST_ASSUM ACCEPT_TAC >> disch_then (ACCEPT_TAC o CONJUNCT2))
  >- (qx_genl_tac [`src`,`dst`,`lbl`] >> strip_tac >>
      qpat_assum `!i j. R D i j /\ is_terminator _ ==> _ /\ _` (qspecl_then [`src`,`dst`] mp_tac) >>
      impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
      disch_then (PURE_ONCE_REWRITE_TAC o single o CONJUNCT2) >>
      FIRST_ASSUM ACCEPT_TAC)
  >- (qx_genl_tac [`out`,`w`] >> strip_tac >>
      qpat_assum `ao_inserted fn D out` mp_tac >>
      qpat_assum `!w. w IN D ==> MEM w (fn_ir_vars fn)` (qspec_then `w` mp_tac) >>
      qpat_assum `w IN D` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
      simp[o2AlgebraicAlignmentScratchTheory.ao_inserted_def] >> metis_tac[MEM]) >>
  qx_genl_tac [`lbl`,`src`,`dst`,`k`,`w`] >> strip_tac >>
  qpat_assum `!l b t. _ ==> c l (LENGTH b.bb_instructions) = _ /\ _`
    (qspecl_then [`lbl`,`src`,`dst`] mp_tac) >>
  impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspecl_then [`k`,`w`] match_mp_tac o List.last o CONJUNCTS) >>
  rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED

fun ao_restore_at_window th = Q.INST [`r` |-> `r0:num`,`r'` |-> `r:num`,`a'` |-> `opening_idx:num`] th;

Theorem ao_transform_function_o2_restore_discipline:
  ^(transform_keep ``[4; 15]``
      ``ir_supply_covers_fn s fn /\ ir_supply_inst_ok s``
      ``FST (algebraicOptDefs$ao_transform_function_supply s fn)``)
Proof
  strip_tac >> rename1 `o2_ptr_ok P fn` >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn` by fs[o1_fn_shape_at_def] >>
  `EVERY o2_label_positions_ok (fn_insts fn)` by metis_tac[o1_fn_shape_at_o2_label_positions_ok] >>
  `ssa_form fn /\ EVERY (\i. i.inst_opcode = ADD ==> ~(?a l. i.inst_operands = [a; Label l])) (fn_insts fn)` by
    (Cases_on `j = 4` >> fs[o2_fn_row_djmp_inv_def, o2_fn_row_def, wf_ssa_def]) >>
  Cases_on `algebraicOptDefs$ao_transform_function_supply s fn` >>
  rename1 `algebraicOptDefs$ao_transform_function_supply s fn = (g,s')` >>
  `wf_function g /\ fn_labels g = fn_labels fn /\ ssa_form g` by
    (drule_all o2WalkAlgebraicBlocksTheory.ao_transform_function_supply_blocks >> strip_tac >>
     conj_tac >- first_assum ACCEPT_TAC >> conj_tac
     >- (qpat_assum `MAP _ g.fn_blocks = MAP _ fn.fn_blocks`
           (mp_tac o AP_TERM ``MAP (FST : string # string list -> string)``) >>
         simp[MAP_MAP_o,combinTheory.o_DEF,fn_labels_def]) >>
     metis_tac[algebraicOptCorrectnessTheory.ao_preserves_ssa_form]) >>
  `EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i) (fn_insts g)` by
    (irule o2WalkAlgebraicTheory.ao_transform_function_supply_inst_shape_o2 >>
     qexistsl_tac [`fn`,`s`,`s'`] >>
     fs[o1_fn_shape_at_def,fn_shape_ok_at_def,fn_inst_wf_def,dretDesugarDefsTheory.no_dret_def,EVERY_MEM] >>
     metis_tac[fn_insts_blocks_MEM,fn_insts_def]) >>
  qabbrev_tac `B = \b. THE (lookup_block b.bb_label g.fn_blocks)` >>
  mp_tac (Q.INST [`g` |-> `g:ir_function`] makeSsaRestoreCarryScratchTheory.restore_aligned_block_map) >>
  impl_tac >- simp[Abbr `B`] >> strip_tac >>
  PURE_REWRITE_TAC [pairTheory.FST] >> rpt gen_tac >> strip_tac >>
  `?oc. MEM oc fn.fn_blocks /\ closing = B oc` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >> qpat_x_assum `closing = B oc` SUBST_ALL_TAC >>
  qabbrev_tac `c = ao_pairing fn g` >>
  `!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label fn.fn_blocks = SOME b /\ lookup_block b.bb_label g.fn_blocks = SOME (B b)`
    by metis_tac[wf_lookup_block] >>
  qabbrev_tac `allD = pointer_derived_vars fn (ptr_roots P fn)` >>
  mp_tac (Q.INST [`P` |-> `P`, `g` |-> `g`, `roots` |-> `ptr_roots P fn`, `D` |-> `allD`] o2AlgebraicAlignmentScratchTheory.ao_position_alignment) >>
  impl_tac >- (simp[Abbr `allD`,FINITE_ptr_roots] >>
    match_mp_tac (Q.INST [`P` |-> `P`,`roots` |-> `ptr_roots P fn`]
      o2AlgebraicAlignmentScratchTheory.ao_comparator_arm_aligned_window) >> simp[FINITE_ptr_roots]) >>
  disch_then (assume_tac o CONJUNCT1) >>
  qpat_assum `position_alignment (ao_image fn) _ (ao_pairing fn g) allD fn g` (fn th =>
    mp_tac (Q.INST [`l` |-> `oc.bb_label`, `b` |-> `oc`, `t` |-> `(B:basic_block -> basic_block) oc`, `k` |-> `r`]
      (PART_MATCH (hd o strip_conj o fst o dest_imp) position_alignment_source (concl th)))) >>
  impl_tac >- (qpat_assum `!b. MEM b fn.fn_blocks ==> lookup_block _ _ = _ /\ _`
    (qspec_then `oc` (strip_assume_tac o C MATCH_MP (ASSUME “MEM oc fn.fn_blocks”))) >>
    rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  qpat_assum `(EL r (B oc).bb_instructions).inst_opcode = SETFMP` (fn th =>
    CONV_TAC (LAND_CONV (SIMP_CONV (srw_ss())
      [th, o2AlgebraicAlignmentScratchTheory.ao_inserted_def,
       GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME “Abbrev (c = ao_pairing fn g)”))]))) >>
  disch_then (qx_choose_then `r0` strip_assume_tac) >>
  `inst_wf (EL r0 oc.bb_instructions)` by metis_tac[fn_inst_wf_def,EL_MEM] >>
  `(EL r0 oc.bb_instructions).inst_opcode = SETFMP` by
    (drule_all o2AlgebraicAlignmentScratchTheory.ao_image_window_opcode >> simp[]) >>
  qpat_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`oc`,`r0`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >>
  disch_then (qx_choosel_then [`oa`,`a`,`om`,`v`]
    (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac th)) >>
  `{v} SUBSET ptr_roots P fn` by
    (simp[ptr_roots_def] >> disj1_tac >> disj2_tac >>
     qexists_tac `EL a oa.bb_instructions` >> simp[inst_output_def] >>
     metis_tac[mem_fn_insts_intro,EL_MEM]) >>
  qabbrev_tac `D = pointer_derived_vars fn {v}` >>
  mp_tac (Q.INST [`P` |-> `P`, `g` |-> `g`, `roots` |-> `{v}:string set`, `D` |-> `D`] o2AlgebraicAlignmentScratchTheory.ao_position_alignment) >>
  impl_tac >- (simp[Abbr `D`] >> match_mp_tac (Q.INST [`P` |-> `P`,`roots` |-> `{v}:string set`]
      o2AlgebraicAlignmentScratchTheory.ao_comparator_arm_aligned_window) >> simp[]) >>
  disch_then (strip_assume_tac o PURE_REWRITE_RULE
    [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME “Abbrev (c = ao_pairing fn g)”))]) >>
  mp_tac (Q.INST [`P` |-> `P`, `roots` |-> `{v}:string set`, `D` |-> `D`] o2AlgebraicAlignmentScratchTheory.ao_image_readers) >>
  impl_tac >- (simp[Abbr `D`] >> match_mp_tac (Q.INST [`P` |-> `P`,`roots` |-> `{v}:string set`]
      o2AlgebraicAlignmentScratchTheory.ao_comparator_arm_aligned_window) >> simp[]) >> strip_tac >>
  `pointer_derived_vars g {v} SUBSET D` by
    (qpat_assum `position_alignment (ao_image fn) _ c D fn g` (fn th =>
       mp_tac (Q.INST [`roots` |-> `{v}:string set`]
         (PART_MATCH (List.last o strip_conj o fst o dest_imp)
           position_alignment_pointer_subset (concl th)))) >>
     ASM_REWRITE_TAC[FINITE_SING] >> impl_tac
     >- (conj_tac >- simp[Abbr `D`] >> simp[o2AlgebraicAlignmentScratchTheory.ao_inserted_def]) >>
     DISCH_THEN (ACCEPT_TAC o REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME “Abbrev (D = pointer_derived_vars fn {v})”))])) >>
  qabbrev_tac `R = \(N:string set) i j. MEM i (fn_insts fn) /\ MEM j (fn_insts g) /\ ao_image fn N i j` >>
  `position_alignment R (ao_inserted fn) c D fn g` by
    (qpat_assum `position_alignment (ao_image fn) _ c D fn g` mp_tac >>
     simp[NoAsms, position_alignment_def, Abbr `R`] >>
     rpt strip_tac >> metis_tac[lookup_block_MEM,EL_MEM,mem_fn_insts_intro]) >>
  `!b k. MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions ==>
      c b.bb_label k < LENGTH (B b).bb_instructions /\
      R D (EL k b.bb_instructions) (EL (c b.bb_label k) (B b).bb_instructions)` by
    (qpat_assum `position_alignment R _ c D fn g` (mp_tac o REWRITE_RULE [position_alignment_def]) >>
     metis_tac[]) >>
  `!i j. R D i j ==> MEM i (fn_insts fn) /\ j.inst_outputs = i.inst_outputs` by
    (simp[Abbr `R`] >> rpt strip_tac >> rename1 `out.inst_outputs = i.inst_outputs` >>
     qpat_assum `ao_image fn D i out` (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [o2AlgebraicAlignmentScratchTheory.ao_image_def])) >>
  `!i j w. R D i j /\ w IN D /\ MEM (Var w) j.inst_operands ==> MEM (Var w) i.inst_operands` by
    (simp[Abbr `R`] >> metis_tac[]) >>
  `!i j. R D i j /\ is_terminator i.inst_opcode ==>
       j.inst_opcode = i.inst_opcode /\ extend_window_targets i = extend_window_targets j` by
    (simp[Abbr `R`] >> rpt strip_tac >> drule_all o2AlgebraicAlignmentScratchTheory.ao_image_terminator >> strip_tac >>
     ASM_REWRITE_TAC[] >> rename1 `extend_window_targets src = extend_window_targets out` >>
     qpat_assum `EVERY o2_label_positions_ok _` (qspec_then `src` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     qpat_assum `EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i) _`
       (qspec_then `out` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >> strip_tac >>
     drule inst_shape_ok_at_full_targets >> drule o2_label_positions_ok_full_targets >> simp[]) >>
  `!w. w IN D ==> MEM w (fn_ir_vars fn)` by
    (simp[Abbr `D`] >> ho_match_mp_tac lowerDloadPtrClosureTheory.pointer_derived_vars_induction >>
     simp[] >> conj_tac
     >- (simp[Once fn_ir_vars_member] >> qexistsl_tac [`oa`,`EL a oa.bb_instructions`] >> simp[EL_MEM]) >>
     rpt gen_tac >> strip_tac >> drule fn_insts_mem_block >> simp[Once fn_ir_vars_member] >> metis_tac[]) >>
  `v IN D` by (simp[Abbr `D`] >> metis_tac[roots_in_pointer_derived_vars,FINITE_SING,IN_SING]) >>
  `!i out. R D i out ==>
     (MEM out.inst_opcode [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
        INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI] ==> i.inst_opcode = out.inst_opcode) /\
     (i.inst_opcode = DALLOCA ==> out.inst_opcode = DALLOCA) /\
     (i.inst_opcode = SETFMP /\ i.inst_operands = [Var v] ==>
      out.inst_opcode = SETFMP /\ out.inst_operands = [Var v])` by
    (simp[Abbr `R`] >> rpt gen_tac >> strip_tac >>
     `inst_wf i` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
     mp_tac (Q.INST [`i` |-> `i:instruction`,`j` |-> `out:instruction`,`P` |-> `P`,`roots` |-> `{v}:string set`]
       o2AlgebraicAlignmentScratchTheory.ao_image_window_opcode) >>
     impl_tac >- metis_tac[] >> disch_then (fn th =>
       map_every assume_tac (CONJUNCTS th) >> mp_tac (Q.SPEC `v` (List.last (CONJUNCTS th)))) >>
     ASM_REWRITE_TAC[] >> simp[Abbr `D`]) >>
  qabbrev_tac `opening_idx = c oa.bb_label a` >>
  `opening_idx < LENGTH (B oa).bb_instructions /\
    (EL opening_idx (B oa).bb_instructions).inst_opcode = DALLOCA /\
    (EL opening_idx (B oa).bb_instructions).inst_outputs = [v]` by
    (qpat_assum `!b k. _ ==> c b.bb_label k < _ /\ R _ _ _` (qspecl_then [`oa`,`a`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >> simp[Abbr `opening_idx`] >> metis_tac[]) >>
  `(EL r (B oc).bb_instructions).inst_operands = [Var v]` by
    (qpat_assum `r = c oc.bb_label r0` SUBST1_TAC >> metis_tac[]) >>
  qexistsl_tac [`(B:basic_block -> basic_block) oa`,`opening_idx:num`,`MAP B om`,`v:string`] >>
  Q.SUBGOAL_THEN `^(fst (dest_imp (concl (ao_restore_at_window ao_restore_positions))))`
    (fn h => assume_tac h >> map_every (assume_tac o C MATCH_MP h o ao_restore_at_window)
      [ao_restore_positions,ao_restore_writer_exclusion,ao_restore_phi_exclusion,ao_restore_protected_origin,ao_restore_redefinition])
  >- (rpt conj_tac >>
      TRY (FIRST_ASSUM (FIRST o map ACCEPT_TAC o CONJUNCTS)) >>
      TRY (FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def])) >>
      TRY (qpat_assum `Abbrev (D = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        FIRST_ASSUM (FIRST o map ACCEPT_TAC o CONJUNCTS))
      >> rpt gen_tac >> strip_tac >>
      qpat_assum `!i out. R D i out ==> _ /\ _` mp_tac >>
      qpat_assum `R D _ _` mp_tac >>
      qpat_assum `MEM _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_]` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  Q.SUBGOAL_THEN `^(nb ``^phi_window g ((B:basic_block -> basic_block) oa) opening_idx (MAP B om) (B oc) r v``)` ASSUME_TAC
  >- (match_mp_tac (ao_restore_at_window ao_restore_geometry) >> rpt conj_tac >> FIRST_ASSUM (FIRST o map ACCEPT_TAC o CONJUNCTS)) >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >> conj_tac
  >- (match_mp_tac (ao_restore_at_window ao_restore_confinement) >> conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  FIRST_ASSUM ACCEPT_TAC
QED

(* SimplifyCFG at positions 1, 7, 13 and 23, by name and statement only. *)
Theorem scfg_fn_o2_restore_discipline:
  ^(transform_keep ``[0; 6; 12; 22]`` ``T``
      ``FST (simplifyCfgDefs$simplify_cfg_fn_with_labels fn)``)
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
   retpc_shape_ok fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `EVERY o2_label_positions_ok (fn_insts fn) /\
   !i. MEM i (fn_insts fn) /\ i.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))` by
    (fs[EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
  `ssa_form fn \/ EVERY no_phis fn.fn_blocks` by
    (Cases_on `j = 0` >>
     fs[o2_fn_row_djmp_inv_def, o2_fn_row_def, EVERY_MEM, no_phis_def,
        venomWeakSsaDefsTheory.ssa_weak_def] >>
     metis_tac[MEM_fn_insts]) >>
  mp_tac (Q.INST [`e` |-> `(HD fn.fn_blocks).bb_label`]
    scfgRestoreWideScratchTheory.scfg_wide_o2_restore_discipline) >>
  ASM_REWRITE_TAC[]
QED

(* What Mem2Var does to one kept instruction, as the restore carry reads it: a
   promoted MLOAD becomes an ASSIGN of the same outputs that reads no name of
   D, every other one stays. *)
Overload "m2v_window_rewrite"[local] = ``
  \(D:string set) i j. j = i \/
    i.inst_opcode = MLOAD /\ j.inst_opcode = ASSIGN /\
    j.inst_outputs = i.inst_outputs /\
    !w. w IN D ==> ~MEM (Var w) j.inst_operands``;

(* A result position without a source position: the ASSIGN of a promoted
   store, or the MSTORE before a promoted RETURN. *)
Overload "m2v_window_inserted"[local] = ``
  \(D:string set) j.
    j.inst_opcode = ASSIGN /\
    (!w. w IN D ==> ~MEM w j.inst_outputs /\ ~MEM (Var w) j.inst_operands) \/
    j.inst_opcode = MSTORE /\ j.inst_outputs = []``;

(* The promoted stores. *)
Overload "m2v_window_dropped"[local] = ``
  \fn l i. ?b. lookup_block l fn.fn_blocks = SOME b /\
    i < LENGTH b.bb_instructions /\
    (EL i b.bb_instructions).inst_opcode = MSTORE /\
    mem2varBlockSimHelpers$m2v_rewrite_inst fn (EL i b.bb_instructions) <>
      [EL i b.bb_instructions]``;

(* The end facts and pairing l i = i give what
   partition_alignment_path_premises_unmoved asks of its cursor.  The last
   clause: an inserted MSTORE stands right before the RETURN that ends its
   block, and any name of the derived set it reads, that RETURN reads in the
   source too.  Suppliers: o1_fn_shape_at ShapeO2 for wf_function and
   fn_inst_wf, the row at 8 for wf_ssa and, by m2v_row_fresh_names_disjoint,
   the fresh names.  STATED, NOT PROVED. *)
Theorem m2v_transform_function_partition_alignment:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ o2_ptr_ok P fn /\
  mem2varDefs$m2v_fresh_names_disjoint fn /\
  mem2varDefs$m2v_transform_function_supply s fn = SOME (fn',s') /\
  roots SUBSET ptr_roots P fn ==>
  ?pairing.
    partition_alignment m2v_window_rewrite m2v_window_inserted pairing
      (\l i. F) (m2v_window_dropped fn) (pointer_derived_vars fn roots) fn fn' /\
    !l b t.
      lookup_block l fn.fn_blocks = SOME b /\
      lookup_block l fn'.fn_blocks = SOME t ==>
      pairing l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
      pairing l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1 /\
      ~m2v_window_dropped fn l (LENGTH b.bb_instructions - 1) /\
      (!i. i < LENGTH b.bb_instructions - 1 ==> pairing l i = i) /\
      !k. k < LENGTH t.bb_instructions /\
          (EL k t.bb_instructions).inst_opcode = MSTORE /\
          (!i. i < LENGTH b.bb_instructions /\ ~m2v_window_dropped fn l i ==>
               pairing l i <> k) ==>
          k = LENGTH b.bb_instructions - 1 /\ pairing l k = SUC k /\
          (EL k b.bb_instructions).inst_opcode = RETURN /\
          !w. w IN pointer_derived_vars fn roots /\
              MEM (Var w) (EL k t.bb_instructions).inst_operands ==>
              MEM (Var w) (EL k b.bb_instructions).inst_operands
Proof
  strip_tac >>
  qabbrev_tac `D = pointer_derived_vars fn roots` >>
  `D SUBSET fn_pv P fn` by
    (simp[Abbr `D`, fn_pv_def] >>
     irule lowerDloadPtrClosureTheory.pointer_derived_vars_mono >> simp[FINITE_ptr_roots] >>
     metis_tac[SUBSET_FINITE, FINITE_ptr_roots]) >>
  `!ao p sz. MEM (ao,p,sz) (m2v_promo_list fn) ==> p NOTIN D` by
    metis_tac[SUBSET_DEF, o2Mem2VarPtrKeepScratchTheory.m2v_fresh_names_untracked] >>
  `!i a u. MEM i (fn_insts fn) /\ i.inst_opcode = MSTORE /\
     i.inst_operands = [a; Var u] ==> u NOTIN D` by
    metis_tac[SUBSET_DEF, o2Mem2VarPtrKeepScratchTheory.o2_ptr_ok_mstore_value_untracked] >>
  qabbrev_tac `promoted = \i. i.inst_opcode = MSTORE /\
    mem2varBlockSimHelpers$m2v_rewrite_inst fn i <> [i]` >>
  `!i su out su'. MEM i (fn_insts fn) /\
    m2v_rewrite_inst_supply (m2v_promo_list fn) su i = (out,su') ==>
    ((?j. out = [j] /\
      (if promoted i then m2v_window_inserted D j /\ j.inst_opcode = ASSIGN else m2v_window_rewrite D i j) /\
      (is_terminator i.inst_opcode ==> j = i)) \/
     (?j. out = [j;i] /\ i.inst_opcode = RETURN /\
       j.inst_opcode = MSTORE /\ j.inst_outputs = [] /\
       !w. w IN D /\ MEM (Var w) j.inst_operands ==> MEM (Var w) i.inst_operands))` by
    (rpt gen_tac >> strip_tac >>
     drule mem2varCorrectnessTheory.m2v_rewrite_inst_supply_cases >> strip_tac
     >- (disj1_tac >> qexists_tac `x` >> simp[] >>
         qspecl_then [`fn`, `su`, `su`, `i`] strip_assume_tac
           o2DseSkeletonGenScratchTheory.m2v_rewrite_supply_cursor >> gvs[] >>
         mp_tac (Q.INST [`k` |-> `j:instruction`]
           o2Mem2VarPtrKeepScratchTheory.m2v_rewrite_ptr_cases) >> simp[] >> strip_tac >>
         gvs[Abbr `promoted`, is_terminator_def] >> metis_tac[operand_distinct, operand_11]) >>
     qspecl_then [`fn`, `su`, `su`, `i`] strip_assume_tac
       o2DseSkeletonGenScratchTheory.m2v_rewrite_supply_cursor >> gvs[] >>
     `MEM y (mem2varBlockSimHelpers$m2v_rewrite_inst fn i)` by simp[] >>
     drule o2Mem2VarPtrKeepScratchTheory.m2v_rewrite_ptr_cases >> strip_tac >>
     gvs[] >> metis_tac[]) >>
  `!xs x su. EVERY (\i. ~is_terminator i.inst_opcode /\ MEM i (fn_insts fn)) xs /\
    is_terminator x.inst_opcode /\ MEM x (fn_insts fn) ==>
    ?ys ins. FST (m2v_rewrite_insts_supply (m2v_promo_list fn) su (xs ++ [x])) =
      ys ++ ins ++ [x] /\
      LIST_REL (\i j. if promoted i then m2v_window_inserted D j /\ j.inst_opcode = ASSIGN
                     else m2v_window_rewrite D i j) xs ys /\
      (ins = [] \/ ?j. ins = [j] /\ x.inst_opcode = RETURN /\
         j.inst_opcode = MSTORE /\ j.inst_outputs = [] /\
         !w. w IN D /\ MEM (Var w) j.inst_operands ==> MEM (Var w) x.inst_operands)` by
    (Induct >> simp[] >> rpt gen_tac >> strip_tac
     >- (Cases_on `m2v_rewrite_inst_supply (m2v_promo_list fn) su x` >>
         res_tac >> gvs[m2v_rewrite_insts_supply_def] >> metis_tac[]) >>
     Cases_on `m2v_rewrite_inst_supply (m2v_promo_list fn) su h` >>
     rename1 `_ = (out,su1)` >> res_tac >> gvs[is_terminator_def] >>
     first_x_assum (qspecl_then [`x`, `su1`] mp_tac) >>
     simp[] >> strip_tac >>
     Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) su1 (xs ++ [x])` >>
     gvs[m2v_rewrite_insts_supply_def] >> qexists_tac `j::ys` >> simp[] >> metis_tac[]) >>
  `?raw. m2v_transform_function_supply_raw s fn = (fn',raw)` by
    (Cases_on `m2v_transform_function_supply_raw s fn` >>
     fs[m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
        AllCaseEqs(), LET_THM] >> simp[]) >>
  qexists_tac `\l i.
    let old = THE (lookup_block l fn.fn_blocks);
        out = THE (lookup_block l fn'.fn_blocks)
    in if i < LENGTH old.bb_instructions - 1 then i
       else if i = LENGTH old.bb_instructions - 1 then LENGTH out.bb_instructions - 1
       else LENGTH out.bb_instructions` >>
  simp[partition_alignment_def, prefix_crossed_def, LET_THM, GSYM FORALL_AND_THM,
       GSYM IMP_CONJ_THM] >>
  rpt gen_tac >> strip_tac >>
  `MEM b fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed b` by metis_tac[wf_function_def, EVERY_MEM] >>
  qabbrev_tac `xs = FRONT b.bb_instructions` >>
  qabbrev_tac `x = LAST b.bb_instructions` >>
  `b.bb_instructions = xs ++ [x] /\ is_terminator x.inst_opcode` by
    (fs[Abbr `xs`, Abbr `x`, bb_well_formed_def] >> metis_tac[APPEND_FRONT_LAST]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\ MEM i (fn_insts fn)) xs /\
   MEM x (fn_insts fn)` by
    (drule mem2varBlockSimHelpersTheory.wf_block_front_nonterm >>
     simp[GSYM (ASSUME “xs = FRONT b.bb_instructions”), EVERY_MEM] >>
     metis_tac[MEM_fn_insts, MEM_APPEND, MEM]) >>
  qspecl_then [`fn.fn_blocks`, `fn`, `s`, `l`, `b`] mp_tac
    o2DseSkeletonGenScratchTheory.m2v_lookup_supply_block >>
  asm_rewrite_tac[] >> strip_tac >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) s fn.fn_blocks` >>
  gvs[m2v_transform_function_supply_raw_def] >>
  qpat_assum `!xs x su. EVERY _ xs /\ _ ==> _`
    (qspecl_then [`xs`, `x`, `sb`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >> fs[LIST_REL_EL_EQN] >>
  simp[EL_APPEND_EQN, Abbr `promoted`] >>
  `x.inst_opcode <> MSTORE` by (strip_tac >> gvs[is_terminator_def]) >>
  qpat_x_assum `!xs x su. EVERY _ xs /\ _ ==> _` kall_tac >>
  qpat_x_assum `!i su out su'. _ ==> _` kall_tac >>
  gvs[EL_APPEND_EQN] >>
  `!n. n < LENGTH ys ==>
    ((EL n xs).inst_opcode = MSTORE /\
     mem2varBlockSimHelpers$m2v_rewrite_inst fn (EL n xs) <> [EL n xs] ==>
       m2v_window_inserted D (EL n ys) /\ (EL n ys).inst_opcode = ASSIGN) /\
    (( (EL n xs).inst_opcode = MSTORE ==>
        mem2varBlockSimHelpers$m2v_rewrite_inst fn (EL n xs) = [EL n xs]) ==>
     m2v_window_rewrite D (EL n xs) (EL n ys))` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!n. n < LENGTH (ys:instruction list) ==> _` (qspec_then `n:num` mp_tac) >>
     Cases_on `(EL n xs).inst_opcode = MSTORE /\
       mem2varBlockSimHelpers$m2v_rewrite_inst fn (EL n xs) <> [EL n xs]` >>
     fs[COND_EXPAND] >> metis_tac[]) >>
  rpt conj_tac >> rpt strip_tac >>
  Cases_on `k < LENGTH ys` >> gvs[]
  >~ [`m2v_window_inserted D (EL k ys)`]
  >- (qpat_x_assum `!i:num. (_ /\ _) ==> (_:num) <> _` (qspec_then `k:num` mp_tac) >>
      qpat_x_assum `!n. n < LENGTH (ys:instruction list) ==> _` (qspec_then `k:num` mp_tac) >>
      asm_simp_tac bool_ss [COND_CLAUSES] >>
      metis_tac[DECIDE “k < n:num ==> k < n + 1”]) >>
  TRY (Cases_on `k = LENGTH ys` >> gvs[]) >>
  TRY (Cases_on `k = LENGTH ys + 1` >> gvs[]) >>
  TRY decide_tac >>
  TRY (qexists_tac `k:num` >>
       `k < LENGTH ys + 1` by decide_tac >> fs[] >>
       qpat_x_assum `!n. n < LENGTH (ys:instruction list) ==> _` (qspec_then `k:num` mp_tac) >>
       asm_rewrite_tac[] >> strip_tac >> CCONTR_TAC >> gvs[]) >>
  TRY (qpat_x_assum `!i:num. (_ /\ _) ==> (_:num) <> _`
         (qspec_then `LENGTH (ys:instruction list)` mp_tac) >> fs[DECIDE “n < n + 1n”] >> NO_TAC) >>
  `k < LENGTH ys + 1` by decide_tac >>
  qpat_x_assum `!i:num. (_ /\ _) ==> (_:num) <> _` (qspec_then `k:num` mp_tac) >>
  qpat_x_assum `!n. n < LENGTH (ys:instruction list) ==> _` (qspec_then `k:num` mp_tac) >>
  asm_simp_tac bool_ss [COND_CLAUSES] >>
  metis_tac[EQT_ELIM (SIMP_CONV (srw_ss()) [] “ASSIGN <> MSTORE”)]
QED

(* Mem2Var at position 9. *)
Theorem m2v_transform_function_o2_restore_discipline:
  ^(transform_keep ``[8]`` ``
      ir_supply_covers_fn s fn /\
      mem2varDefs$m2v_transform_function_supply s fn = SOME (fn',s')``
      ``fn':ir_function``)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  `wf_ssa fn /\ EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars fn)` by
    gvs[o2_fn_row_djmp_inv_def, o2_fn_row_def, Excl "isPREFIX"] >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `m2v_fresh_names_disjoint fn` by metis_tac[o2RowMem2VarTheory.m2v_row_fresh_names_disjoint] >>
  `?raw. m2v_transform_function_supply_raw s fn = (fn',raw)` by
    (Cases_on `m2v_transform_function_supply_raw s fn` >>
     fs[m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
        AllCaseEqs(), LET_THM] >> simp[]) >>
  `wf_function fn'` by
    (qspecl_then [`s`, `fn`] mp_tac mem2varCorrectnessTheory.m2v_preserves_wf_function >>
     fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def]) >>
  `fn_labels fn' = fn_labels fn` by
    (Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) s fn.fn_blocks` >>
     qspecl_then [`fn.fn_blocks`, `m2v_promo_list fn`, `s`] mp_tac
       o2DseSkeletonGenScratchTheory.m2v_supply_block_labels >>
     gvs[m2v_transform_function_supply_raw_def, fn_labels_def, Excl "isPREFIX"]) >>
  qabbrev_tac `B = \b. THE (lookup_block b.bb_label fn'.fn_blocks)` >>
  mp_tac (Q.INST [`g` |-> `fn':ir_function`]
    makeSsaRestoreCarryScratchTheory.restore_aligned_block_map) >>
  impl_tac >- simp[Abbr `B`] >> strip_tac >>
  `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions /\
     ~is_terminator (EL i b.bb_instructions).inst_opcode ==> i < LENGTH b.bb_instructions - 1` by
    (rpt strip_tac >> CCONTR_TAC >> `i = LENGTH b.bb_instructions - 1` by decide_tac >>
     `bb_well_formed b` by metis_tac[wf_function_def, EVERY_MEM] >>
     metis_tac[bb_well_formed_def, LAST_EL, arithmeticTheory.PRE_SUB1]) >>
  `!t. MEM t fn'.fn_blocks ==> ?b. MEM b fn.fn_blocks /\ t = B b` by
    (qpat_assum `fn'.fn_blocks = _` (fn th => simp[th,MEM_MAP]) >> metis_tac[]) >>
  qpat_x_assum `fn'.fn_blocks = _` kall_tac >>
  qpat_assum `!t. MEM t fn'.fn_blocks ==> ?b. _` (qspec_then `closing` mp_tac) >>
  impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
  disch_then (Q.X_CHOOSE_THEN `oc` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) >>
  mp_tac (Q.INST [`roots` |-> `{}:string set`] m2v_transform_function_partition_alignment) >>
  impl_tac >- simp[] >> disch_then (Q.X_CHOOSE_THEN `c0` strip_assume_tac) >>
  `lookup_block oc.bb_label fn.fn_blocks = SOME oc /\
   lookup_block oc.bb_label fn'.fn_blocks = SOME (B oc)` by
    metis_tac[wf_lookup_block] >>
  drule_all partition_alignment_source >>
  qpat_assum `(EL r (B oc).bb_instructions).inst_opcode = SETFMP` (fn opcode =>
    simp[NoAsms,opcode] >>
    disch_then (Q.X_CHOOSE_THEN `r0` strip_assume_tac)) >>
  `(EL r0 oc.bb_instructions).inst_opcode = SETFMP` by metis_tac[] >>
  `r0 < LENGTH oc.bb_instructions - 1` by
    (qpat_assum `!b i. _ ==> i < LENGTH b.bb_instructions - 1` irule >> simp[is_terminator_def]) >>
  `r = r0` by metis_tac[] >> pop_assum SUBST_ALL_TAC >>
  qpat_x_assum `r0 = c0 _ _` kall_tac >>
  qpat_x_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`oc`,`r0`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (Q.X_CHOOSE_THEN `oa` (Q.X_CHOOSE_THEN `a` (Q.X_CHOOSE_THEN `om`
    (Q.X_CHOOSE_THEN `v` (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac th))))) >>
  `{v} SUBSET ptr_roots P fn` by
    (simp[ptr_roots_def] >>
     disj1_tac >> disj2_tac >> qexists_tac `EL a oa.bb_instructions` >>
     simp[inst_output_def] >> metis_tac[EL_MEM, MEM_fn_insts]) >>
  qabbrev_tac `D = pointer_derived_vars fn {v}` >> `D = pointer_derived_vars fn {v}` by simp[Abbr `D`] >>
  `v IN D` by simp[Abbr `D`, roots_in_pointer_derived_vars] >>
  `pointer_derived_vars fn' {v} SUBSET D` by
    (simp[Abbr `D`] >> `pointer_derived_vars fn' {v} = pointer_derived_vars fn {v}` suffices_by simp[NoAsms] >>
     irule o2Mem2VarPtrKeepScratchTheory.m2v_supply_derived >>
     metis_tac[o2Mem2VarPtrKeepScratchTheory.m2v_fresh_names_untracked,
               o2Mem2VarPtrKeepScratchTheory.o2_ptr_ok_mstore_value_untracked]) >>
  qpat_x_assum `partition_alignment _ _ c0 _ _ _ _ _` kall_tac >>
  qpat_x_assum `!l b t. _ ==> c0 l _ = _ /\ _` kall_tac >>
  mp_tac (Q.INST [`roots` |-> `{v}:string set`] m2v_transform_function_partition_alignment) >>
  impl_tac >- asm_rewrite_tac[] >> PURE_REWRITE_TAC[GSYM (ASSUME “D = pointer_derived_vars fn {v}”)] >>
  disch_then (Q.X_CHOOSE_THEN `c` strip_assume_tac) >>
  `!b. MEM b fn.fn_blocks ==> LENGTH b.bb_instructions <= LENGTH (B b).bb_instructions` by
    (rpt strip_tac >>
     `lookup_block b.bb_label fn.fn_blocks = SOME b` by metis_tac[wf_lookup_block] >>
     `bb_well_formed b` by metis_tac[wf_function_def, EVERY_MEM] >>
     `b.bb_instructions <> [] /\ is_terminator (LAST b.bb_instructions).inst_opcode` by
       (qpat_assum `bb_well_formed b` mp_tac >> simp[NoAsms,bb_well_formed_def]) >>
     qspecl_then [`fn.fn_blocks`,`fn`,`s`,`b.bb_label`,`b`] mp_tac
       o2DseSkeletonGenScratchTheory.m2v_lookup_supply_block >>
     impl_tac >- FIRST_ASSUM ACCEPT_TAC >> disch_then (Q.X_CHOOSE_THEN `sb` assume_tac) >>
     Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) s fn.fn_blocks` >>
     qpat_x_assum `m2v_transform_function_supply_raw _ _ = _` mp_tac >>
     asm_simp_tac (srw_ss()) [m2v_transform_function_supply_raw_def] >> strip_tac >>
     `(B b).bb_instructions =
       FST (m2v_rewrite_insts_supply (m2v_promo_list fn) sb b.bb_instructions)` by
       (qpat_assum `Abbrev (B = _)` (fn map_def =>
        qpat_assum `_ = fn':ir_function` (fn eq =>
        qpat_assum `lookup_block b.bb_label (FST _) = SOME _` (fn found =>
          simp[NoAsms,REWRITE_RULE [markerTheory.Abbrev_def] map_def,GSYM eq,SIMP_RULE (srw_ss()) [ASSUME
            “m2v_rewrite_blocks_supply (m2v_promo_list fn) s fn.fn_blocks = (q,r)”] found])))) >>
     qspecl_then [`FRONT b.bb_instructions`,`LAST b.bb_instructions`,`fn`,`sb`] mp_tac
       o2DseSkeletonGenScratchTheory.m2v_gas_rewrite_block_parts >>
     impl_tac >- metis_tac[mem2varBlockSimHelpersTheory.wf_block_front_nonterm] >>
     disch_then (Q.X_CHOOSE_THEN `xs'` (Q.X_CHOOSE_THEN `ins` strip_assume_tac)) >>
     `LENGTH xs' = LENGTH (FRONT b.bb_instructions)` by metis_tac[LIST_REL_LENGTH] >>
     qpat_assum `FST (m2v_rewrite_insts_supply _ _ (FRONT _ ++ [_])) = _`
       (mp_tac o SIMP_RULE (srw_ss()) [ASSUME “b.bb_instructions <> []”,APPEND_FRONT_LAST]) >>
     asm_simp_tac (srw_ss()) [LENGTH_FRONT] >>
     strip_tac >> MATCH_ACCEPT_TAC (DECIDE “n <= n - 1 + m + 1:num”)) >>
  `!l b t. lookup_block l fn.fn_blocks = SOME b /\ lookup_block l fn'.fn_blocks = SOME t ==>
    (!i k. i < k /\ k < LENGTH b.bb_instructions ==> c l i < c l k)` by
    (rpt gen_tac >> strip_tac >>
     `MEM b fn.fn_blocks /\ b.bb_label = l` by metis_tac[lookup_block_MEM,lookup_block_label] >>
     qpat_assum `!l b t. _ ==> _ /\ _` (qspecl_then [`l`,`b`,`t`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     `LENGTH b.bb_instructions <= LENGTH t.bb_instructions` by metis_tac[optionTheory.SOME_11] >>
     rpt gen_tac >> strip_tac >>
     `i < LENGTH b.bb_instructions - 1` by decide_tac >>
     Cases_on `k < LENGTH b.bb_instructions - 1` >- metis_tac[] >>
     `k = LENGTH b.bb_instructions - 1` by decide_tac >>
     `c l i = i /\ c l k = LENGTH t.bb_instructions - 1` by metis_tac[] >>
     decide_tac) >>
  `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions /\
    (EL i b.bb_instructions).inst_opcode <> MSTORE ==> ~m2v_window_dropped fn b.bb_label i` by
    (rpt strip_tac >>
     `lookup_block b.bb_label fn.fn_blocks = SOME b` by metis_tac[wf_lookup_block] >>
     metis_tac[optionTheory.SOME_11]) >>
  `~m2v_window_dropped fn oa.bb_label a /\ ~m2v_window_dropped fn oc.bb_label r0` by
    (conj_tac >> qpat_assum `!b i. _ ==> ~m2v_window_dropped fn b.bb_label i` irule >>
     asm_simp_tac (srw_ss()) []) >>
  `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions /\ ~m2v_window_dropped fn b.bb_label i ==>
      c b.bb_label i < LENGTH (B b).bb_instructions /\
      m2v_window_rewrite D (EL i b.bb_instructions) (EL (c b.bb_label i) (B b).bb_instructions)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
       (qspecl_then [`b.bb_label`,`b`,`(B:basic_block -> basic_block) b`] mp_tac o
        REWRITE_RULE [partition_alignment_def]) >>
     impl_tac >- metis_tac[wf_lookup_block] >>
     disch_then (qspec_then `i:num` mp_tac o CONJUNCT1 o CONJUNCT2) >>
     BETA_TAC >> ASM_REWRITE_TAC[]) >>
  `a < LENGTH oa.bb_instructions - 1` by
    (qpat_assum `!b i. _ ==> i < LENGTH b.bb_instructions - 1` irule >> simp[is_terminator_def]) >>
  `c oc.bb_label r0 = r0 /\ c oa.bb_label a = a` by metis_tac[wf_lookup_block] >>
  qexistsl_tac [`(B:basic_block -> basic_block) oa`,`a`,`MAP B om`,`v`] >>
  `EL a (B oa).bb_instructions = EL a oa.bb_instructions /\
   a < LENGTH (B oa).bb_instructions` by
    (qpat_assum `!b i. _ ==> _ /\ m2v_window_rewrite _ _ _`
       (qspecl_then [`oa`,`a`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC[] >>
     qpat_assum `c oa.bb_label a = a` (fn cursor =>
       qpat_assum `(EL a oa.bb_instructions).inst_opcode = DALLOCA` (fn opcode =>
         simp[NoAsms,cursor,opcode,CONJ_COMM]))) >>
  `!t k. MEM t fn'.fn_blocks /\ k < LENGTH t.bb_instructions ==>
    m2v_window_inserted D (EL k t.bb_instructions) \/
    ?b i. MEM b fn.fn_blocks /\ t = B b /\ i < LENGTH b.bb_instructions /\
      ~m2v_window_dropped fn b.bb_label i /\ k = c b.bb_label i /\
      m2v_window_rewrite D (EL i b.bb_instructions) (EL k t.bb_instructions)` by
    (rpt gen_tac >> strip_tac >>
     `?b. MEM b fn.fn_blocks /\ t = B b` by metis_tac[MEM_MAP] >>
     pop_assum strip_assume_tac >> qpat_x_assum `t = B b` SUBST_ALL_TAC >>
     `lookup_block b.bb_label fn.fn_blocks = SOME b /\
      lookup_block b.bb_label fn'.fn_blocks = SOME (B b)` by metis_tac[wf_lookup_block] >>
     drule_all partition_alignment_source >> BETA_TAC >>
     disch_then (DISJ_CASES_THEN2 (fn th => disj1_tac >> ACCEPT_TAC (BETA_RULE th))
       (Q.X_CHOOSE_THEN `i` (strip_assume_tac o BETA_RULE))) >>
     disj2_tac >> qexistsl_tac [`b`,`i`] >> ASM_REWRITE_TAC[]) >>
  `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions /\
    MEM v (EL i b.bb_instructions).inst_outputs ==> b = oa /\ i = a` by
    (rpt strip_tac >>
     `EL i b.bb_instructions = EL a oa.bb_instructions` by
       (mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`bb` |-> `oa:basic_block`,
          `bb'` |-> `b:basic_block`,`v` |-> `v:string`,`inst` |-> `EL a oa.bb_instructions`,
          `inst'` |-> `EL i b.bb_instructions`] ssa_form_output_unique) >>
        asm_simp_tac (srw_ss()) [EL_MEM]) >>
     mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`bb` |-> `b:basic_block`,
       `cb` |-> `oa:basic_block`,`i` |-> `i:num`,`j` |-> `a:num`]
       fn_inst_ids_distinct_position_unique) >>
     asm_simp_tac (srw_ss()) [] >>
     qpat_assum `wf_function fn` mp_tac >> simp[NoAsms,wf_function_def]) >>
  qpat_assum `EVERY _ om` (ASSUME_TAC o SIMP_RULE (srw_ss()) [EVERY_MEM]) >>
  `!b. MEM b fn.fn_blocks ==> (MEM (B b) (MAP B om) <=> MEM b om)` by
    (simp[NoAsms,MEM_MAP] >> metis_tac[]) >>
  `MEM (HD fn.fn_blocks) fn.fn_blocks` by
    (qpat_assum `wf_function fn` (mp_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [wf_function_def]) >>
     REWRITE_TAC[fn_has_entry_def] >> Cases_on `fn.fn_blocks` >> simp[NoAsms]) >>
  `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions /\
    ~m2v_window_dropped fn b.bb_label i ==>
    ((b = oc /\ i = r0) <=> (B b = B oc /\ c b.bb_label i = r0)) /\
    (^(nb ``^phi_region oa a om oc r0 b (i:num)``) <=>
     ^(nb ``^phi_region ((B:basic_block -> basic_block) oa) a (MAP B om) (B oc) r0 (B b) ((c:string -> num -> num) b.bb_label i)``))` by
    (rpt gen_tac >> strip_tac >>
     `(b = oa ==> (a < i <=> a < c b.bb_label i)) /\
      (b = oc ==> (i <= r0 <=> c b.bb_label i <= r0)) /\
      (b = oc ==> (i = r0 <=> c b.bb_label i = r0))` by
       (rpt conj_tac >> strip_tac >> pop_assum (SUBST_ALL_TAC o GSYM) >>
        qpat_assum `!l b t. _ ==> !i k. i < k /\ _ ==> _`
          (qspecl_then [`b.bb_label`,`b`,`(B:basic_block -> basic_block) b`] mp_tac) >>
        impl_tac >- metis_tac[wf_lookup_block] >> strip_tac >>
        metis_tac[DECIDE “a < b:num \/ a = b \/ b < a”,
                  DECIDE “a < b:num ==> ~(b <= a) /\ a <> b”,
                  DECIDE “a <= b:num <=> a < b \/ a = b”]) >>
     conj_tac >- metis_tac[] >>
     irule makeSsaRestoreCarryScratchTheory.restore_window_region_at_rank >>
     metis_tac[]) >>
  `!i j. m2v_window_rewrite D i j ==> j.inst_outputs = i.inst_outputs`
    by (BETA_TAC >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  `!i j w. m2v_window_rewrite D i j /\ w IN D /\ MEM (Var w) j.inst_operands ==>
           MEM (Var w) i.inst_operands` by
    (POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
  `!i w. m2v_window_inserted D i /\ w IN D ==> ~MEM w i.inst_outputs` by
    (POP_ASSUM_LIST (K ALL_TAC) >> BETA_TAC >> metis_tac[MEM]) >>
  `!l b i w. lookup_block l fn.fn_blocks = SOME b /\ i < LENGTH b.bb_instructions /\
       m2v_window_dropped fn l i /\ w IN D ==> ~MEM w (EL i b.bb_instructions).inst_outputs` by
    (rpt gen_tac >> BETA_TAC >> strip_tac >>
     `(EL i b.bb_instructions).inst_opcode = MSTORE` by metis_tac[optionTheory.SOME_11] >>
     `inst_wf (EL i b.bb_instructions)` by metis_tac[fn_inst_wf_def, lookup_block_MEM, EL_MEM] >>
     qpat_assum `inst_wf (EL i b.bb_instructions)` mp_tac >>
     qpat_assum `(EL i b.bb_instructions).inst_opcode = MSTORE` (fn opcode =>
       simp[NoAsms,inst_wf_def,opcode]) >> POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[MEM]) >>
  `!l b t k w. lookup_block l fn.fn_blocks = SOME b /\ lookup_block l fn'.fn_blocks = SOME t /\
      k < LENGTH t.bb_instructions /\
      (!n. n < LENGTH b.bb_instructions /\ ~m2v_window_dropped fn l n ==> c l n <> k) /\
      w IN D /\ MEM (Var w) (EL k t.bb_instructions).inst_operands ==>
      ?i. i < LENGTH b.bb_instructions /\ ~m2v_window_dropped fn l i /\ k < c l i /\
          (!m n. k <= m /\ m < c l i /\ n < LENGTH b.bb_instructions /\
                  ~m2v_window_dropped fn l n ==> c l n <> m) /\
          MEM (Var w) (EL i b.bb_instructions).inst_operands` by
    (rpt gen_tac >> strip_tac >>
     `(EL k t.bb_instructions).inst_opcode = MSTORE` by
       (qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
          (qspecl_then [`l`,`b`,`t`] mp_tac o REWRITE_RULE [partition_alignment_def]) >>
        impl_tac >- ASM_REWRITE_TAC[] >>
        disch_then (qspec_then `k:num` mp_tac o CONJUNCT2 o CONJUNCT2) >>
        impl_tac >- (BETA_TAC >> ASM_REWRITE_TAC[]) >> BETA_TAC >>
        qpat_assum `MEM (Var w) (EL k t.bb_instructions).inst_operands` mp_tac >>
        qpat_assum `w IN D` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
     qpat_assum `!l b t. _ ==> c l (LENGTH b.bb_instructions) = _ /\ _` (qspecl_then [`l`,`b`,`t`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >>
     qpat_assum `!k. _ ==> k = _ /\ _` (qspec_then `k:num` mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >>
     qexists_tac `k` >> ASM_REWRITE_TAC[DECIDE “k < SUC k”] >>
     rpt conj_tac
     >- (`bb_well_formed b` by metis_tac[wf_function_def, EVERY_MEM, lookup_block_MEM] >>
         (qpat_assum `bb_well_formed b` (mp_tac o CONJUNCT1 o REWRITE_RULE [bb_well_formed_def])) >>
         qpat_assum `k = LENGTH b.bb_instructions - 1` SUBST1_TAC >>
         Cases_on `b.bb_instructions` >> simp[NoAsms]) >>
     metis_tac[DECIDE “k <= m /\ m < SUC k ==> m = k”]) >>
  Q.SUBGOAL_THEN `^(nb ``^phi_window fn' ((B:basic_block -> basic_block) oa) a (MAP B om) (B oc) r0 v``)` ASSUME_TAC
  >- (match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`oa` |-> `oa:basic_block`,`om` |-> `om:basic_block list`,`oc` |-> `oc:basic_block`,
       `a` |-> `a:num`,`r` |-> `r0:num`,`v` |-> `v:string`] makeSsaRestoreCarryScratchTheory.restore_window_geometry_insert) >>
     PURE_REWRITE_TAC[GSYM (ASSUME “D = pointer_derived_vars fn {v}”)] >>
     qpat_assum `MEM oa fn.fn_blocks /\ MEM oc fn.fn_blocks /\ EVERY _ om /\ _`
       (fn th => PURE_ONCE_REWRITE_TAC [EQT_INTRO th]) >>
     ASM_REWRITE_TAC[] >>
     rpt conj_tac
     >- metis_tac[]
     >- (simp[NoAsms,EVERY_MAP,EVERY_MEM] >> metis_tac[])
     >- metis_tac[]
     >- metis_tac[]
     >- metis_tac[]
     >- metis_tac[]
     >- (qpat_assum `oa <> oc ==> ~MEM (HD fn.fn_blocks) (oc::om) /\ _` mp_tac >>
         simp[NoAsms,MEM] >> metis_tac[])
     >- metis_tac[]
     >- (simp[NoAsms,MAP_MAP_o,MAP_EQ_f] >> metis_tac[])
     >- (rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
         rename1 `idx < LENGTH dst.bb_instructions` >>
         qpat_assum `!t k. MEM t fn'.fn_blocks /\ k < _ ==> _` (qspecl_then [`dst`,`idx`] mp_tac) >>
         impl_tac >- ASM_REWRITE_TAC[] >>
         disch_then (DISJ_CASES_THEN2 ASSUME_TAC
           (Q.X_CHOOSE_THEN `ob` (Q.X_CHOOSE_THEN `k` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))
         >- (qpat_assum `!i w. _ ==> ~MEM w i.inst_outputs`
              (qspecl_then [`EL idx dst.bb_instructions`,`v:string`] MATCH_MP_TAC) >>
             BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> ASM_REWRITE_TAC[]) >>
         qpat_assum `!i j. m2v_window_rewrite _ _ _ ==> _`
           (qspecl_then [`EL k ob.bb_instructions`,`EL idx dst.bb_instructions`] mp_tac) >>
         impl_tac >- FIRST_ASSUM ACCEPT_TAC >> disch_then SUBST1_TAC >>
         strip_tac >> qpat_assum `!b i. _ ==> b = oa /\ i = a`
           (qspecl_then [`ob`,`k:num`] mp_tac) >>
         impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >> metis_tac[])
     >- (rpt gen_tac >> strip_tac >> rename1 `idx < LENGTH dst.bb_instructions` >>
         qpat_assum `!t k. MEM t fn'.fn_blocks /\ k < _ ==> _` (qspecl_then [`dst`,`idx`] mp_tac) >>
         qpat_assum `(EL idx dst.bb_instructions).inst_opcode = PHI` (fn opcode =>
           impl_tac >- ASM_REWRITE_TAC[] >> simp[NoAsms,opcode]) >>
         disch_then (Q.X_CHOOSE_THEN `ob` (Q.X_CHOOSE_THEN `k` strip_assume_tac)) >>
         `w IN D` by metis_tac[SUBSET_DEF] >>
         qpat_assum `EL idx dst.bb_instructions = EL k ob.bb_instructions` SUBST1_TAC >>
         mp_tac (Q.INST [`opening` |-> `oa:basic_block`,`closing` |-> `oc:basic_block`,
           `mids` |-> `om:basic_block list`,`j` |-> `a:num`,`r` |-> `r0:num`,
           `i` |-> `EL k ob.bb_instructions`] o2_restore_window_phi_no_read) >>
         PURE_REWRITE_TAC[GSYM (ASSUME “D = pointer_derived_vars fn {v}”)] >>
         impl_tac >- (ASM_REWRITE_TAC[] >> metis_tac[MEM_fn_insts,EL_MEM]) >> disch_then ACCEPT_TAC)
     >- (rpt gen_tac >> strip_tac >> rename1 `idx < LENGTH dst.bb_instructions` >>
         qpat_assum `!t k. MEM t fn'.fn_blocks /\ k < _ ==> _` (qspecl_then [`dst`,`idx`] mp_tac) >>
         impl_tac >- ASM_REWRITE_TAC[] >>
         BETA_TAC >> strip_tac >>
         TRY (qpat_assum `(EL idx dst.bb_instructions).inst_opcode = _` (fn th => simp[NoAsms,MEM,th])) >>
         disj2_tac >> qexistsl_tac [`b`,`i`] >>
         qpat_x_assum `dst = B b` SUBST_ALL_TAC >> qpat_x_assum `idx = c _ _` SUBST_ALL_TAC >>
         qpat_assum `!b i. _ ==> ((b = oc /\ i = r0) <=> _) /\ _`
           (qspecl_then [`b`,`i:num`] mp_tac) >>
         impl_tac >- ASM_REWRITE_TAC[] >>
         disch_then (fn rank => PURE_ONCE_REWRITE_TAC [EQT_INTRO (CONJUNCT1 rank),
           EQT_INTRO (CONJUNCT2 rank)]) >> ASM_REWRITE_TAC[] >> simp[NoAsms,COND_EXPAND] >> metis_tac[])) >>
  conj_tac >- (qpat_assum `MEM (B oa) fn'.fn_blocks /\ _` mp_tac >> simp[NoAsms,MEM] >> POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  conj_tac
  >- (match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`oa` |-> `oa:basic_block`,`om` |-> `om:basic_block list`,`oc` |-> `oc:basic_block`,
       `a` |-> `a:num`,`r` |-> `r0:num`,`v` |-> `v:string`,`cursor` |-> `c:string -> num -> num`,
       `rewrite` |-> `m2v_window_rewrite`, `inserted` |-> `m2v_window_inserted`,
       `dropped` |-> `m2v_window_dropped fn`] makeSsaRestoreCarryScratchTheory.restore_confined_insert) >>
     PURE_REWRITE_TAC[GSYM (ASSUME “D = pointer_derived_vars fn {v}”)] >>
     BETA_TAC >> ASM_REWRITE_TAC[] >> simp[Abbr `B`]) >>
  match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`oc` |-> `oc:basic_block`,`r` |-> `r0:num`,`v` |-> `v:string`,
     `cursor` |-> `c:string -> num -> num`,`rewrite` |-> `m2v_window_rewrite`,
     `inserted` |-> `m2v_window_inserted`, `dropped` |-> `m2v_window_dropped fn`]
      makeSsaRestoreCarryScratchTheory.restore_redefined_insert) >>
  PURE_REWRITE_TAC[GSYM (ASSUME “D = pointer_derived_vars fn {v}”)] >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> rpt conj_tac
  >- simp[Abbr `B`]
  >- (rpt strip_tac >>
      qpat_assum `!l b t. _ ==> c l (LENGTH b.bb_instructions) = _ /\ _` (qspecl_then [`l`,`b`,`t`] mp_tac) >>
      impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >> ASM_REWRITE_TAC[] >>
      metis_tac[DECIDE “a < b:num ==> a <= b”])
  >- (rpt gen_tac >> strip_tac >>
      FIRST [qpat_x_assum `j' = i` SUBST_ALL_TAC >> FIRST_ASSUM ACCEPT_TAC,
        qpat_x_assum `is_terminator _` mp_tac >> asm_simp_tac (srw_ss()) [is_terminator_def]])
QED

val le_cursor = ``\fn g lbl i.
  LENGTH (THE (lookup_block lbl g.fn_blocks)).bb_instructions -
  LENGTH (THE (lookup_block lbl fn.fn_blocks)).bb_instructions + i``;

Theorem le_aligned_window_geometry:
  wf_function fn /\ wf_function g /\ fn_labels g = fn_labels fn /\ ssa_form fn /\
  ^(nb ``^phi_window fn oa a om oc r v``) /\ inl_restore_confined fn oa a om oc r /\
  le_window_alignment (pointer_derived_vars fn {v}) fn g /\
  B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) /\
  c = ^le_cursor fn g /\ a' = c oa.bb_label a /\ r' = c oc.bb_label r ==>
  ^(nb ``^phi_window g ((B:basic_block->basic_block) oa) a' (MAP B om) (B oc) r' v``)
Proof
  disch_then (fn th => assume_tac (CONJUNCT1 (funpow 4 CONJUNCT2 th)) >>
    strip_assume_tac th) >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> strip_tac >>
  qpat_x_assum `B = _` kall_tac >>
  `!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label fn.fn_blocks = SOME b` by
    metis_tac[wf_lookup_block] >>
  `!b i. MEM b fn.fn_blocks ==> c b.bb_label i =
      LENGTH (B b).bb_instructions - LENGTH b.bb_instructions + i` by
    (rpt strip_tac >> qpat_x_assum `g.fn_blocks = _` kall_tac >> res_tac >>
     qpat_x_assum `c = _` (fn th => PURE_REWRITE_TAC [BETA_RULE th]) >> BETA_TAC >>
     ASM_REWRITE_TAC[optionTheory.THE_DEF]) >>
  qpat_x_assum `c = _` kall_tac >>
  `!b. MEM b fn.fn_blocks ==> LENGTH b.bb_instructions <= LENGTH (B b).bb_instructions` by
    metis_tac[] >>
  `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions ==>
     c b.bb_label i < LENGTH (B b).bb_instructions` by
    (rpt strip_tac >> simp[] >> res_tac >> decide_tac) >>
  `!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions ==>
    ?d. MEM d fn.fn_blocks /\ B d = b /\
     (((EL j b.bb_instructions).inst_opcode = PHI /\
        (!w. w IN pointer_derived_vars fn {v} ==>
           ~MEM (Var w) (EL j b.bb_instructions).inst_operands /\
           ~MEM w (EL j b.bb_instructions).inst_outputs)) \/
      ?i. i < LENGTH d.bb_instructions /\ j = c d.bb_label i /\
          (EL j b.bb_instructions).inst_outputs = (EL i d.bb_instructions).inst_outputs /\
          (EL i d.bb_instructions = EL j b.bb_instructions \/
           MEM (EL j b.bb_instructions).inst_opcode [ASSIGN; NOP] /\
           !w. w IN pointer_derived_vars fn {v} ==>
               ~MEM (Var w) (EL j b.bb_instructions).inst_operands))` by
    (rpt gen_tac >> strip_tac >> qpat_x_assum `MEM b g.fn_blocks` mp_tac >>
     simp[MEM_MAP] >> strip_tac >> qpat_x_assum `b = B y` SUBST_ALL_TAC >>
     qexists_tac `y` >> ASM_REWRITE_TAC[] >>
     mp_tac (Q.INST [`l` |-> `y.bb_label`, `b` |-> `y`,
       `t` |-> `(B:basic_block -> basic_block) y`, `k` |-> `j`,
       `g` |-> `g`, `fn` |-> `fn`, `D` |-> `pointer_derived_vars fn {v}`]
       (BETA_RULE le_window_position_source)) >>
     qpat_x_assum `g.fn_blocks = _` kall_tac >>
     impl_tac >- (res_tac >> ASM_REWRITE_TAC[]) >>
     strip_tac
     >- (DISJ1_TAC >> ASM_REWRITE_TAC[] >> rpt strip_tac >> res_tac) >>
     DISJ2_TAC >> rename1 `j = LENGTH _ - LENGTH _ + i` >>
     qexists_tac `i` >>
     qpat_assum `!b i. MEM b fn.fn_blocks ==> c b.bb_label i = _`
       (fn th => ASM_REWRITE_TAC[MATCH_MP th (ASSUME ``MEM y fn.fn_blocks``)]) >>
     MAP_EVERY (fn p => qpat_assum p mp_tac)
       [`MEM (EL j (B y).bb_instructions).inst_opcode [ASSIGN; NOP]`, `j = LENGTH _ - LENGTH _ + i`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[MEM]) >>
  `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions /\
    ((EL i b.bb_instructions).inst_opcode = DALLOCA \/
     (EL i b.bb_instructions).inst_opcode = SETFMP) ==>
    EL (c b.bb_label i) (B b).bb_instructions = EL i b.bb_instructions` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     qpat_assum `le_window_alignment _ fn g`
       (qspecl_then [`b.bb_label`, `b`, `(B:basic_block -> basic_block) b`] mp_tac) >>
     impl_tac >- metis_tac[] >> strip_tac >>
     qpat_x_assum `!k. k < LENGTH b.bb_instructions ==> _ /\ _` (qspec_then `i` mp_tac) >>
     fs[] >> metis_tac[]) >>
  `pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v}` by
    (match_mp_tac le_aligned_pointer_subset >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!d. MEM d fn.fn_blocks ==> (MEM d om <=> MEM (B d) (MAP B om))` by
    (fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `!d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\
    MEM v (EL i d.bb_instructions).inst_outputs ==> d = oa /\ i = a` by
    (rpt strip_tac >>
     `EL i d.bb_instructions = EL a oa.bb_instructions` by
       metis_tac[ssa_unique_output, mem_fn_insts_intro, EL_MEM, MEM] >>
     metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def]) >>
  `v IN pointer_derived_vars fn {v}` by simp[roots_in_pointer_derived_vars] >>
  `!d i. MEM d fn.fn_blocks ==>
      (^(nb ``^phi_region oa a om oc r d (i:num)``) <=>
       ^(nb ``^phi_region ((B:basic_block->basic_block) oa) a' (MAP B om)
              (B oc) r' (B d) ((c:string -> num -> num) d.bb_label i)``))` by
    (rpt gen_tac >> strip_tac >> irule makeSsaRestoreCarryScratchTheory.restore_window_region_at_rank >>
     rpt conj_tac >| [metis_tac[], metis_tac[], metis_tac[], metis_tac[],
       disch_then SUBST_ALL_TAC >>
       qpat_assum `!b i. MEM b fn.fn_blocks ==> c b.bb_label i = _` (fn th =>
         qpat_assum `a' = _` (fn ha => PURE_REWRITE_TAC [ha,
           MATCH_MP th (ASSUME ``MEM oa fn.fn_blocks``), arithmeticTheory.LT_ADD_LCANCEL])) >> REFL_TAC,
       disch_then SUBST_ALL_TAC >>
       qpat_assum `!b i. MEM b fn.fn_blocks ==> c b.bb_label i = _` (fn th =>
         qpat_assum `r' = _` (fn hr => PURE_REWRITE_TAC [hr,
           MATCH_MP th (ASSUME ``MEM oc fn.fn_blocks``), arithmeticTheory.LE_ADD_LCANCEL])) >> REFL_TAC]) >>

  qpat_x_assum `g.fn_blocks = _` kall_tac >>
  `!b j w. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions /\
      (EL j b.bb_instructions).inst_opcode = PHI /\ w IN pointer_derived_vars g {v} ==>
      ~MEM (Var w) (EL j b.bb_instructions).inst_operands` by (
        rpt gen_tac >> strip_tac >> strip_tac >>
        `w IN pointer_derived_vars fn {v}` by metis_tac[SUBSET_DEF] >>
        qpat_x_assum `!b j. MEM b g.fn_blocks /\ _ ==> ?d. _`
          (qspecl_then [`b`, `j`] mp_tac) >>
        impl_tac >- ASM_REWRITE_TAC[] >> strip_tac
        >- (qpat_x_assum `!w. w IN pointer_derived_vars fn {v} ==> _ /\ _`
              (qspec_then `w` mp_tac) >> ASM_REWRITE_TAC[]) >- (
        rename1 `EL i d.bb_instructions = EL j b.bb_instructions` >>
        `MEM (Var w) (EL i d.bb_instructions).inst_operands` by
          (qpat_assum `EL i d.bb_instructions = EL j b.bb_instructions`
             (fn th => PURE_ONCE_REWRITE_TAC [th]) >> first_assum ACCEPT_TAC) >>
        drule_all makeSsaRestoreCarryScratchTheory.restore_confined_reader_position >>
        disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac)
        >- (qpat_x_assum `d = oc` SUBST_ALL_TAC >>
            qpat_x_assum `i = r` SUBST_ALL_TAC >>
            qpat_x_assum `(EL j b.bb_instructions).inst_opcode = PHI` mp_tac >>
            qpat_assum `EL r oc.bb_instructions = EL j b.bb_instructions`
              (fn th => simp[NoAsms, GSYM th, ASSUME ``(EL r oc.bb_instructions).inst_opcode = SETFMP``])) >>
        mp_tac (Q.INST [`fn` |-> `fn`, `opening` |-> `oa`, `closing` |-> `oc`,
          `mids` |-> `om`, `bb` |-> `d`, `j` |-> `a`, `k` |-> `i`, `r` |-> `r`]
          functionInlinerRestoreDisciplineTheory.inl_restore_inside_by_label) >>
        impl_tac >- (ASM_REWRITE_TAC[] >> metis_tac[wf_function_def]) >>
        `!p q. MEM p fn.fn_blocks /\ MEM q fn.fn_blocks ==>
           (p.bb_label = q.bb_label <=> p = q)` by
          metis_tac[wf_lookup_block, optionTheory.SOME_11] >>
        `MEM d.bb_label (MAP (\b. b.bb_label) om) <=> MEM d om` by
          (simp[NoAsms, MEM_MAP] >>
           MAP_EVERY (fn p => qpat_assum p mp_tac)
             [`!p q. MEM p fn.fn_blocks /\ MEM q fn.fn_blocks ==> _`,
              `EVERY (\b. MEM b fn.fn_blocks) om`, `MEM d fn.fn_blocks`] >>
           POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM] >> metis_tac[]) >>
        `(EL i d.bb_instructions).inst_opcode = PHI` by
          (qpat_assum `EL i d.bb_instructions = EL j b.bb_instructions`
             (fn th => PURE_ONCE_REWRITE_TAC [th]) >> first_assum ACCEPT_TAC) >>
        disch_then (fn th => qpat_assum `inl_restore_inside oa a om oc r d i`
          (assume_tac o EQ_MP th)) >>
        qpat_x_assum `!b j. _ ==> ~MEM v _ /\ _` (qspecl_then [`d`, `i`] mp_tac) >>
        impl_tac >- (
          `(oa.bb_label = oc.bb_label <=> oa = oc) /\
           (d.bb_label = oa.bb_label <=> d = oa) /\
           (d.bb_label = oc.bb_label <=> d = oc)` by metis_tac[] >>
          qpat_x_assum `if _ then _ else _` mp_tac >>
          Cases_on `oa = oc` >> Cases_on `d = oc` >> Cases_on `d = oa` >>
          ASM_REWRITE_TAC[] >> strip_tac >> ASM_REWRITE_TAC[] >> decide_tac) >>
        MAP_EVERY (fn p => qpat_assum p mp_tac)
          [`(EL i d.bb_instructions).inst_opcode = PHI`,
           `w IN pointer_derived_vars fn {v}`,
           `MEM (Var w) (EL i d.bb_instructions).inst_operands`] >>
        POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
        qpat_x_assum `MEM _ [ASSIGN; NOP]` mp_tac >>
        qpat_assum `(EL j b.bb_instructions).inst_opcode = PHI`
          (fn th => simp[NoAsms, th])) >>
  match_mp_tac (Q.INST [`fn` |-> `fn`, `oa` |-> `oa`, `oc` |-> `oc`,
    `om` |-> `om`, `a` |-> `a`, `r` |-> `r`, `v` |-> `v`]
    makeSsaRestoreCarryScratchTheory.restore_window_geometry) >>
  `EVERY (\b. MEM (B b) g.fn_blocks /\ (B b).bb_label = b.bb_label) om` by
    (qpat_assum `EVERY (\b. MEM b fn.fn_blocks) om` mp_tac >>
     qpat_assum `!b. MEM b fn.fn_blocks ==> lookup_block _ _ = _ /\ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\b. MEM (B b) g.fn_blocks) om /\
   MAP (\b. b.bb_label) (MAP B om) = MAP (\b. b.bb_label) om` by
    (qpat_assum `EVERY (\b. MEM (B b) g.fn_blocks /\ _) om` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM, MAP_MAP_o, MAP_EQ_f]) >>
  `B oa <> B oc ==> ~MEM (HD g.fn_blocks) (B oc::MAP B om)` by
    (MAP_EVERY (fn p => qpat_assum p mp_tac)
       [`MEM oa fn.fn_blocks`, `MEM oc fn.fn_blocks`, `EVERY (\b. MEM b fn.fn_blocks) om`,
        `HD g.fn_blocks = _`, `!b d. MEM b fn.fn_blocks /\ _ ==> (B b = B d <=> _)`,
        `oa <> oc ==> ~MEM (HD fn.fn_blocks) _ /\ _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[EVERY_MEM, MEM_MAP] >> rpt strip_tac >>
     Cases_on `fn.fn_blocks` >> fs[] >> metis_tac[]) >>
  `B oa = B oc ==> a' < r'` by
    (strip_tac >> `oa = oc` by metis_tac[] >>
     qpat_assum `!b i. MEM b fn.fn_blocks ==> c b.bb_label i = _` (fn th =>
       ASM_REWRITE_TAC [MATCH_MP th (ASSUME ``MEM oa fn.fn_blocks``),
         MATCH_MP th (ASSUME ``MEM oc fn.fn_blocks``), arithmeticTheory.LT_ADD_LCANCEL]) >>
     metis_tac[]) >>
  `!d i. MEM d fn.fn_blocks ==>
    (d = oc /\ i = r <=> B d = B oc /\ c d.bb_label i = r')` by
    (rpt strip_tac >> `B d = B oc <=> d = oc` by metis_tac[] >>
     PURE_REWRITE_TAC[ASSUME ``B d = B oc <=> d = oc``] >>
     Cases_on `d = oc` >> ASM_REWRITE_TAC[] >>
     qpat_assum `!b i. MEM b fn.fn_blocks ==> c b.bb_label i = _`
       (fn th => ASM_REWRITE_TAC[MATCH_MP th (ASSUME ``MEM oc fn.fn_blocks``)]) >> decide_tac) >>
  qpat_assum `!b. MEM b fn.fn_blocks ==> lookup_block _ _ = _ /\ _`
    (fn th => MAP_EVERY (strip_assume_tac o MATCH_MP th)
       [ASSUME ``MEM oa fn.fn_blocks``, ASSUME ``MEM oc fn.fn_blocks``]) >>
  qpat_assum `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions ==> c b.bb_label i < _`
    (fn th => MAP_EVERY (assume_tac o MATCH_MP th)
       [CONJ (ASSUME ``MEM oa fn.fn_blocks``) (ASSUME ``a < LENGTH oa.bb_instructions``),
        CONJ (ASSUME ``MEM oc fn.fn_blocks``) (ASSUME ``r < LENGTH oc.bb_instructions``)]) >>
  `EL a' (B oa).bb_instructions = EL a oa.bb_instructions /\
   EL r' (B oc).bb_instructions = EL r oc.bb_instructions` by metis_tac[] >>
  `~MEM (B oa) (MAP B om) /\ ~MEM (B oc) (MAP B om) /\
   (B oa = B oc <=> oa = oc)` by metis_tac[] >>
  ASM_REWRITE_TAC[EVERY_MAP] >> BETA_TAC >> ASM_REWRITE_TAC[] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!b j. MEM b g.fn_blocks /\ _ ==> ?d. _`
        (qspecl_then [`b`, `j`] mp_tac) >>
      impl_tac >- ASM_REWRITE_TAC[] >> strip_tac
      >- (MAP_EVERY (fn p => qpat_assum p mp_tac)
            [`!w. w IN _ ==> _ /\ ~MEM w (EL j b.bb_instructions).inst_outputs`,
             `v IN pointer_derived_vars fn {v}`] >>
          POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
      qpat_assum `!d i. MEM d fn.fn_blocks /\ _ ==> d = oa /\ i = a`
        (qspecl_then [`d`, `i`] mp_tac) >> ASM_REWRITE_TAC[] >>
      strip_tac >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!b j. MEM b g.fn_blocks /\ _ ==> ?d. _`
    (qspecl_then [`b`, `j`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >> strip_tac
  >- (DISJ1_TAC >> ASM_REWRITE_TAC[] >> simp[NoAsms, is_pseudo_def])
  >- (DISJ2_TAC >> rename1 `j = c d.bb_label i` >> qexistsl_tac [`d`, `i`] >>
      qpat_x_assum `B d = b` (SUBST_ALL_TAC o SYM) >> ASM_REWRITE_TAC[] >> metis_tac[]) >>
  DISJ1_TAC >> ASM_REWRITE_TAC[MEM]
QED

Theorem le_aligned_window_redefined:
  wf_function fn /\ wf_function g /\ fn_labels g = fn_labels fn /\
  le_window_alignment (pointer_derived_vars fn {v}) fn g /\
  closing'.bb_label = closing.bb_label /\
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v}) /\
  (!w lbl old out i k. w IN pointer_derived_vars fn {v} /\
     lookup_block lbl fn.fn_blocks = SOME old /\ lookup_block lbl g.fn_blocks = SOME out /\
     i < LENGTH old.bb_instructions /\ k < LENGTH out.bb_instructions /\
     k = ^le_cursor fn g lbl i /\
     RTC (inl_restore_unwritten_edge g w) (closing.bb_label,SUC r') (lbl,k) ==>
     RTC (inl_restore_unwritten_edge fn w) (closing.bb_label,SUC r) (lbl,i)) ==>
  inl_restore_redefined_before_use g closing' r' (pointer_derived_vars g {v})
Proof
  BETA_TAC >> strip_tac >> PURE_REWRITE_TAC[inl_restore_redefined_before_use_at_positions] >>
  rpt gen_tac >> strip_tac >> CCONTR_TAC >> RULE_ASSUM_TAC (REWRITE_RULE [boolTheory.NOT_CLAUSES]) >>
  `w IN pointer_derived_vars fn {v}` by
    (drule_all le_aligned_pointer_subset >> simp[NoAsms, SUBSET_DEF] >>
     disch_then irule >> first_assum ACCEPT_TAC) >>
  `MEM (EL k b.bb_instructions) (fn_insts g)` by
    metis_tac[mem_fn_insts_intro, EL_MEM, lookup_block_MEM] >>
  drule_all le_aligned_readers >> strip_tac >>
  rename1 `lookup_block d.bb_label g.fn_blocks = SOME t` >>
  rename1 `EL k b.bb_instructions = EL i d.bb_instructions` >>
  `b = t /\ k = LENGTH t.bb_instructions - LENGTH d.bb_instructions + i` by
    (match_mp_tac (Q.INST [`fn` |-> `g`] fn_inst_ids_distinct_position_unique) >>
     ASM_REWRITE_TAC[] >> metis_tac[wf_function_def, lookup_block_MEM]) >>
  `d.bb_label = lbl /\ lookup_block lbl fn.fn_blocks = SOME d` by
    metis_tac[lookup_block_label, wf_lookup_block] >>
  `RTC (inl_restore_unwritten_edge fn w) (closing.bb_label,SUC r) (lbl,i)` by
    (qpat_assum `!w lbl old out i k. _ ==> _` (qspecl_then [`w`,`lbl`,`d`,`b`,`i`,`k`] mp_tac) >>
     impl_tac >- (ASM_REWRITE_TAC[optionTheory.THE_DEF] >> metis_tac[]) >>
     disch_then ACCEPT_TAC) >>
  qpat_assum `inl_restore_redefined_before_use fn _ _ _`
    (qspecl_then [`w`,`lbl`,`i`,`d`] mp_tac o REWRITE_RULE [inl_restore_redefined_before_use_at_positions]) >>
  qpat_assum `MEM (Var w) (EL k b.bb_instructions).inst_operands` mp_tac >>
  ASM_REWRITE_TAC[] >> metis_tac[]
QED

Theorem le_restore_discipline_assembly:
  MEM j [16; 25] /\ o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row_djmp_inv j fn /\
  (?P. o2_ptr_ok P fn) /\ ir_supply_covers_fn s fn /\ ^(nb ``^o2_restore_discipline fn``) /\
  g = FST (loadElimDefs$load_elim_function_supplied s fn) /\
  B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) /\ c = ^le_cursor fn g /\
  (!oa a om oc r v. ^(nb ``^phi_window fn oa a om oc r v``) /\
     inl_restore_confined fn oa a om oc r /\ le_window_alignment (pointer_derived_vars fn {v}) fn g ==>
     inl_restore_confined g (B oa) (c oa.bb_label a) (MAP B om) (B oc) (c oc.bb_label r)) /\
  (!oc r v w lbl old out i k. MEM oc fn.fn_blocks /\ r < LENGTH oc.bb_instructions /\
     (EL r oc.bb_instructions).inst_opcode = SETFMP /\ le_window_alignment (pointer_derived_vars fn {v}) fn g /\
     w IN pointer_derived_vars fn {v} /\ lookup_block lbl fn.fn_blocks = SOME old /\
     lookup_block lbl g.fn_blocks = SOME out /\ i < LENGTH old.bb_instructions /\ k < LENGTH out.bb_instructions /\
     k = c lbl i /\ RTC (inl_restore_unwritten_edge g w) (oc.bb_label,SUC (c oc.bb_label r)) (lbl,k) ==>
     RTC (inl_restore_unwritten_edge fn w) (oc.bb_label,SUC r) (lbl,i)) ==>
  ^(nb ``^o2_restore_discipline g``)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  `ssa_form fn` by fs[MEM, o2_fn_row_djmp_inv_def, o2_fn_row_def, wf_ssa_def] >>
  `wf_function g /\ fn_labels g = fn_labels fn /\ le_window_alignment {} fn g` by
    (irule le_window_alignment_supplied >> simp[] >> metis_tac[]) >>
  `lookup_block closing.bb_label g.fn_blocks = SOME closing /\
   ?oc. lookup_block closing.bb_label fn.fn_blocks = SOME oc` by
    metis_tac[wf_lookup_block, loadElimRoundStructureTheory.le_round_current_label_lookup] >>
  pop_assum strip_assume_tac >>
  `oc.bb_label = closing.bb_label /\ B oc = closing /\ MEM oc fn.fn_blocks` by
    metis_tac[lookup_block_label, lookup_block_MEM, optionTheory.THE_DEF] >>
  mp_tac (Q.INST [`D` |-> `{}`, `l` |-> `closing.bb_label`, `b` |-> `oc`,
    `t` |-> `closing`, `k` |-> `r`, `g` |-> `g`, `fn` |-> `fn`] (BETA_RULE le_window_position_source)) >>
  impl_tac >- ASM_REWRITE_TAC[] >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss ()) [MEM,
    ASSUME ``(EL r closing.bb_instructions).inst_opcode = SETFMP``]) >> rename1 `i < LENGTH oc.bb_instructions` >>
  `(EL i oc.bb_instructions).inst_opcode = SETFMP /\ r = c oc.bb_label i` by
    (simp[NoAsms, BETA_RULE (ASSUME ``c = ^le_cursor fn g``)] >>
     metis_tac[optionTheory.THE_DEF]) >>
  qpat_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`oc`,`i`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >>
  disch_then (Q.X_CHOOSE_THEN `oa` (Q.X_CHOOSE_THEN `a` (Q.X_CHOOSE_THEN `om`
    (Q.X_CHOOSE_THEN `v` (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac th))))) >>
  `MEM (EL a oa.bb_instructions) (fn_insts fn)` by metis_tac[mem_fn_insts_intro, EL_MEM] >>
  `le_window_alignment (pointer_derived_vars fn {v}) fn g` by
    (mp_tac (Q.INST [`D` |-> `pointer_derived_vars fn {v}`, `out` |-> `g`, `su` |-> `s`]
       (BETA_RULE le_window_alignment_supplied)) >>
     impl_tac >- (ASM_REWRITE_TAC[] >> conj_tac
       >- metis_tac[le_window_pointers_in_source_names] >> rpt strip_tac >>
       metis_tac[le_generation_outside_window_pointers]) >> metis_tac[]) >>
  qexistsl_tac [`B oa`, `c oa.bb_label a`, `MAP B om`, `v`] >>
  conj_tac
  >- (mp_tac (Q.INST [`r` |-> `i`, `a'` |-> `c oa.bb_label (a:num)`, `r'` |-> `r`]
       le_aligned_window_geometry) >>
     impl_tac >- ASM_REWRITE_TAC[] >>
     disch_then (ACCEPT_TAC o PURE_REWRITE_RULE [ASSUME ``(B:basic_block->basic_block) oc = closing``])) >>
  conj_tac
  >- (qpat_assum `!oa a om oc r v. _ ==> _` (qspecl_then [`oa`,`a`,`om`,`oc`,`i`,`v`] mp_tac) >>
      impl_tac >- ASM_REWRITE_TAC[] >>
      disch_then (ACCEPT_TAC o PURE_REWRITE_RULE
        [ASSUME ``(B:basic_block->basic_block) oc = closing``, SYM (ASSUME ``(r:num) = c oc.bb_label (i:num)``)])) >>
  mp_tac (Q.INST [`closing'` |-> `closing`, `closing` |-> `oc`, `r` |-> `i`, `r'` |-> `r`]
    (BETA_RULE le_aligned_window_redefined)) >>
  impl_tac >-
    (rpt conj_tac >| [first_assum ACCEPT_TAC, first_assum ACCEPT_TAC, first_assum ACCEPT_TAC,
       first_assum ACCEPT_TAC, metis_tac[], first_assum ACCEPT_TAC, ALL_TAC] >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!oc r v w lbl old out i k. _ ==> _`
       (qspecl_then [`oc`,`i`,`v`,`w`,`lbl`,`old`,`out`,`i'`,`k`] mp_tac) >>
     impl_tac >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >> conj_tac >-
       (PURE_REWRITE_TAC[BETA_RULE (ASSUME ``c = ^le_cursor fn g``)] >> BETA_TAC >> first_assum ACCEPT_TAC) >>
       PURE_REWRITE_TAC[SYM (ASSUME ``(r:num) = c oc.bb_label (i:num)``)] >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

(* LoadElimination at positions 17 and 26. *)
Theorem load_elim_function_o2_restore_discipline:
  ^(transform_keep ``[16; 25]`` ``ir_supply_covers_fn s fn``
      ``FST (loadElimDefs$load_elim_function_supplied s fn)``)
Proof
  strip_tac >> qabbrev_tac `g = FST (loadElimDefs$load_elim_function_supplied s fn)` >>
  qabbrev_tac `B = \b. THE (lookup_block b.bb_label g.fn_blocks)` >>
  qabbrev_tac `c = ^le_cursor fn g` >> RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  `wf_function g /\ fn_labels g = fn_labels fn /\ le_window_alignment {} fn g` by
    (irule le_window_alignment_supplied >> simp[] >> metis_tac[]) >>
  drule_all makeSsaRestoreCarryScratchTheory.restore_aligned_block_map >> disch_then (strip_assume_tac o CONJUNCT2) >>
  mp_tac le_restore_discipline_assembly >> impl_tac >- (
  rpt (conj_tac >- (first_assum ACCEPT_TAC ORELSE (qexists_tac `P` >> first_assum ACCEPT_TAC))) >> conj_tac
  >- (rpt gen_tac >> disch_then (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac th) >>
      mp_tac (Q.INST [`a'` |-> `c oa.bb_label (a:num)`, `r'` |-> `c oc.bb_label (r:num)`] le_aligned_window_geometry) >>
      impl_tac >- (ASM_REWRITE_TAC[] >> fs[MEM, o2_fn_row_djmp_inv_def, o2_fn_row_def, wf_ssa_def]) >> strip_tac >>
      PURE_REWRITE_TAC[inl_restore_confined_at_positions] >> qexists_tac `v` >>
      conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >> strip_tac >>
      `w IN pointer_derived_vars fn {v}` by
        (drule_all le_aligned_pointer_subset >> simp[NoAsms, SUBSET_DEF] >> metis_tac[]) >>
      `MEM (EL k b.bb_instructions) (fn_insts g)` by metis_tac[mem_fn_insts_intro, EL_MEM] >>
      drule_all le_aligned_readers >> strip_tac >> rename1 `lookup_block d.bb_label g.fn_blocks = SOME t` >>
      rename1 `EL k b.bb_instructions = EL i d.bb_instructions` >>
      `t = B d /\ lookup_block d.bb_label fn.fn_blocks = SOME d` by metis_tac[wf_lookup_block, optionTheory.SOME_11] >>
      `b = t /\ k = LENGTH t.bb_instructions - LENGTH d.bb_instructions + i` by
        (match_mp_tac (Q.INST [`fn` |-> `g`] fn_inst_ids_distinct_position_unique) >>
         ASM_REWRITE_TAC[] >> metis_tac[wf_function_def, lookup_block_MEM]) >>
      `k = c d.bb_label i` by (PURE_REWRITE_TAC[BETA_RULE (ASSUME ``c = ^le_cursor fn g``)] >> BETA_TAC >> metis_tac[optionTheory.THE_DEF]) >>
      `MEM (Var w) (EL i d.bb_instructions).inst_operands` by metis_tac[] >>
      drule_all makeSsaRestoreCarryScratchTheory.restore_confined_reader_position >>
      disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac) >- (DISJ1_TAC >> metis_tac[]) >>
      DISJ2_TAC >> irule (DISCH_ALL (snd (EQ_IMP_RULE (UNDISCH (Q.INST [`fn` |-> `g`]
        makeSsaRestoreCarryScratchTheory.restore_interior_position))))) >>
      `inl_restore_inside oa a om oc r d i <=> inl_restore_inside (B oa) (c oa.bb_label a) (MAP B om) (B oc) (c oc.bb_label r) (B d) (c d.bb_label i)` by
        (irule o2RestoreInterfaceScratchTheory.restore_inside_at_rank >>
         drule le_window_alignment_positions >>
         disch_then (assume_tac o PURE_REWRITE_RULE [SYM (BETA_RULE (ASSUME ``c = ^le_cursor fn g``))]) >>
         qpat_assum `position_alignment _ _ c _ fn g`
           (mp_tac o PART_MATCH (el 2 o strip_conj o fst o dest_imp)
             makeSsaRestoreCarryScratchTheory.position_alignment_restore_interior o concl) >>
         impl_tac >- (rpt conj_tac >> metis_tac[]) >>
         PURE_REWRITE_TAC[MEM_MAP] >> strip_tac >> rpt conj_tac >> metis_tac[]) >> rpt conj_tac >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> drule le_window_alignment_positions >>
  disch_then (fn th => let val pa = PURE_REWRITE_RULE [SYM (BETA_RULE (ASSUME ``c = ^le_cursor fn g``))] th
    in assume_tac pa >> mp_tac (PART_MATCH (el 3 o strip_conj o fst o dest_imp)
      (Q.INST [`v` |-> `w`, `closing` |-> `oc`, `r'` |-> `c oc.bb_label (r:num)`]
        makeSsaRestoreCarryScratchTheory.position_alignment_path_premises) (concl pa)) end) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >-
    (rpt gen_tac >> strip_tac >> qpat_assum `le_window_alignment _ fn g` (qspecl_then [`l`,`b`,`t`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC[] >> disch_then (mp_tac o CONJUNCT1) >>
     `b.bb_instructions <> []` by metis_tac[wf_function_def, EVERY_MEM, lookup_block_MEM, bb_well_formed_def] >>
     PURE_REWRITE_TAC[BETA_RULE (ASSUME ``c = ^le_cursor fn g``)] >> BETA_TAC >> ASM_REWRITE_TAC[optionTheory.THE_DEF] >>
     qpat_assum `b.bb_instructions <> []` mp_tac >> PURE_REWRITE_TAC[GSYM LENGTH_NIL] >> decide_tac) >>
    simp[MEM] >> rpt strip_tac >> ASM_REWRITE_TAC[] >> drule terminator_opcode_cases >> simp[]) >>
  strip_tac >> irule makeSsaRestoreCarryScratchTheory.restore_unwritten_path_pullback >> ASM_REWRITE_TAC[] >> conj_tac
  >- (qexists_tac `old` >> ASM_REWRITE_TAC[]) >> qexistsl_tac [`c`,`g`,`k`,`w`,`c oc.bb_label r`,`out`] >> ASM_REWRITE_TAC[]) >>
  disch_then ACCEPT_TAC
QED

(* The alignment text of a pass that inserts instructions and neither moves nor
   drops one.  The two end facts and the reader clause are the ones
   restore_confined_insert and restore_redefined_insert ask of the cursor, at
   no dropped position.  Suppliers, all in the pass's carry header:
   o1_fn_shape_at ShapeO2 for wf_function and fn_inst_wf, and
   ir_supply_covers_fn; roots is the window's one DALLOCA output. *)
fun insert_partition_alignment rewrite inserted result = ``
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_covers_fn s fn /\
  roots SUBSET ptr_roots P fn ==>
  ?pairing.
    partition_alignment ^rewrite ^inserted pairing (\l i. F) (\l i. F)
      (pointer_derived_vars fn roots) fn ^result /\
    !l b t.
      lookup_block l fn.fn_blocks = SOME b /\
      lookup_block l (^result).fn_blocks = SOME t ==>
      pairing l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
      pairing l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1 /\
      !k w.
        k < LENGTH t.bb_instructions /\
        (!i. i < LENGTH b.bb_instructions ==> pairing l i <> k) /\
        w IN pointer_derived_vars fn roots /\
        MEM (Var w) (EL k t.bb_instructions).inst_operands ==>
        ?i. i < LENGTH b.bb_instructions /\ k < pairing l i /\
            (!m n. k <= m /\ m < pairing l i /\ n < LENGTH b.bb_instructions ==>
                   pairing l n <> m) /\
            MEM (Var w) (EL i b.bb_instructions).inst_operands``;

(* RevertToAssert turns the JNZ that ends a block into the JMP to one of its
   labels, and puts an ISZERO and an ASSERT, or an ASSERT, before it.
   STATED, NOT PROVED. *)
Theorem rta_transform_function_partition_alignment:
  ^(insert_partition_alignment
      ``\(D:string set) i j. j = i \/
          i.inst_opcode = JNZ /\ j.inst_opcode = JMP /\
          j.inst_outputs = i.inst_outputs /\
          !x. MEM x j.inst_operands ==> MEM x i.inst_operands``
      ``\(D:string set) j. MEM j.inst_opcode [ISZERO; ASSERT] /\
          !w. w IN D ==> ~MEM w j.inst_outputs``
      ``FST (rtaDefs$rta_transform_function_supply s fn)``)
Proof
  strip_tac >>
  qabbrev_tac `g = FST (rtaDefs$rta_transform_function_supply s fn)` >>
  qabbrev_tac `D = pointer_derived_vars fn roots` >>
  `!w. w IN D ==> MEM w s.irs_used_vars` by
    (simp[Abbr `D`] >>
     match_mp_tac (BETA_RULE (Q.INST [`X` |-> `\w:string. MEM w s.irs_used_vars`]
       lowerDloadPtrClosureTheory.pointer_derived_vars_induction)) >>
     conj_tac >- metis_tac[SUBSET_FINITE,ptr_roots_ir_vars,FINITE_LIST_TO_SET,SUBSET_TRANS] >>
     conj_tac
     >- (mp_tac (Q.INST [`f` |-> `fn:ir_function`] ptr_roots_ir_vars) >>
         fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
            venomFnScheduleRunnerTheory.list_subset_def,EVERY_MEM,SUBSET_DEF] >> metis_tac[]) >>
     rpt strip_tac >>
     fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
        venomFnScheduleRunnerTheory.list_subset_def,EVERY_MEM] >>
     metis_tac[fn_ir_vars_member,fn_insts_mem_block]) >>
  qexists_tac `\l k.
    case (lookup_block l fn.fn_blocks, lookup_block l g.fn_blocks) of
      (SOME b,SOME t) =>
        if k < LENGTH b.bb_instructions - 1 then k
        else LENGTH t.bb_instructions - (LENGTH b.bb_instructions - k)
    | _ => k` >>
  qpat_assum `Abbrev (g = _)` (fn g_def => qpat_assum `Abbrev (D = _)` (fn d_def =>
    PURE_REWRITE_TAC (map (GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) [g_def,d_def]))) >>
  simp[partition_alignment_def,prefix_crossed_def,GSYM FORALL_AND_THM,GSYM IMP_CONJ_THM] >>
  rpt gen_tac >> strip_tac >> ASM_REWRITE_TAC[] >>
  `MEM t (FST (rtaDefs$rta_transform_function_supply s fn)).fn_blocks`
    by (simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME “Abbrev (g = FST (rtaDefs$rta_transform_function_supply s fn))”))] >>
        metis_tac[lookup_block_MEM]) >>
  drule (BETA_RULE o2WalkRtaOriginTheory.rta_walk_function_block_fresh_origin) >>
  disch_then (Q.X_CHOOSE_THEN `src` strip_assume_tac) >>
  `src = b` by metis_tac[wf_lookup_block,lookup_block_label,optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC
  >- (ASM_REWRITE_TAC[] >> `!k. LENGTH b.bb_instructions -
          (LENGTH b.bb_instructions - k) = MIN k (LENGTH b.bb_instructions)` by (simp[arithmeticTheory.MIN_DEF] >> decide_tac) >>
      simp[arithmeticTheory.MIN_DEF] >> rpt strip_tac >> gvs[] >> decide_tac) >>
  rename1 `b.bb_instructions = pre ++ [term]` >>
  rename1 `rtaDefs$rta_transform_inst_supply rev.bb_label su term = (tail,su')` >>
  drule_all o2WalkRtaOriginTheory.rta_walk_rewrite >>
  disch_then (Q.X_CHOOSE_THEN `cond` (Q.X_CHOOSE_THEN `pos` (Q.X_CHOOSE_THEN `no_label`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) >>
  `term.inst_outputs = []` by
    (`inst_wf term` by metis_tac[fn_inst_wf_def,MEM_fn_insts,lookup_block_MEM,MEM_APPEND,MEM] >>
     qpat_x_assum `inst_wf term` mp_tac >>
     qpat_assum `term.inst_opcode = JNZ` (fn op_eq => simp[NoAsms,inst_wf_def,op_eq,PULL_EXISTS])) >>
  `?ins last. tail = ins ++ [last] /\
       last.inst_opcode = JMP /\ last.inst_outputs = term.inst_outputs /\
       (!x. MEM x last.inst_operands ==> MEM x term.inst_operands) /\
       (!i. MEM i ins ==> MEM i.inst_opcode [ISZERO; ASSERT] /\
          !w. w IN D ==> ~MEM w i.inst_outputs /\
             (MEM (Var w) i.inst_operands ==> MEM (Var w) term.inst_operands))` by
    (qpat_assum `_ \/ _` strip_assume_tac
     >- (drule fresh_ir_var_contract >> strip_tac >>
         qexistsl_tac [`[mk_iszero_inst iz cond tmp; mk_assert_inst aid (Var tmp)]`,
                       `mk_jmp_inst term.inst_id no_label`] >>
         simp[rtaDefsTheory.mk_jmp_inst_def] >> rpt strip_tac >>
         gvs[rtaDefsTheory.mk_iszero_inst_def,rtaDefsTheory.mk_assert_inst_def] >> metis_tac[])
     >> qexistsl_tac [`[mk_assert_inst aid cond]`,`mk_jmp_inst term.inst_id pos`] >>
     simp[rtaDefsTheory.mk_assert_inst_def,rtaDefsTheory.mk_jmp_inst_def]) >>
  pop_assum strip_assume_tac >>
  `!k. k <= LENGTH pre + 1 ==>
    (if k < LENGTH pre then k else LENGTH pre + LENGTH ins + 1 - (LENGTH pre + 1 - k)) =
    if k < LENGTH pre then k else LENGTH ins + k` by (rpt strip_tac >> simp[] >> decide_tac) >>
  `!k. k < LENGTH pre + LENGTH ins + 1 /\
        (!n. n < LENGTH pre + 1 ==> (if n < LENGTH pre then n else LENGTH ins + n) <> k) ==>
        LENGTH pre <= k /\ k < LENGTH pre + LENGTH ins` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (CCONTR_TAC >> qpat_x_assum `!n. _ ==> _` (qspec_then `k:num` mp_tac) >> fs[])
     >> CCONTR_TAC >> qpat_x_assum `!n. _ ==> _` (qspec_then `LENGTH pre` mp_tac) >>
     simp[] >> decide_tac) >>
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[] >>
  rpt (gen_tac ORELSE conj_tac ORELSE DISCH_TAC) >>
  TRY (decide_tac >> NO_TAC)
  >- (Cases_on `k < LENGTH pre`
      >- (`k < LENGTH pre + LENGTH ins` by decide_tac >>
          asm_simp_tac (srw_ss()) [EL_APPEND_EQN]) >>
      `k = LENGTH pre` by decide_tac >> asm_simp_tac (srw_ss()) [EL_APPEND_EQN] >>
      disj2_tac >> qpat_assum `term.inst_operands = _` (fn operands =>
        qpat_assum `!x. MEM x last.inst_operands ==> _`
          (ACCEPT_TAC o REWRITE_RULE [operands,MEM]))) >>
  qpat_assum `k < _ /\ _` strip_assume_tac >>
  `LENGTH pre <= k /\ k < LENGTH pre + LENGTH ins` by
    (qpat_assum `!k. _ ==> LENGTH pre <= k /\ _` (qspec_then `k:num` mp_tac) >>
     impl_tac
     >- (conj_tac
         >- decide_tac >>
         gen_tac >> rename1 `n < LENGTH pre + 1 ==> _` >>
         qpat_assum `!n. n < LENGTH pre + 1 ==> _` (qspec_then `n:num` mp_tac) >>
         Cases_on `n < LENGTH pre` >>
         pop_assum (fn ordering => simp[NoAsms,ordering]) >> decide_tac) >> simp[]) >>
  `k - LENGTH pre < LENGTH ins` by decide_tac >>
  `EL k (pre ++ ins ++ [last]) = EL (k - LENGTH pre) ins` by
    (PURE_REWRITE_TAC[GSYM APPEND_ASSOC,EL_APPEND_EQN] >> simp[] >> rw[] >> decide_tac) >>
  `MEM (EL (k - LENGTH pre) ins) ins` by simp[EL_MEM] >>
  (qpat_assum `!i. MEM i ins ==> _` (qspec_then `EL (k - LENGTH pre) ins` mp_tac) >>
   impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
   disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >> ASM_REWRITE_TAC[])
  >- metis_tac[MEM] >- metis_tac[] >>
  qexists_tac `LENGTH pre` >> asm_simp_tac (srw_ss()) [EL_APPEND_EQN] >>
  rpt conj_tac >> TRY (decide_tac >> NO_TAC) >>
  TRY (gen_tac >> rename1 `n < LENGTH pre + 1` >>
       Cases_on `n < LENGTH pre` >>
       asm_simp_tac (srw_ss()) [] >> decide_tac >> NO_TAC) >>
  metis_tac[MEM,operand_distinct]
QED

(* RevertToAssert at position 22.  ir_supply_inst_ok: the walk's fold hands it to
   every step (rows_step_contract_if, o2StepFactSchedule). *)
Theorem rta_transform_function_o2_restore_discipline:
  ^(transform_keep ``[21]`` ``ir_supply_covers_fn s fn /\ ir_supply_inst_ok s``
      ``FST (rtaDefs$rta_transform_function_supply s fn)``)
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)`
    by fs[o1_fn_shape_at_def,fn_shape_ok_at_def] >>
  `ssa_form fn /\ ALL_DISTINCT (fn_labels fn)`
    by fs[o2_fn_row_djmp_inv_def,o2_fn_row_def,venomWeakSsaDefsTheory.ssa_weak_def,wf_function_def] >>
  qabbrev_tac `g = FST (rtaDefs$rta_transform_function_supply s fn)` >>
  `wf_function g /\ fn_labels g = fn_labels fn /\ ssa_form g` by
    (simp[Abbr `g`,rtaCorrectnessTheory.rta_preserves_wf_function,rtaCorrectnessTheory.rta_preserves_ssa_form] >>
     metis_tac[o2WalkRtaCfgTheory.rta_walk_graph]) >>
  qpat_assum `Abbrev (g = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >> rpt gen_tac >> strip_tac >> qabbrev_tac `B = \b. THE (lookup_block b.bb_label g.fn_blocks)` >>
  mp_tac (Q.INST [`g` |-> `g:ir_function`] makeSsaRestoreCarryScratchTheory.restore_aligned_block_map) >>
  impl_tac >- simp[Abbr `B`] >> strip_tac >>
  `?oc. MEM oc fn.fn_blocks /\ closing = B oc` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >> qpat_x_assum `closing = B oc` SUBST_ALL_TAC >> qabbrev_tac `Ins = \(D:string set) i. MEM i.inst_opcode [ISZERO; ASSERT] /\
          !w. w IN D ==> ~MEM w i.inst_outputs` >>
  qabbrev_tac `R = \(D:string set) i j. j = i \/ i.inst_opcode = JNZ /\ j.inst_opcode = JMP /\
          j.inst_outputs = i.inst_outputs /\ (!x. MEM x j.inst_operands ==> MEM x i.inst_operands)` >>
  qpat_assum `Abbrev (g = _)` (fn head => qpat_assum `Abbrev (R = _)` (fn rel =>
    qpat_assum `Abbrev (Ins = _)` (fn insert =>
      ASSUME_TAC (Q.GEN `roots` (PURE_REWRITE_RULE
        (map (GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) [head,rel,insert]) rta_transform_function_partition_alignment))))) >>
  qpat_assum `!roots. wf_function fn /\ fn_inst_wf fn /\ _ ==> _` (qspec_then `{}:string set` mp_tac) >>
  impl_tac >- simp[] >> disch_then (Q.X_CHOOSE_THEN `c0` strip_assume_tac) >>
  `lookup_block oc.bb_label fn.fn_blocks = SOME oc /\
   lookup_block oc.bb_label g.fn_blocks = SOME (B oc)` by metis_tac[wf_lookup_block] >>
  drule_all partition_alignment_source >>
  qpat_assum `Abbrev (R = _)` (fn rel => qpat_assum `Abbrev (Ins = _)` (fn insert =>
    PURE_REWRITE_TAC (map (REWRITE_RULE [markerTheory.Abbrev_def]) [rel,insert]))) >>
  qpat_assum `(EL r (B oc).bb_instructions).inst_opcode = SETFMP`
    (fn opcode => simp[NoAsms,opcode]) >>
  disch_then (Q.X_CHOOSE_THEN `r0` strip_assume_tac) >>
  `(EL r0 oc.bb_instructions).inst_opcode = SETFMP` by metis_tac[] >>
  `EL r (B oc).bb_instructions = EL r0 oc.bb_instructions` by metis_tac[] >>
  qpat_x_assum `r = c0 _ _` kall_tac >>
  qpat_x_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`oc`,`r0`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >> disch_then (Q.X_CHOOSE_THEN `oa` (Q.X_CHOOSE_THEN `a` (Q.X_CHOOSE_THEN `om`
    (Q.X_CHOOSE_THEN `v` (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac th))))) >>
  `{v} SUBSET ptr_roots P fn` by
    (simp[ptr_roots_def] >> disj1_tac >> disj2_tac >>
     qexists_tac `EL a oa.bb_instructions` >> simp[inst_output_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  qabbrev_tac `D = pointer_derived_vars fn {v}` >>
  qpat_x_assum `partition_alignment _ _ c0 _ _ _ _ _` kall_tac >> qpat_x_assum `!l b t. _ ==> c0 _ _ = _ /\ _` kall_tac >>
  qpat_x_assum `!roots. wf_function fn /\ fn_inst_wf fn /\ _ ==> _` (qspec_then `{v}:string set` mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >> simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
    (ASSUME “Abbrev (D = pointer_derived_vars fn {v})”))] >>
  disch_then (Q.X_CHOOSE_THEN `c` strip_assume_tac) >>
  `!b k. MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions ==>
      c b.bb_label k < LENGTH (B b).bb_instructions /\
      R D (EL k b.bb_instructions) (EL (c b.bb_label k) (B b).bb_instructions)` by
    (rpt gen_tac >> strip_tac >> qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
       (qspecl_then [`b.bb_label`,`b`,`(B:basic_block -> basic_block) b`] mp_tac o REWRITE_RULE [partition_alignment_def]) >>
     impl_tac >- metis_tac[wf_lookup_block] >>
     disch_then (qspec_then `k:num` mp_tac o CONJUNCT1 o CONJUNCT2) >> simp[Abbr `R`]) >>
  `!i t. R D i t /\ i.inst_opcode <> JNZ ==> t = i` by rw[Abbr `R`] >>
  `c oc.bb_label r0 = r` by
    (qpat_assum `!b k. _ ==> _ /\ R _ _ _` (qspecl_then [`oc`,`r0`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >>
     `EL (c oc.bb_label r0) (B oc).bb_instructions = EL r0 oc.bb_instructions`
       by (qpat_assum `!i t. R _ _ _ /\ _ ==> _` irule >> asm_simp_tac (srw_ss()) []) >>
     `fn_inst_ids_distinct g` by fs[wf_function_def] >>
     mp_tac (Q.INST [`fn` |-> `g:ir_function`,`bb` |-> `(B:basic_block -> basic_block) oc`,
       `cb` |-> `(B:basic_block -> basic_block) oc`,
       `i` |-> `c oc.bb_label (r0:num)`,`j` |-> `r:num`] fn_inst_ids_distinct_position_unique) >>
     asm_simp_tac (srw_ss()) []) >>
  qabbrev_tac `a' = c oa.bb_label a` >>
  `a' < LENGTH (B oa).bb_instructions /\ EL a' (B oa).bb_instructions = EL a oa.bb_instructions` by
    (qpat_assum `!b k. _ ==> _ /\ R _ _ _` (qspecl_then [`oa`,`a`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >> asm_simp_tac (srw_ss()) [Abbr `a'`] >>
     qpat_assum `!i t. R _ _ _ /\ _ ==> _` irule >> asm_simp_tac (srw_ss()) []) >>
  `pointer_derived_vars g {v} SUBSET D` by
    (mp_tac (Q.INST [`rewrite` |-> `R`,`inserted` |-> `Ins`,`D` |-> `D:string set`,
       `moved` |-> `\l i. F`,`dropped` |-> `\l i. F`,`fn` |-> `fn:ir_function`,`g` |-> `g:ir_function`,`roots` |-> `{v}`]
       (INST [mk_var ("pairing", “:string -> num -> num”) |-> “c:string -> num -> num”] partition_alignment_pointer_subset)) >>
     impl_tac >- (asm_simp_tac (srw_ss()) [Abbr `D`,Abbr `R`,Abbr `Ins`,DISJ_IMP_THM,FORALL_AND_THM] >>
       rpt strip_tac >> TRY (qpat_x_assum `_ = i:instruction` SUBST_ALL_TAC) >> ASM_REWRITE_TAC[] >>
       TRY (qexists_tac `w` >> ASM_REWRITE_TAC[]) >> qpat_x_assum `is_pointer_preserving_op _` mp_tac >>
       asm_simp_tac (srw_ss()) [is_pointer_preserving_op_def]) >>
     simp[Abbr `D`]) >>
  `!t. MEM t (fn_insts g) /\ t.inst_opcode = JMP ==> inst_shape_ok_at ShapeO2 t` by
    (rpt strip_tac >> drule fn_insts_mem_block >> strip_tac >>
     qpat_assum `MEM bb g.fn_blocks` (mp_tac o REWRITE_RULE
       [REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME “Abbrev (g = FST (rtaDefs$rta_transform_function_supply s fn))”)]) >>
     disch_then (mp_tac o MATCH_MP (BETA_RULE o2WalkRtaOriginTheory.rta_walk_function_block_origin)) >>
     strip_tac >> fs[MEM_APPEND]
     >- metis_tac[MEM_fn_insts,EVERY_MEM]
     >- metis_tac[MEM_fn_insts,MEM_APPEND,EVERY_MEM] >>
     drule_all_then strip_assume_tac o2WalkRtaOriginTheory.rta_walk_rewrite >>
     qpat_x_assum `MEM t tail` mp_tac >> asm_simp_tac (srw_ss()) [MEM] >> rpt strip_tac >>
     qpat_x_assum `t.inst_opcode = JMP` mp_tac >>
     qpat_x_assum `t = _` SUBST_ALL_TAC >> simp[NoAsms,rtaDefsTheory.mk_assert_inst_def,rtaDefsTheory.mk_iszero_inst_def,rtaDefsTheory.mk_jmp_inst_def] >>
     simp[Once inst_shape_ok_at_def,unitShapeDefsTheory.is_read0_opcode_def] >>
     simp[Once o2_label_positions_ok_def] >> simp[Once unitShapeDefsTheory.label_positions_ok_def]) >>
  qabbrev_tac `RW = \(D:string set) i t. R D i t /\ MEM i (fn_insts fn) /\ MEM t (fn_insts g)` >>
  `partition_alignment RW Ins c (\l i. F) (\l i. F) D fn g` by
    (qpat_assum `partition_alignment R _ _ _ _ _ _ _` mp_tac >>
     simp[NoAsms,Abbr `RW`,partition_alignment_def] >> disch_then (fn th => rpt gen_tac >> strip_tac >>
       assume_tac (Q.SPECL [`l`,`b`,`t`] th)) >> res_tac >> asm_simp_tac (srw_ss()) [] >>
     rpt strip_tac >> res_tac >> metis_tac[MEM_fn_insts,EL_MEM,lookup_block_MEM]) >>
  `!i t dst. RW D i t /\ MEM dst (extend_window_targets t) ==> MEM dst (extend_window_targets i)` by
    (rw[Abbr `RW`,Abbr `R`] >> ASM_REWRITE_TAC[] >>
     `inst_shape_ok_at ShapeO2 i /\ inst_shape_ok_at ShapeO2 t` by metis_tac[EVERY_MEM] >>
     qpat_x_assum `MEM dst (extend_window_targets t)` mp_tac >>
     qpat_assum `inst_shape_ok_at ShapeO2 i` (PURE_REWRITE_TAC o single o GSYM o MATCH_MP inst_shape_ok_at_full_targets) >>
     qpat_assum `inst_shape_ok_at ShapeO2 t` (PURE_REWRITE_TAC o single o GSYM o MATCH_MP inst_shape_ok_at_full_targets) >>
     asm_simp_tac (srw_ss()) [get_successors_def,is_terminator_def,MEM_MAP,MEM_FILTER] >> metis_tac[]) >>
  `!t k. MEM t g.fn_blocks /\ k < LENGTH t.bb_instructions ==>
      Ins D (EL k t.bb_instructions) \/
      ?b i. MEM b fn.fn_blocks /\ t = B b /\ i < LENGTH b.bb_instructions /\
        k = c b.bb_label i /\ RW D (EL i b.bb_instructions) (EL k t.bb_instructions)` by
    (rpt gen_tac >> strip_tac >> `?b. MEM b fn.fn_blocks /\ t = B b` by metis_tac[MEM_MAP] >>
     pop_assum strip_assume_tac >> `lookup_block b.bb_label fn.fn_blocks = SOME b /\
       lookup_block b.bb_label g.fn_blocks = SOME t` by metis_tac[wf_lookup_block] >>
     drule_all partition_alignment_source >> BETA_TAC >> metis_tac[]) >>
  `!b i k. MEM b fn.fn_blocks /\ i < k /\ k < LENGTH b.bb_instructions ==> c b.bb_label i < c b.bb_label k` by
    (rpt strip_tac >> qpat_assum `partition_alignment RW _ _ _ _ _ _ _`
       (qspecl_then [`b.bb_label`,`b`,`(B:basic_block -> basic_block) b`] mp_tac o REWRITE_RULE [partition_alignment_def]) >>
     simp[prefix_crossed_def] >> metis_tac[wf_lookup_block]) >>
  `!b. MEM b fn.fn_blocks ==> (MEM (B b) (MAP B om) <=> MEM b om)` by
    (qpat_assum `EVERY _ om` mp_tac >> qpat_assum `!b d. _ ==> (B b = B d <=> _)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[MEM_MAP,EVERY_MEM] >> metis_tac[]) >>
  `MEM (HD fn.fn_blocks) fn.fn_blocks` by (qpat_assum `wf_function fn` (mp_tac o REWRITE_RULE [wf_function_def,fn_has_entry_def]) >> Cases_on `fn.fn_blocks` >> simp[]) >>
  `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions ==>
      (b = oc <=> B b = B oc) /\ (b = oc /\ i = r0 <=> B b = B oc /\ c b.bb_label i = r) /\
      (^(nb ``^phi_region oa a om oc r0 b (i:num)``) <=>
       ^(nb ``^phi_region ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r (B b) ((c:string -> num -> num) b.bb_label i)``))` by
    (rpt gen_tac >> strip_tac >>
     `(b = oa ==> (a < i <=> a' < c b.bb_label i)) /\
       (b = oc ==> (i <= r0 <=> c b.bb_label i <= r) /\ (i = r0 <=> c b.bb_label i = r))`
       by (simp[Abbr `a'`] >> metis_tac[DECIDE “x < y:num \/ x = y \/ y < x”,
             DECIDE “x < y:num ==> ~(y <= x) /\ x <> y”,DECIDE “x <= y:num <=> x < y \/ x = y”]) >>
     conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >> irule makeSsaRestoreCarryScratchTheory.restore_window_region_at_rank >> metis_tac[]) >>
  qexistsl_tac [`(B:basic_block -> basic_block) oa`,`a':num`,`MAP B om`] >> Q.SUBGOAL_THEN `^(nb ``^phi_window g ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r v``)` ASSUME_TAC
  >- (match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`oa` |-> `oa:basic_block`,`om` |-> `om:basic_block list`,
       `oc` |-> `oc:basic_block`,`a` |-> `a:num`,`r` |-> `r0:num`,`v` |-> `v:string`]
       makeSsaRestoreCarryScratchTheory.restore_window_geometry_insert) >>
     qpat_assum `MEM oa fn.fn_blocks /\ MEM oc fn.fn_blocks /\ EVERY _ om /\ _` mp_tac >>
     simp[NoAsms] >> disch_then (fn source =>
       PURE_ONCE_REWRITE_TAC [EQT_INTRO source] >> map_every assume_tac (CONJUNCTS source)) >>
     qpat_assum `EVERY _ om` (assume_tac o SIMP_RULE (srw_ss()) [EVERY_MEM]) >>
     asm_simp_tac (srw_ss()) [EVERY_MAP,EVERY_MEM,MEM_MAP,MAP_MAP_o,MAP_EQ_f] >> rpt conj_tac
     >- FIRST_ASSUM ACCEPT_TAC
     >- (qpat_assum `oa <> oc ==> _ /\ (!b k lbl. _)` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> simp[NoAsms,MEM_MAP] >> metis_tac[])
     >- metis_tac[] >- metis_tac[]
     >- (rpt strip_tac >> rename1 `k < LENGTH dst.bb_instructions` >>
         `MEM dst g.fn_blocks /\ MEM (B oa) g.fn_blocks` by (simp[MEM_MAP] >> metis_tac[]) >>
         CCONTR_TAC >> qpat_assum `EL a' (B oa).bb_instructions = _` (fn th =>
           `MEM v (EL a' (B oa).bb_instructions).inst_outputs` by asm_simp_tac (srw_ss()) [th]) >>
         mp_tac (Q.SPECL [`g`,`(B:basic_block -> basic_block) oa`,`EL a' ((B:basic_block -> basic_block) oa).bb_instructions`,
           `dst`,`EL k dst.bb_instructions`,`v`] ssa_unique_output_block) >>
         impl_tac >- asm_simp_tac (srw_ss()) [EL_MEM] >> strip_tac >>
         qpat_x_assum `dst = B y` kall_tac >> qpat_x_assum `B oa = dst` (SUBST_ALL_TAC o SYM) >>
         mp_tac (Q.SPECL [`g`,`(B:basic_block -> basic_block) oa`,`v`,`k:num`,`a':num`] ssa_form_no_dup_in_block) >>
         asm_simp_tac (srw_ss()) [])
     >- (rpt gen_tac >> strip_tac >> rename1 `pos < LENGTH dst.bb_instructions` >>
         qpat_assum `!t k. MEM t g.fn_blocks /\ k < _ ==> _` (qspecl_then [`dst`,`pos:num`] mp_tac) >>
         impl_tac >- (simp[MEM_MAP] >> metis_tac[]) >>
         qpat_assum `(EL pos dst.bb_instructions).inst_opcode = PHI` (fn th =>
           simp[NoAsms,Abbr `Ins`,Abbr `RW`,Abbr `R`,th]) >>
         disch_then (Q.X_CHOOSE_THEN `src` (Q.X_CHOOSE_THEN `idx` strip_assume_tac)) >>
         `w IN D` by metis_tac[SUBSET_DEF] >>
         qpat_assum `EL pos dst.bb_instructions = EL idx src.bb_instructions` SUBST1_TAC >>
         mp_tac (Q.INST [`opening` |-> `oa:basic_block`,`closing` |-> `oc:basic_block`,
           `mids` |-> `om:basic_block list`,`j` |-> `a:num`,`r` |-> `r0:num`,
           `i` |-> `EL idx src.bb_instructions`] o2_restore_window_phi_no_read) >>
         PURE_REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
           (ASSUME “Abbrev (D = pointer_derived_vars fn {v})”))] >>
         impl_tac >- (ASM_REWRITE_TAC[] >> metis_tac[MEM_fn_insts,EL_MEM]) >> disch_then ACCEPT_TAC)
     >> rpt gen_tac >> strip_tac >> rename1 `pos < LENGTH dst.bb_instructions` >>
     qpat_assum `!t k. MEM t g.fn_blocks /\ k < _ ==> _` (qspecl_then [`dst`,`pos:num`] mp_tac) >>
     impl_tac >- (simp[MEM_MAP] >> metis_tac[]) >>
     disch_then (DISJ_CASES_THEN2 ASSUME_TAC
       (Q.X_CHOOSE_THEN `src` (Q.X_CHOOSE_THEN `idx` strip_assume_tac)))
     >- (qpat_assum `Ins D (EL pos dst.bb_instructions)` mp_tac >> simp[NoAsms,Abbr `Ins`,DISJ_IMP_THM] >>
         rpt strip_tac >> asm_simp_tac (srw_ss()) []) >>
     disj2_tac >> qexistsl_tac [`src`,`idx:num`] >>
     qpat_x_assum `dst = B src` SUBST_ALL_TAC >> qpat_x_assum `pos = c _ _` SUBST_ALL_TAC >>
     qpat_x_assum `B src = B _` (PURE_REWRITE_TAC o single o GSYM) >>
     qpat_assum `!b i. _ ==> (b = oc <=> _) /\ _` (qspecl_then [`src`,`idx:num`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC[] >>
     disch_then (fn rank => map_every assume_tac (CONJUNCTS (SIMP_RULE (srw_ss()) [MEM_MAP] rank))) >>
     ASM_REWRITE_TAC[] >> conj_tac >-
       (qpat_assum `(if oa = oc then _ else _) <=> _` mp_tac >>
        `(B oa = B oc) <=> (oa = oc)` by metis_tac[] >> pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
        POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `oa = oc` >> simp[]) >>
     qpat_assum `RW D _ _` mp_tac >> simp[NoAsms,Abbr `RW`,Abbr `R`] >> strip_tac
     >- (qpat_assum `EL (c _ _) _ = EL idx _` SUBST1_TAC >> simp[NoAsms]) >>
     qpat_assum `(EL idx src.bb_instructions).inst_opcode = JNZ` (fn old =>
       qpat_assum `(EL (c _ _) _).inst_opcode = JMP` (fn new => simp[NoAsms,old,new])) >>
     rpt strip_tac >> qpat_assum `!i t dst. RW _ _ _ /\ _ ==> _` irule >>
     qexists_tac `EL (c src.bb_label idx) ((B:basic_block -> basic_block) src).bb_instructions` >>
     BETA_TAC >> ASM_REWRITE_TAC[]) >>
  qpat_assum `g.fn_blocks = MAP B fn.fn_blocks` (fn blocks =>
    qpat_assum `MEM (B oa) g.fn_blocks /\ _` (fn window =>
      PURE_ONCE_REWRITE_TAC (CONJUNCTS (SIMP_RULE (srw_ss()) [blocks] window)))) >>
  ASM_REWRITE_TAC[] >> conj_tac
  >- (`(B oc).bb_label = oc.bb_label` by metis_tac[] >>
      qpat_assum `MEM (B oa) g.fn_blocks /\ _` (mp_tac o List.last o CONJUNCTS) >>
      qpat_assum `g.fn_blocks = MAP B fn.fn_blocks` (fn blocks =>
        qpat_assum `HD g.fn_blocks = _` (fn entry =>
          qpat_assum `(B oc).bb_label = _` (fn lbl =>
            POP_ASSUM_LIST (K ALL_TAC) >> simp[blocks,entry,lbl] >> metis_tac[])))) >>
  `B = (\b. THE (lookup_block b.bb_label g.fn_blocks))` by simp[Abbr `B`] >>
  `a' = c oa.bb_label a` by simp[Abbr `a'`] >>
  `r = c oc.bb_label r0` by (qpat_assum `c oc.bb_label r0 = r` (ACCEPT_TAC o SYM)) >>
  `!i j w. R D i j /\ w IN D /\ MEM (Var w) j.inst_operands ==>
         MEM (Var w) i.inst_operands` by
    (rpt gen_tac >> strip_tac >> qpat_assum `R D _ _` mp_tac >> simp[NoAsms,Abbr `R`] >>
     disch_then (DISJ_CASES_THEN2 SUBST_ALL_TAC strip_assume_tac) >- FIRST_ASSUM ACCEPT_TAC >>
     qpat_assum `!x. MEM x _.inst_operands ==> _` (qspec_then `Var w` MATCH_MP_TAC) >>
     FIRST_ASSUM ACCEPT_TAC) >>
  `!l b t k w.
     lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t /\
     k < LENGTH t.bb_instructions /\ (!n. n < LENGTH b.bb_instructions ==> c l n <> k) /\
     w IN D /\ MEM (Var w) (EL k t.bb_instructions).inst_operands ==>
     ?i. i < LENGTH b.bb_instructions /\ k < c l i /\
         (!m n. k <= m /\ m < c l i /\ n < LENGTH b.bb_instructions ==> c l n <> m) /\
         MEM (Var w) (EL i b.bb_instructions).inst_operands` by
    (qpat_assum `!l b t. _ ==> c l (LENGTH b.bb_instructions) = _ /\ _` mp_tac >>
       qpat_assum `g.fn_blocks = MAP B fn.fn_blocks` (fn blocks =>
         POP_ASSUM_LIST (K ALL_TAC) >> REWRITE_TAC[blocks]) >>
       disch_then (fn bounds => rpt gen_tac >> strip_tac >> mp_tac (Q.SPECL [`l`,`b`,`t`] bounds)) >>
       impl_tac >- ASM_REWRITE_TAC[] >>
       disch_then (qspecl_then [`k:num`,`w`] mp_tac o CONJUNCT2 o CONJUNCT2) >>
       impl_tac >- ASM_REWRITE_TAC[] >> disch_then (Q.X_CHOOSE_THEN `i` strip_assume_tac) >>
       qexists_tac `i:num` >> ASM_REWRITE_TAC[] >> metis_tac[]) >>
  conj_tac
  >- (match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`oa` |-> `oa:basic_block`,`om` |-> `om:basic_block list`,
         `oc` |-> `oc:basic_block`,`a` |-> `a:num`,`r` |-> `r0:num`,`v` |-> `v:string`,`cursor` |-> `c:string -> num -> num`,
         `rewrite` |-> `R`,`inserted` |-> `Ins`,`dropped` |-> `\l i. F`] makeSsaRestoreCarryScratchTheory.restore_confined_insert) >>
       PURE_REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME “Abbrev (D = pointer_derived_vars fn {v})”))] >>
       BETA_TAC >> REWRITE_TAC[] >> rpt conj_tac >> FIRST_ASSUM (FIRST o map ACCEPT_TAC o CONJUNCTS)) >>
  match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`oc` |-> `oc:basic_block`,`r` |-> `r0:num`,`v` |-> `v:string`,
       `cursor` |-> `c:string -> num -> num`,`rewrite` |-> `RW`,`inserted` |-> `Ins`,`dropped` |-> `\l i. F`]
       makeSsaRestoreCarryScratchTheory.restore_redefined_insert) >>
  PURE_REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
    (ASSUME “Abbrev (D = pointer_derived_vars fn {v})”))] >>
  BETA_TAC >> REWRITE_TAC[] >> rpt conj_tac >> TRY (FIRST_ASSUM (FIRST o map ACCEPT_TAC o CONJUNCTS))
  >- (qpat_assum `!l b t. _ ==> c l (LENGTH b.bb_instructions) = _ /\ _` mp_tac >>
      qpat_assum `g.fn_blocks = MAP B fn.fn_blocks` (fn blocks =>
        POP_ASSUM_LIST (K ALL_TAC) >> REWRITE_TAC[blocks]) >> metis_tac[])
  >- (simp[NoAsms,Abbr `RW`,Abbr `R`] >> rpt gen_tac >>
      disch_then (strip_assume_tac o CONJUNCT1) >> ASM_REWRITE_TAC[])
  >- (rpt strip_tac >> qpat_assum `!i t dst. RW _ _ _ /\ _ ==> _` irule >>
      qexists_tac `j':instruction` >> ASM_REWRITE_TAC[])
  >- (rpt strip_tac >> `R D i j'` by (qpat_assum `RW D _ _` mp_tac >> simp[NoAsms,Abbr `RW`]) >>
      qpat_assum `!i j w. R _ _ _ /\ _ ==> _` (qspecl_then [`i`,`j':instruction`,`w`] MATCH_MP_TAC) >> ASM_REWRITE_TAC[])
  >> rpt gen_tac >> strip_tac >> qpat_assum `Ins D _` mp_tac >> simp[NoAsms,Abbr `Ins`] >>
  disch_then (qspec_then `w` MATCH_MP_TAC o CONJUNCT2) >> FIRST_ASSUM ACCEPT_TAC
QED

(* InternalReturnCopyForwarding at position 24, by name and statement only.
   obs is the context the pass reads, the runner's observed one, which is not
   C in general. *)
Theorem ircf_transform_function_o2_restore_discipline:
  ^(transform_keep ``[23]`` ``
      lookup_unique_function fn.fn_name obs.ctx_functions = SOME fn``
      ``internalReturnCopyFwdDefs$ircf_transform_function
          (readonlyMemoryArgsDefs$icf_fn_meta_of obs) obs.ctx_functions
          (readonlyMemoryArgsDefs$readonly_mem_analyze obs) fn``)
Proof
  cheat
QED

(* LowerDload turns a DLOAD into an MLOAD and a DLOADBYTES into a CODECOPY,
   and puts an ALLOCA, an ADD and a CODECOPY, or an ADD, before it.
   STATED, NOT PROVED. *)
Theorem lower_dload_function_partition_alignment:
  ^(insert_partition_alignment
      ``\(D:string set) i j. j = i \/
          (i.inst_opcode = DLOAD /\ j.inst_opcode = MLOAD \/
           i.inst_opcode = DLOADBYTES /\ j.inst_opcode = CODECOPY) /\
          j.inst_outputs = i.inst_outputs /\
          !w. w IN D /\ MEM (Var w) j.inst_operands ==>
              MEM (Var w) i.inst_operands``
      ``\(D:string set) j. MEM j.inst_opcode [ALLOCA; ADD; CODECOPY] /\
          !w. w IN D ==> ~MEM w j.inst_outputs``
      ``FST (lowerDloadDefs$lower_dload_function_supply s fn)``)
Proof
  strip_tac >>
  qabbrev_tac `g = FST (lowerDloadDefs$lower_dload_function_supply s fn)` >>
  qabbrev_tac `D = pointer_derived_vars fn roots` >>
  `!w. w IN D ==> MEM w s.irs_used_vars` by
    (strip_tac >>
     `D SUBSET fn_pv P fn` by
       (simp[Abbr `D`,fn_pv_def] >> irule lowerDloadPtrClosureTheory.pointer_derived_vars_mono >> metis_tac[FINITE_ptr_roots,SUBSET_FINITE]) >>
     fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
        venomFnScheduleRunnerTheory.list_subset_def,EVERY_MEM,SUBSET_DEF] >>
     metis_tac[fn_pv_ir_vars,SUBSET_DEF]) >>
  `lowerDloadDefs$lower_dload_function_supply s fn = (g,SND (lowerDloadDefs$lower_dload_function_supply s fn))`
    by simp[Abbr `g`,pairTheory.PAIR] >>
  qabbrev_tac `idx = \l. @j. j < LENGTH fn.fn_blocks /\
     lookup_block l fn.fn_blocks = SOME (EL j fn.fn_blocks)` >>
  qabbrev_tac `start = \l. SND (lowerDloadDefs$lower_dload_blocks_supply s (TAKE (idx l) fn.fn_blocks))` >>
  qexists_tac `\l k. let ins = (THE (lookup_block l fn.fn_blocks)).bb_instructions in
     if k < LENGTH ins then PRE (LENGTH (FST (lowerDloadDefs$lower_dload_insts_supply (start l) (TAKE (SUC k) ins))))
     else LENGTH (FST (lowerDloadDefs$lower_dload_insts_supply (start l) ins))` >>
  qpat_assum `Abbrev (g = _)` (fn head => qpat_assum `Abbrev (D = _)` (fn names =>
    PURE_REWRITE_TAC (map (GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) [head,names]))) >>
  simp[partition_alignment_def,prefix_crossed_def,GSYM FORALL_AND_THM,GSYM IMP_CONJ_THM] >>
  rpt gen_tac >> strip_tac >> ASM_REWRITE_TAC[] >>
  `idx l < LENGTH fn.fn_blocks /\ EL (idx l) fn.fn_blocks = b` by
    (simp[NoAsms,Abbr `idx`] >> SELECT_ELIM_TAC >> ASM_REWRITE_TAC[] >>
     simp[] >> metis_tac[lookup_block_MEM,MEM_EL]) >>
  drule_all lowerDloadConfiguredOriginsTheory.lower_dload_function_supply_block_at >>
  disch_then (Q.X_CHOOSE_THEN `bp` (Q.X_CHOOSE_THEN `u0` (Q.X_CHOOSE_THEN `is`
    (Q.X_CHOOSE_THEN `u1` (Q.X_CHOOSE_THEN `bs` strip_assume_tac))))) >>
  `t = b with bb_instructions := is` by
    (`MEM (b with bb_instructions := is) g.fn_blocks` by (simp[MEM_APPEND,MEM] >> metis_tac[]) >>
     `ALL_DISTINCT (fn_labels g)` by metis_tac[wf_function_def,o1ContractLowerDloadTheory.lower_dload_function_supply_labels] >>
     `lookup_block l g.fn_blocks = SOME (b with bb_instructions := is)` by
       (irule MEM_lookup_block >> simp[GSYM fn_labels_def] >> metis_tac[lookup_block_label]) >>
     fs[]) >>
  `start l = u0` by simp[Abbr `start`] >>
  qabbrev_tac `ins = b.bb_instructions` >>
  `lowerDloadDefs$lower_dload_insts_supply u0 ins = (is,u1)` by (simp[Abbr `ins`] >> metis_tac[]) >>
  qabbrev_tac `cursor = \k. PRE (LENGTH (FST (lowerDloadDefs$lower_dload_insts_supply u0 (TAKE (SUC k) ins))))` >>
  `!w. w IN D ==> MEM w u0.irs_used_vars` by metis_tac[lowerDloadConfiguredOriginsTheory.lower_dload_blocks_supply_used_vars_mono] >>
  `!z. MEM z ins ==> inst_wf z` by (simp[Abbr `ins`] >> metis_tac[fn_inst_wf_def,lookup_block_MEM]) >>
  `ins <> []` by
    (qpat_assum `wf_function fn` (mp_tac o REWRITE_RULE [wf_function_def]) >>
     simp[Abbr `ins`,EVERY_MEM] >> metis_tac[bb_well_formed_def,lookup_block_MEM]) >>
  `!j a v X w. lowerDloadDefs$lower_dload_insts_supply u0 (TAKE j ins) = (a,v) /\
       lowerDloadDefs$lower_dload_inst_supply v (EL j ins) = (X,w) /\ j < LENGTH ins ==>
       SUC (cursor j) = LENGTH a + LENGTH X /\ X <> []` by
    (rpt gen_tac >> strip_tac >> drule_all lowerDloadConfiguredOriginsTheory.lower_dload_insts_supply_next >>
     drule o1ContractLowerDloadTheory.lower_dload_inst_supply_nonempty >> simp[Abbr `cursor`] >>
     Cases_on `X:instruction list` >> simp[]) >>
  `!i j. i < j /\ j < LENGTH ins ==> cursor i < cursor j` by
    (rpt strip_tac >> simp[Abbr `cursor`] >>
     Cases_on `lowerDloadDefs$lower_dload_insts_supply u0 (TAKE (SUC i) ins)` >>
     rename1 `lowerDloadDefs$lower_dload_insts_supply u0 (TAKE (SUC i) ins) = (xi,si)` >>
     Cases_on `lowerDloadDefs$lower_dload_insts_supply u0 (TAKE (SUC j) ins)` >>
     rename1 `lowerDloadDefs$lower_dload_insts_supply u0 (TAKE (SUC j) ins) = (xj,sj)` >> fs[] >>
     `LENGTH xi < LENGTH xj` by (irule lowerDloadConfiguredOriginsTheory.lower_dload_insts_supply_prefix_strict >>
       qexistsl_tac [`ins`,`SUC i`,`SUC j`,`u0`,`si`,`sj`] >> ASM_REWRITE_TAC[] >> decide_tac) >>
     `0 < LENGTH xi` by (qpat_assum `lowerDloadDefs$lower_dload_insts_supply _ (TAKE (SUC i) _) = _`
       (mp_tac o MATCH_MP lowerDloadConfiguredOriginsTheory.lower_dload_insts_supply_length) >>
       simp[LENGTH_TAKE] >> decide_tac) >>
     decide_tac) >>
  `!i v X w. inst_wf i /\ lowerDloadDefs$lower_dload_inst_supply v i = (X,w) ==>
       LAST X = i \/
       (i.inst_opcode = DLOAD /\ (LAST X).inst_opcode = MLOAD \/
        i.inst_opcode = DLOADBYTES /\ (LAST X).inst_opcode = CODECOPY) /\
       (LAST X).inst_outputs = i.inst_outputs` by
    (rpt gen_tac >> Cases_on `i.inst_opcode = DLOAD` >> Cases_on `i.inst_opcode = DLOADBYTES` >>
     simp[lowerDloadDefsTheory.lower_dload_inst_supply_def,AllCaseEqs()] >>
     rpt strip_tac >> gvs[] >> disj2_tac >>
     qpat_assum `i.inst_opcode = DLOADBYTES` (fn op_eq =>
       qpat_assum `inst_wf i` mp_tac >> simp[NoAsms,Once inst_wf_def,op_eq])) >>
  `!i v X w k. lowerDloadDefs$lower_dload_inst_supply v i = (X,w) /\ SUC k < LENGTH X ==>
       MEM (EL k X).inst_opcode [ALLOCA; ADD; CODECOPY] /\
       !x. MEM x v.irs_used_vars ==> ~MEM x (EL k X).inst_outputs` by
    (rpt gen_tac >> Cases_on `i.inst_opcode = DLOAD` >> Cases_on `i.inst_opcode = DLOADBYTES` >>
     simp[lowerDloadDefsTheory.lower_dload_inst_supply_def,AllCaseEqs()] >> rpt strip_tac >>
     gvs[] >> imp_res_tac fresh_ir_var_contract >>
     `k = 0 \/ k = 1 \/ k = 2` by decide_tac >> gvs[] >> metis_tac[]) >>
  `!j v a. lowerDloadDefs$lower_dload_insts_supply u0 (TAKE j ins) = (a,v) ==>
     !w. w IN D ==> MEM w v.irs_used_vars` by
    metis_tac[lowerDloadConfiguredOriginsTheory.lower_dload_insts_supply_used_vars_mono] >>
  qpat_assum `Abbrev (ins = _)` (PURE_ONCE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `start l = u0` (PURE_REWRITE_TAC o single) >>
  qpat_assum `t = b with bb_instructions := is` (PURE_REWRITE_TAC o single) >>
  simp[GSYM FORALL_AND_THM,GSYM IMP_CONJ_THM] >>
  qpat_assum `Abbrev (cursor = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `!i. i < LENGTH ins ==> cursor i < LENGTH is /\
       (EL (cursor i) is = EL i ins \/
        ((EL i ins).inst_opcode = DLOAD /\ (EL (cursor i) is).inst_opcode = MLOAD \/
         (EL i ins).inst_opcode = DLOADBYTES /\ (EL (cursor i) is).inst_opcode = CODECOPY) /\
        (EL (cursor i) is).inst_outputs = (EL i ins).inst_outputs /\
        !w. w IN D /\ MEM (Var w) (EL (cursor i) is).inst_operands ==> MEM (Var w) (EL i ins).inst_operands)` by
    (rpt strip_tac >> drule_all lowerDloadConfiguredOriginsTheory.lower_dload_insts_supply_at >> strip_tac >>
     `SUC (cursor i) = LENGTH pre + LENGTH X /\ X <> []` by metis_tac[] >>
     `0 < LENGTH X` by metis_tac[LENGTH_NIL,arithmeticTheory.NOT_ZERO_LT_ZERO] >>
     `cursor i < LENGTH is /\ EL (cursor i) is = LAST X` by
       (`LENGTH pre <= cursor i /\ cursor i < LENGTH pre + LENGTH X /\
         cursor i - LENGTH pre = PRE (LENGTH X)` by (simp[arithmeticTheory.PRE_SUB1] >> decide_tac) >>
        simp[EL_APPEND_EQN,LAST_EL] >> decide_tac) >>
     `inst_wf (EL i ins)` by metis_tac[EL_MEM] >>
     `MEM (LAST X) X` by metis_tac[LAST_MEM] >>
     `!w. w IN D /\ MEM (Var w) (LAST X).inst_operands ==> MEM (Var w) (EL i ins).inst_operands` by
       (rpt strip_tac >> `MEM w u0'.irs_used_vars` by
          (qpat_assum `!j v a. _ ==> !w. w IN D ==> _` (qspecl_then [`i`,`u0'`,`pre`] mp_tac) >>
           simp[]) >>
        drule_all_then (ACCEPT_TAC o CONJUNCT1) o1ContractLowerDloadTheory.lower_dload_inst_supply_reserved_operand) >>
     asm_simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `!k. k < LENGTH is /\ (!n. n < LENGTH ins ==> cursor n <> k) ==>
       (MEM (EL k is).inst_opcode [ALLOCA; ADD; CODECOPY] /\
        (!w. w IN D ==> ~MEM w (EL k is).inst_outputs)) /\
       (!w. w IN D /\ MEM (Var w) (EL k is).inst_operands ==> ?j.
          j < LENGTH ins /\ k < cursor j /\
          (!m n. k <= m /\ m < cursor j /\ n < LENGTH ins ==> cursor n <> m) /\
          MEM (Var w) (EL j ins).inst_operands)` by
    (rpt gen_tac >> strip_tac >> drule_all lowerDloadConfiguredOriginsTheory.lower_dload_insts_supply_envelope >> strip_tac >>
     `SUC (cursor j) = LENGTH pre + LENGTH X /\ X <> []` by metis_tac[] >>
     `k <> cursor j` by metis_tac[] >>
     `k < cursor j /\ SUC k' < LENGTH X /\ EL k is = EL k' X` by
       (`LENGTH pre <= k /\ k < LENGTH pre + LENGTH X /\ k - LENGTH pre = k'` by decide_tac >>
        simp[EL_APPEND_EQN] >> decide_tac) >>
     `MEM (EL k' X) X` by simp[EL_MEM] >>
     conj_tac >- (qpat_assum `!i v X w k. _ ==> MEM _ [ALLOCA; ADD; CODECOPY] /\ _`
         (drule_all_then strip_assume_tac) >>
       asm_rewrite_tac[] >> metis_tac[]) >>
     rpt strip_tac >> qexists_tac `j:num` >> ASM_REWRITE_TAC[] >> conj_tac
     >- (rpt strip_tac >> Cases_on `n < j`
         >- (Cases_on `lowerDloadDefs$lower_dload_insts_supply u0 (TAKE (SUC n) ins)` >>
             `SUC n <= j` by decide_tac >> `j <= LENGTH ins` by decide_tac >>
             drule_all lowerDloadConfiguredOriginsTheory.lower_dload_insts_supply_prefix_mono >>
             qpat_assum `lowerDloadDefs$lower_dload_insts_supply _ (TAKE (SUC n) _) = _`
               (mp_tac o MATCH_MP lowerDloadConfiguredOriginsTheory.lower_dload_insts_supply_length) >>
             fs[Abbr `cursor`,LENGTH_TAKE] >> decide_tac) >>
         Cases_on `n = j` >> fs[] >>
         `cursor j < cursor n` by metis_tac[arithmeticTheory.NOT_LESS,arithmeticTheory.LESS_OR_EQ] >>
         decide_tac) >>
     metis_tac[o1ContractLowerDloadTheory.lower_dload_inst_supply_reserved_operand]) >>
  `cursor (LENGTH ins - 1) = LENGTH is - 1` by
    (`SUC (LENGTH ins - 1) = LENGTH ins` by
        (qpat_assum `ins <> []` (mp_tac o REWRITE_RULE [GSYM LENGTH_NIL]) >> decide_tac) >>
     simp[Abbr `cursor`,TAKE_LENGTH_ID] >> decide_tac) >>
  `0 < LENGTH ins` by metis_tac[LENGTH_NIL,arithmeticTheory.NOT_ZERO_LT_ZERO] >>
  asm_simp_tac (srw_ss()) [GSYM FORALL_AND_THM,GSYM IMP_CONJ_THM] >>
  rpt (gen_tac ORELSE conj_tac ORELSE DISCH_THEN strip_assume_tac) >>
  qpat_assum `!k. _ ==> (MEM _ [ALLOCA; ADD; CODECOPY] /\ _) /\ _` (qspec_then `k` mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >> TRY (FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE [MEM])) >>
  qpat_assum `!w. _ ==> ?j. _` (qspec_then `w` mp_tac) >> impl_tac >- ASM_REWRITE_TAC[] >>
  disch_then (Q.X_CHOOSE_THEN `i` (fn th => POP_ASSUM_LIST (K ALL_TAC) >> strip_assume_tac th)) >>
  qexists_tac `i:num` >> simp[] >> metis_tac[]
QED

(* LowerDload at position 27.  ir_supply_inst_ok: the walk's fold hands it to
   every step (rows_step_contract_if, o2StepFactSchedule). *)
Theorem lower_dload_function_o2_restore_discipline:
  ^(transform_keep ``[26]`` ``ir_supply_covers_fn s fn /\ ir_supply_inst_ok s``
      ``FST (lowerDloadDefs$lower_dload_function_supply s fn)``)
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn` by
    fs[o1_fn_shape_at_def,fn_shape_ok_at_def,o2_fn_row_djmp_inv_def,o2_fn_row_def,wf_ssa_def] >>
  qabbrev_tac `g = FST (lowerDloadDefs$lower_dload_function_supply s fn)` >>
  `lowerDloadDefs$lower_dload_function_supply s fn = (g,SND (lowerDloadDefs$lower_dload_function_supply s fn))`
    by simp[Abbr `g`,pairTheory.PAIR] >>
  `wf_function g /\ fn_labels g = fn_labels fn /\ ssa_form g` by
    metis_tac[o1ContractLowerDloadTheory.lower_dload_function_supply_wf_function,
      o1ContractLowerDloadTheory.lower_dload_function_supply_labels,
      o1ContractLowerDloadTheory.lower_dload_function_supply_ssa_form] >>
  qabbrev_tac `B = \b. THE (lookup_block b.bb_label g.fn_blocks)` >>
  mp_tac (Q.INST [`g` |-> `g:ir_function`] makeSsaRestoreCarryScratchTheory.restore_aligned_block_map) >>
  impl_tac >- simp[Abbr `B`] >> strip_tac >>
  qpat_assum `Abbrev (g = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  rpt gen_tac >> strip_tac >> `?oc. MEM oc fn.fn_blocks /\ closing = B oc` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >> qpat_x_assum `closing = B oc` SUBST_ALL_TAC >>
  qabbrev_tac `Ins = \(D:string set) j. MEM j.inst_opcode [ALLOCA; ADD; CODECOPY] /\ !w. w IN D ==> ~MEM w j.inst_outputs` >>
  qabbrev_tac `R = \(D:string set) i j. j = i \/
     (i.inst_opcode = DLOAD /\ j.inst_opcode = MLOAD \/ i.inst_opcode = DLOADBYTES /\ j.inst_opcode = CODECOPY) /\
     j.inst_outputs = i.inst_outputs /\ !w. w IN D /\ MEM (Var w) j.inst_operands ==> MEM (Var w) i.inst_operands` >>
  qpat_assum `Abbrev (g = _)` (fn head => qpat_assum `Abbrev (R = _)` (fn rel =>
    qpat_assum `Abbrev (Ins = _)` (fn insert =>
      ASSUME_TAC (Q.GEN `roots` (PURE_REWRITE_RULE (map (GSYM o REWRITE_RULE [markerTheory.Abbrev_def])
        [head,rel,insert]) lower_dload_function_partition_alignment))))) >>
  qpat_assum `!roots. wf_function fn /\ fn_inst_wf fn /\ _ ==> _` (qspec_then `{}:string set` mp_tac) >>
  impl_tac >- simp[] >> disch_then (Q.X_CHOOSE_THEN `c0` strip_assume_tac) >>
  `lookup_block oc.bb_label fn.fn_blocks = SOME oc /\
   lookup_block oc.bb_label g.fn_blocks = SOME (B oc)` by metis_tac[wf_lookup_block] >>
  drule_all partition_alignment_source >>
  qpat_assum `Abbrev (R = _)` (fn rel => qpat_assum `Abbrev (Ins = _)` (fn insert =>
    PURE_REWRITE_TAC (map (REWRITE_RULE [markerTheory.Abbrev_def]) [rel,insert]))) >>
  qpat_assum `(EL r (B oc).bb_instructions).inst_opcode = SETFMP` (fn op_eq => simp[NoAsms,op_eq]) >>
  disch_then (Q.X_CHOOSE_THEN `r0` strip_assume_tac) >>
  `(EL r0 oc.bb_instructions).inst_opcode = SETFMP` by metis_tac[] >>
  qpat_x_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`oc`,`r0`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >>
  disch_then (Q.X_CHOOSE_THEN `oa` (Q.X_CHOOSE_THEN `a` (Q.X_CHOOSE_THEN `om`
    (Q.X_CHOOSE_THEN `v` (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac th))))) >>
  `{v} SUBSET ptr_roots P fn` by
    (simp[ptr_roots_def] >> disj1_tac >> disj2_tac >> qexists_tac `EL a oa.bb_instructions` >>
     simp[inst_output_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  qabbrev_tac `D = pointer_derived_vars fn {v}` >>
  `pointer_derived_vars g {v} = D` by
    (simp[Abbr `D`] >> irule lower_dload_function_supply_old_closure_from_dloads >>
     metis_tac[o2_ptr_ok_dload_use,FINITE_SING]) >>
  qpat_x_assum `partition_alignment _ _ c0 _ _ _ _ _` kall_tac >>
  qpat_x_assum `!l b t. _ ==> c0 _ _ = _ /\ _` kall_tac >>
  qpat_x_assum `!roots. wf_function fn /\ fn_inst_wf fn /\ _ ==> _` (qspec_then `{v}:string set` mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >>
  qpat_assum `Abbrev (D = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  disch_then (Q.X_CHOOSE_THEN `c` strip_assume_tac) >>
  `!b k. MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions ==>
      c b.bb_label k < LENGTH (B b).bb_instructions /\
      R D (EL k b.bb_instructions) (EL (c b.bb_label k) (B b).bb_instructions)` by
    (rpt gen_tac >> strip_tac >> qpat_assum `partition_alignment _ _ c _ _ _ _ _`
       (qspecl_then [`b.bb_label`,`b`,`(B:basic_block -> basic_block) b`] mp_tac o REWRITE_RULE [partition_alignment_def]) >>
     impl_tac >- metis_tac[wf_lookup_block] >> disch_then (qspec_then `k:num` mp_tac o CONJUNCT1 o CONJUNCT2) >> simp[]) >>
  qabbrev_tac `a' = c oa.bb_label a` >>
  `a' < LENGTH (B oa).bb_instructions /\ EL a' (B oa).bb_instructions = EL a oa.bb_instructions /\
    c oc.bb_label r0 < LENGTH (B oc).bb_instructions /\
      EL (c oc.bb_label r0) (B oc).bb_instructions = EL r0 oc.bb_instructions` by
    (qpat_assum `!b k. _ ==> _ /\ R _ _ _`
       (qspecl_then [`oa`,`a`] mp_tac) >> impl_tac >- ASM_REWRITE_TAC[] >>
     qpat_assum `!b k. _ ==> _ /\ R _ _ _`
       (qspecl_then [`oc`,`r0`] mp_tac) >> impl_tac >- ASM_REWRITE_TAC[] >>
     qpat_assum `(EL a oa.bb_instructions).inst_opcode = DALLOCA` (fn open_op =>
       qpat_assum `(EL r0 oc.bb_instructions).inst_opcode = SETFMP` (fn close_op =>
         simp[NoAsms,Abbr `R`,Abbr `a'`,open_op,close_op]))) >>
  `r = c oc.bb_label r0` by
    (mp_tac (Q.INST [`fn` |-> `g:ir_function`,
       `bb` |-> `(B:basic_block -> basic_block) oc`,`cb` |-> `(B:basic_block -> basic_block) oc`,
       `i` |-> `r:num`,`j` |-> `c oc.bb_label (r0:num)`] fn_inst_ids_distinct_position_unique) >> asm_rewrite_tac[] >>
     metis_tac[wf_function_def]) >>
  `!b i k. MEM b fn.fn_blocks /\ i < k /\ k < LENGTH b.bb_instructions ==> c b.bb_label i < c b.bb_label k` by
    (rpt gen_tac >> strip_tac >> qpat_assum `partition_alignment _ _ c _ _ _ _ _`
       (qspecl_then [`b.bb_label`,`b`,`(B:basic_block -> basic_block) b`] mp_tac o REWRITE_RULE [partition_alignment_def]) >>
     simp[prefix_crossed_def] >> metis_tac[wf_lookup_block]) >>
  `!b. MEM b fn.fn_blocks ==> (MEM (B b) (MAP B om) <=> MEM b om)` by
    (qpat_assum `EVERY _ om` mp_tac >> qpat_assum `!b d. _ ==> (B b = B d <=> _)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[MEM_MAP,EVERY_MEM] >> metis_tac[]) >>
  `MEM (HD fn.fn_blocks) fn.fn_blocks` by
    (qpat_assum `wf_function fn` (mp_tac o REWRITE_RULE [wf_function_def,fn_has_entry_def]) >> Cases_on `fn.fn_blocks` >> simp[]) >>
  `!b i. MEM b fn.fn_blocks /\ i < LENGTH b.bb_instructions ==>
      (b = oc <=> B b = B oc) /\ (b = oc /\ i = r0 <=> B b = B oc /\ c b.bb_label i = r) /\
      (^(nb ``^phi_region oa a om oc r0 b (i:num)``) <=>
       ^(nb ``^phi_region ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r (B b) ((c:string -> num -> num) b.bb_label i)``))` by
    (rpt gen_tac >> strip_tac >>
     `(b = oa ==> (a < i <=> a' < c b.bb_label i)) /\
       (b = oc ==> (i <= r0 <=> c b.bb_label i <= r) /\ (i = r0 <=> c b.bb_label i = r))` by
       (simp[Abbr `a'`] >> metis_tac[DECIDE “x < y:num \/ x = y \/ y < x”,
          DECIDE “x < y:num ==> ~(y <= x) /\ x <> y”,DECIDE “x <= y:num <=> x < y \/ x = y”]) >>
     conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
     irule makeSsaRestoreCarryScratchTheory.restore_window_region_at_rank >> metis_tac[]) >>
  `!t k. MEM t g.fn_blocks /\ k < LENGTH t.bb_instructions ==>
     Ins D (EL k t.bb_instructions) \/ ?b i. MEM b fn.fn_blocks /\ t = B b /\ i < LENGTH b.bb_instructions /\
       k = c b.bb_label i /\ R D (EL i b.bb_instructions) (EL k t.bb_instructions)` by
    (rpt strip_tac >> `?b. MEM b fn.fn_blocks /\ t = B b` by metis_tac[MEM_MAP] >> pop_assum strip_assume_tac >>
     `lookup_block b.bb_label fn.fn_blocks = SOME b /\ lookup_block b.bb_label g.fn_blocks = SOME t` by metis_tac[wf_lookup_block] >>
     drule_all partition_alignment_source >> BETA_TAC >> metis_tac[]) >>
  qexistsl_tac [`(B:basic_block -> basic_block) oa`,`a':num`,`MAP B om`,`v:string`] >>
  Q.SUBGOAL_THEN `^(nb ``^phi_window g ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r v``)` ASSUME_TAC
  >- (match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`oa` |-> `oa:basic_block`,`om` |-> `om:basic_block list`,
        `oc` |-> `oc:basic_block`,`a` |-> `a:num`,`r` |-> `r0:num`,`v` |-> `v:string`]
        makeSsaRestoreCarryScratchTheory.restore_window_geometry_insert) >>
      qpat_assum `MEM oa fn.fn_blocks /\ MEM oc fn.fn_blocks /\ EVERY _ om /\ _` mp_tac >>
      simp[NoAsms] >> disch_then (fn th => PURE_ONCE_REWRITE_TAC[EQT_INTRO th] >> map_every assume_tac (CONJUNCTS th)) >>
      qpat_assum `EVERY _ om` (assume_tac o SIMP_RULE (srw_ss()) [EVERY_MEM]) >>
      asm_simp_tac (srw_ss()) [EVERY_MAP,EVERY_MEM,MEM_MAP,MAP_MAP_o,MAP_EQ_f] >> rpt conj_tac
      >- FIRST_ASSUM ACCEPT_TAC
      >- (qpat_assum `oa <> oc ==> _ /\ (!b k lbl. _)` mp_tac >>
          POP_ASSUM_LIST (K ALL_TAC) >> simp[NoAsms,MEM_MAP] >> metis_tac[])
      >- metis_tac[] >- metis_tac[]
      >- (rpt strip_tac >> rename1 `k < LENGTH dst.bb_instructions` >>
          `MEM dst g.fn_blocks /\ MEM (B oa) g.fn_blocks /\ fn_inst_ids_distinct g` by metis_tac[MEM_MAP,wf_function_def] >>
          `MEM (EL a' (B oa).bb_instructions) (B oa).bb_instructions /\ MEM (EL k dst.bb_instructions) dst.bb_instructions` by simp[EL_MEM] >>
          CCONTR_TAC >>
          `EL k dst.bb_instructions = EL a' (B oa).bb_instructions` by
            (mp_tac (Q.INST [`fn` |-> `g:ir_function`,`bb` |-> `(B:basic_block -> basic_block) oa`,`bb'` |-> `dst:basic_block`,
              `inst` |-> `EL a' ((B:basic_block -> basic_block) oa).bb_instructions`,`inst'` |-> `EL k dst.bb_instructions`,`v` |-> `v:string`] ssa_form_output_unique) >>
             ASM_REWRITE_TAC[] >> simp[EL_MEM]) >>
          `(EL k dst.bb_instructions).inst_id = (EL a' (B oa).bb_instructions).inst_id` by simp[] >>
          drule_all fn_inst_ids_distinct_position_unique >> disch_then (fn eq =>
            qpat_assum `dst = B oa ==> _` (fn th => mp_tac (MATCH_MP th (CONJUNCT1 eq)) >> REWRITE_TAC[CONJUNCT2 eq])))
      >- (rpt gen_tac >> strip_tac >> rename1 `k < LENGTH dst.bb_instructions` >>
          qpat_assum `!t k. MEM t g.fn_blocks /\ k < _ ==> _` (qspecl_then [`dst`,`k:num`] mp_tac) >>
          impl_tac >- metis_tac[MEM_MAP] >>
          qpat_assum `(EL k dst.bb_instructions).inst_opcode = PHI` (fn op_eq => simp[NoAsms,Abbr `Ins`,Abbr `R`,op_eq]) >>
          disch_then (Q.X_CHOOSE_THEN `src` (Q.X_CHOOSE_THEN `idx` strip_assume_tac)) >>
          qpat_assum `EL k dst.bb_instructions = EL idx src.bb_instructions` SUBST1_TAC >>
          mp_tac (Q.INST [`opening` |-> `oa:basic_block`,`closing` |-> `oc:basic_block`,`mids` |-> `om:basic_block list`,
            `j` |-> `a:num`,`r` |-> `r0:num`,`i` |-> `EL idx src.bb_instructions`] o2_restore_window_phi_no_read) >>
          qpat_assum `Abbrev (D = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
          impl_tac >- (ASM_REWRITE_TAC[] >> metis_tac[MEM_fn_insts,EL_MEM]) >> disch_then ACCEPT_TAC)
      >> rpt gen_tac >> strip_tac >> rename1 `k < LENGTH dst.bb_instructions` >>
      qpat_assum `!t k. MEM t g.fn_blocks /\ k < _ ==> _` (qspecl_then [`dst`,`k:num`] mp_tac) >>
      impl_tac >- metis_tac[MEM_MAP] >>
      disch_then (DISJ_CASES_THEN2 ASSUME_TAC (Q.X_CHOOSE_THEN `src` (Q.X_CHOOSE_THEN `idx` strip_assume_tac)))
      >- (disj1_tac >> qpat_assum `Ins D _` mp_tac >> simp[NoAsms,Abbr `Ins`] >>
          disch_then (REPEAT_TCL DISJ_CASES_THEN (fn op_eq => simp[NoAsms,op_eq]) o CONJUNCT1)) >>
      qpat_assum `R D _ _` mp_tac >> simp[NoAsms,Abbr `R`] >>
      disch_then (DISJ_CASES_THEN2 ASSUME_TAC strip_assume_tac)
      >- (disj2_tac >> qexistsl_tac [`src`,`idx:num`] >> gvs[] >> metis_tac[]) >>
      asm_simp_tac (srw_ss()) []) >>
  qpat_assum `g.fn_blocks = MAP B fn.fn_blocks` (fn blocks =>
    qpat_assum `MEM (B oa) g.fn_blocks /\ _` (fn window =>
      PURE_ONCE_REWRITE_TAC (CONJUNCTS (SIMP_RULE (srw_ss()) [blocks] window)))) >>
  ASM_REWRITE_TAC[] >> conj_tac
  >- (qpat_assum `MEM (B oa) g.fn_blocks /\ _` (mp_tac o List.last o CONJUNCTS) >>
      qpat_assum `g.fn_blocks = MAP B fn.fn_blocks` (fn blocks =>
        qpat_assum `HD g.fn_blocks = B (HD fn.fn_blocks)` (fn entry =>
          qpat_assum `(r:num) = c oc.bb_label r0` (fn close =>
            POP_ASSUM_LIST (K ALL_TAC) >> simp[blocks,entry,close] >> metis_tac[])))) >>
  `B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) /\ a' = c oa.bb_label a` by simp[Abbr `B`,Abbr `a'`] >>
  `!i j w. R D i j /\ w IN D /\ MEM (Var w) j.inst_operands ==>
         MEM (Var w) i.inst_operands` by
    (rpt gen_tac >> strip_tac >> qpat_assum `R D _ _` mp_tac >>
     simp[NoAsms,Abbr `R`] >> metis_tac[]) >>
  `!l b t k w.
     lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t /\
     k < LENGTH t.bb_instructions /\ (!n. n < LENGTH b.bb_instructions ==> c l n <> k) /\
     w IN D /\ MEM (Var w) (EL k t.bb_instructions).inst_operands ==>
     ?i. i < LENGTH b.bb_instructions /\ k < c l i /\
         (!m n. k <= m /\ m < c l i /\ n < LENGTH b.bb_instructions ==> c l n <> m) /\
         MEM (Var w) (EL i b.bb_instructions).inst_operands` by
    (qpat_assum `!l b t. _ ==> c l (LENGTH b.bb_instructions) = _ /\ _` mp_tac >>
       qpat_assum `g.fn_blocks = MAP B fn.fn_blocks` (fn blocks =>
         POP_ASSUM_LIST (K ALL_TAC) >> REWRITE_TAC[blocks]) >>
       disch_then (fn bounds => rpt gen_tac >> strip_tac >> mp_tac (Q.SPECL [`l`,`b`,`t`] bounds)) >>
       impl_tac >- ASM_REWRITE_TAC[] >>
       disch_then (qspecl_then [`k:num`,`w`] mp_tac o CONJUNCT2 o CONJUNCT2) >>
       impl_tac >- ASM_REWRITE_TAC[] >> disch_then (Q.X_CHOOSE_THEN `i` strip_assume_tac) >>
       qexists_tac `i:num` >> ASM_REWRITE_TAC[] >> metis_tac[]) >>
  conj_tac
  >- (match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`oa` |-> `oa`,`om` |-> `om`,`oc` |-> `oc`,`a` |-> `a`,`r` |-> `r0`,
        `v` |-> `v`,`cursor` |-> `c`,`rewrite` |-> `R`,`inserted` |-> `Ins`,`dropped` |-> `\l i. F`]
        makeSsaRestoreCarryScratchTheory.restore_confined_insert) >>
      qpat_assum `Abbrev (D = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
      BETA_TAC >> REWRITE_TAC[] >>
      qpat_assum `(r:num) = c oc.bb_label r0` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
      REWRITE_TAC[] >> rpt conj_tac >> TRY (FIRST_ASSUM (FIRST o map ACCEPT_TAC o CONJUNCTS))
      >- (qpat_assum `pointer_derived_vars g {v} = D` (PURE_REWRITE_TAC o single) >> REWRITE_TAC[SUBSET_REFL])
      >> NO_TAC)
  >> qpat_assum `pointer_derived_vars g {v} = D` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`oc` |-> `oc:basic_block`,`r` |-> `r0:num`,
       `cursor` |-> `c:string -> num -> num`,`rewrite` |-> `R`,`inserted` |-> `Ins`,`dropped` |-> `\l i. F`]
       makeSsaRestoreCarryScratchTheory.restore_redefined_insert) >>
  qpat_assum `Abbrev (D = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  BETA_TAC >> REWRITE_TAC[] >> rpt conj_tac >> TRY (FIRST_ASSUM (FIRST o map ACCEPT_TAC o CONJUNCTS))
  >- (qpat_assum `!l b t. _ ==> c l (LENGTH b.bb_instructions) = _ /\ _` mp_tac >>
      qpat_assum `g.fn_blocks = MAP B fn.fn_blocks` (fn blocks =>
        POP_ASSUM_LIST (K ALL_TAC) >> REWRITE_TAC[blocks]) >> metis_tac[])
  >- (rpt gen_tac >> simp[NoAsms,Abbr `R`] >> metis_tac[])
  >- (rpt strip_tac >>
      `i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES` by
        (qpat_assum `is_terminator i.inst_opcode` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[is_terminator_def]) >>
      qpat_assum `R D i j'` mp_tac >>
      qpat_assum `i.inst_opcode <> DLOAD` (fn load =>
        qpat_assum `i.inst_opcode <> DLOADBYTES` (fn bytes => simp[NoAsms,Abbr `R`,load,bytes])) >>
      disch_then SUBST_ALL_TAC >> FIRST_ASSUM ACCEPT_TAC)
  >- (rpt gen_tac >> simp[NoAsms,Abbr `Ins`] >> metis_tac[]) >>
  qpat_assum `pointer_derived_vars g {v} = D` (PURE_REWRITE_TAC o single) >> REWRITE_TAC[SUBSET_REFL]
QED

(* ===== The joint isolation fact J under the called-function guard ===== *)

(* The called-function guard: the context's entry, or named by an INVOKE
   in some function of the context.  ML terms, no definition. *)
val ctx_named = ``\C (fn:ir_function).
  C.ctx_entry = SOME fn.fn_name \/
  ?g i nm ops. MEM g C.ctx_functions /\ MEM i (fn_insts g) /\
    i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\ nm = fn.fn_name``

val roots_J = ``\P C fn. ^ctx_named C fn ==>
  dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn``

(* The inliner keeps J at one pointer map P.  The walk's pointer row is at
   the named lowered map on both sides of the inliner (o2_pre_walk_stage_code
   and o2_inline_fn_ptr_ok, o2WalkSrcInv at ab08c6a667), so the existential
   witness of inliner_stage_inv_at drops out and J's row is fixed-P.  The
   whole pass takes o2_inline_fn_ptr_ok's static hypotheses, the scoped guard
   included; the conclusion is static and no lemma it cites reads the run state, so of
   inliner_stage_inv_at only its shape conjunct is taken.  fmp_free_ctx and
   the entry-size bound are the per-site pointer lemma's at ShapeO2
   (inline_at_site_ptr_ok_at); the entry's instruction-count check supplies
   the bound. *)
Theorem o2_inline_roots_J:
  ^(nb ``run_pipeline_stage rp (PS_InlineFunctions threshold) u sp = SOME (u',sp') /\
    o1_run_state_ok vs /\ dead_wf D /\
    (!f b a m k r. MEM f (functionInlinerContract$reachable_ctx u.cu_context).ctx_functions ==>
      extend_decode_window_ok f b a m k r) /\
    inliner_shape_ok_at ShapeO2 u.cu_context /\
    inliner_scoped_input_guard u.cu_context /\ fmp_free_ctx u.cu_context /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (functionInlinerContract$reachable_ctx u.cu_context).ctx_functions /\
    (!nm. Wp nm SUBSET P nm) /\
    EVERY (\fn. fn_defs_reach_uses fn /\
      o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
      ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn))
      u.cu_context.ctx_functions /\
    inline_ptr_ok P Wp (functionInlinerContract$reachable_ctx u.cu_context) /\
    EVERY (^roots_J P u.cu_context) u.cu_context.ctx_functions ==>
    EVERY (^roots_J P u'.cu_context) u'.cu_context.ctx_functions``)
Proof
  cheat
QED

(* One round, the step of o2_inline_roots_J's induction on
   function_inliner_loop.  Each site is the landed splice
   inline_one_site_ptr_closure (functionInlinerSitePtr:936) at A = {r},
   root by root, with the roots of inline_ptr_out_root_union (:804); the
   callee's J holds since its call site names it; inline_ptr_ok makes an
   actual at a pointer position tracked.  The round's hypotheses at C are
   carried per round by the inliner lanes' round lemmas, freshness
   included. *)
Theorem inliner_round_roots_J:
  ^(nb ``function_inliner_round C walk threshold ist = SOME (C',walk',ist') /\
    o1_run_state_ok vs /\ dead_wf D /\
    (!f b a m k r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==>
      extend_decode_window_ok f b a m k r) /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\ fmp_free_ctx C /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (functionInlinerContract$reachable_ctx C).ctx_functions /\
    (!nm. Wp nm SUBSET P nm) /\
    EVERY (\fn. fn_defs_reach_uses fn /\
      o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
      ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn)) C.ctx_functions /\
    inline_ptr_ok P Wp (functionInlinerContract$reachable_ctx C) /\
    EVERY (^roots_J P C) C.ctx_functions ==>
    EVERY (^roots_J P C') C'.ctx_functions``)
Proof
  cheat
QED

(* roots_isolated_ctx_lift, the lift of a per-function keep of J to a stage
   under the guard, is proved in ricfRootsJointTrial. *)

(* The consumers' J hypotheses at one function, closed from the
   stage-level J: the function is in the context and named by it. *)
Theorem roots_J_named:
  ^(nb ``EVERY (^roots_J P C) C.ctx_functions /\ MEM fn C.ctx_functions /\
    ^ctx_named C fn ==>
    dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn``)
Proof
  cheat
QED

(* A reachable frame's function and every suspended caller's are in the
   context and named by it: the entry rule looks up the entry's name, the
   call rule the INVOKE's target. *)
Theorem frame_reachable_ctx_named:
  ^(nb ``frame_reachable retaint vs C stk PG G tn fn inst s ==>
    MEM fn C.ctx_functions /\ ^ctx_named C fn /\
    EVERY (\f. MEM f.cf_fn C.ctx_functions /\ ^ctx_named C f.cf_fn) stk``)
Proof
  cheat
QED

(* J's keep at a walk stage, with J under the guard on both sides.  Each
   keep's inclusion half is the trial-1 lane's ptr_derived_edge_map at the
   origin map named in its comment (I unless named). *)
fun roots_J_carry pass js hyps = nb ``
  MEM j ^js /\
  ctx_pass_stage rpolicy ^pass view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  ^hyps /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\
  EVERY (^roots_J P C) C.ctx_functions ==>
  EVERY (^roots_J P C') C'.ctx_functions``;

(* sccp_roots_J, m2v_roots_J and le_roots_J are proved in
   ricfRootsStageTrial. *)

Theorem scfg_roots_J:
  ^(roots_J_carry ``CFP_Simple VP_SimplifyCFG`` ``[0; 6; 12; 22]`` ``T``)
Proof
  cheat
QED

(* MakeSSA: edge_map at the SSA origin map, which sends each version to
   the variable it renames. *)
Theorem make_ssa_roots_J:
  ^(roots_J_carry ``CFP_Simple VP_MakeSSA`` ``[1; 9]`` ``T``)
Proof
  cheat
QED

Theorem phi_elim_roots_J:
  ^(roots_J_carry ``CFP_Simple VP_PhiElimination`` ``[2; 10; 17]`` ``T``)
Proof
  cheat
QED

Theorem af_roots_J:
  ^(roots_J_carry ``CFP_Simple VP_AffineFolding`` ``[3; 14]`` ``T``)
Proof
  cheat
QED

(* AlgebraicOptimization: per function, the lane's roots_isolated_ao_step. *)
Theorem ao_roots_J:
  ^(roots_J_carry ``CFP_Simple VP_AlgebraicOptimization`` ``[4; 15]`` ``T``)
Proof
  cheat
QED

(* AssignElimination: edge_map with ptr_derived_trans for the substituted
   copies. *)
Theorem ae_roots_J:
  ^(roots_J_carry ``CFP_Simple VP_AssignElimination`` ``[7; 13; 18; 20]`` ``T``)
Proof
  cheat
QED

Theorem rta_roots_J:
  ^(roots_J_carry ``CFP_Simple VP_RevertToAssert`` ``[21]`` ``T``)
Proof
  cheat
QED

(* InternalReturnCopyForwarding: per function, the lane's proved
   roots_isolated_ircf_step. *)
Theorem ircf_roots_J:
  ^(roots_J_carry ``CFP_Simple VP_InternalReturnCopyForwarding`` ``[23]`` ``T``)
Proof
  cheat
QED

(* The inclusion lemmas the keeps above cite, ptr_derived_edge_map and
   ptr_derived_trans, are in pointerClosureInclusionScratch. *)

(* The run fact at a consumer's input from the kept discipline, through
   the landed o2_stale_run_ok_from_restore: mem_inv raw_mem_ok and the
   pointer discipline from src_inv_of, the empty variables and the
   unhalted state from o1_run_state_ok. *)
Theorem o2_stale_run_ok_at_input:
  src_inv_of F o2_ptr_ok D C vs /\ o1_ctx_shape_at ShapeO2 C /\
  o1_run_state_ok vs /\ EVERY inl_restore_discipline C.ctx_functions ==>
  o2_stale_run_ok C vs
Proof
  cheat
QED

(* ===== The label-reference fact at SimplifyCFG ===== *)

(* pass_data_refs_ok's body at SimplifyCFG with the input fact hyp on fn. *)
fun scfg_data_refs hyp = ``
  !observed s fn out resolved.
    fn_pass_step rpolicy (CFP_Simple VP_SimplifyCFG) observed s fn out /\
    o1_ctx_shape_at ShapeO2 observed.cu_context /\ ^hyp /\
    resolve_label_map out.fpo_label_map = SOME resolved ==>
    (!l. MEM l (fn_labels out.fpo_function) /\ ~MEM l (fn_labels fn) ==>
         ~MEM l s.irs_used_labels /\ ~reserved_label l) /\
    (!inst l. MEM inst (fn_insts out.fpo_function) /\
              MEM (Label l) (inst_value_operands inst) ==>
       l = "code_end" \/
       ?inst0. MEM inst0 (fn_insts fn) /\
               MEM (Label l) (inst_value_operands inst0)) /\
    (!inst sel ops l.
       MEM inst (fn_insts out.fpo_function) /\ inst.inst_opcode = DJMP /\
       inst.inst_operands = sel :: ops /\ MEM (Label l) ops ==>
       ?inst0 sel0 ops0 l0.
         MEM inst0 (fn_insts fn) /\ inst0.inst_opcode = DJMP /\
         inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
         l = relabel_label (resolved ++ out.fpo_data_relabels) l0) /\
    EVERY (\e. MEM (FST e) (fn_labels fn) /\ FST e <> fn.fn_name)
      (resolved ++ out.fpo_data_relabels)``;

(* SimplifyCFG, the table case: owed row of the unstaffed DJMP-table arm.
   It rewrites jump targets and PHI source labels, and hands on a label
   map; its relabel sources are labels of the input that leave it
   (simplify_cfg_resolved_relabel_sources, which takes wf_function from
   the O2 shape), and its DJMP targets are the input's under the resolved
   map.  scfg_djmp_inv is the input row's conjunct at 7, 13 and 23. *)
Theorem scfg_data_refs_ok_djmp_inv:
  ^(scfg_data_refs ``scfg_djmp_inv local fn``)
Proof
  cheat
QED

(* SimplifyCFG on an input with no DJMP: a corollary of
   scfg_data_refs_ok_djmp_inv through the landed scfg_djmp_inv_of_no_djmp.
   Once the table arm is staffed its direct proof is replaced by that one
   line.  The absence antecedent sits on this lemma only. *)
Theorem scfg_data_refs_ok_no_djmp:
  ^(scfg_data_refs ``!bb. MEM bb fn.fn_blocks /\ bb.bb_instructions <> [] ==>
                         (LAST bb.bb_instructions).inst_opcode <> DJMP``)
Proof
  cheat
QED

(* ===== SCCP: what the run tracks is at bottom ===== *)

(* At the visit of fn at s with tracker map G: the block is one the
   analysis reaches, the analysis' state there agrees with s, and every
   variable G holds is at bottom. *)
fun sccp_point f s G = ``
  MEM ^s.vs_current_bb (cfg_analyze ^f).cfg_dfs_pre /\
  sccp_lattice_agrees
    (df_at sccp_bottom (sccp_df_analyze ^f) ^s.vs_current_bb ^s.vs_inst_idx)
    ^s /\
  !v. v IN FDOM ^G ==>
      const_lookup
        (df_at sccp_bottom (sccp_df_analyze ^f) ^s.vs_current_bb
           ^s.vs_inst_idx).sl_vals v = CL_Bottom``;

Theorem sccp_block_bottom:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  active_inst fn inst s /\ is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst s = OK t /\ ~t.vs_halted /\ enters_block fn t u /\
  (^(sccp_point ``fn:ir_function`` ``s:venom_state`` ``G:(string, num # num) fmap``)) ==>
  !v. v IN FDOM (entry_prov fn t G) ==>
      const_lookup (df_at sccp_bottom (sccp_df_analyze fn) u.vs_current_bb
        u.vs_inst_idx).sl_vals v = CL_Bottom
Proof
  strip_tac >>
  drule_all active_terminator_cfg_transition >> strip_tac >>
  drule enters_block_control_labels >> strip_tac >>
  `MEM u.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[fn_cfg_edge_in_dfs_pre] >>
  `MEM s.vs_current_bb (cfg_preds_of (cfg_analyze fn) u.vs_current_bb)` by
    metis_tac[fn_cfg_edge_succs, cfg_edge_symmetry_uncond] >>
  fs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[wf_lookup_block] >>
  `inst_wf inst` by metis_tac[fn_inst_wf_every_bb, EVERY_EL] >>
  `SUC s.vs_inst_idx = LENGTH bb.bb_instructions` by
    ( `bb_well_formed bb` by metis_tac[wf_function_def] >>
      `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by
        metis_tac[bb_well_formed_def] >> decide_tac) >>
  `df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb (LENGTH bb.bb_instructions) =
    sccp_transfer_inst fn inst
      (df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx)` by
    metis_tac[sccp_intra_fwd, arithmeticTheory.LESS_EQ_REFL] >>
  `t.vs_current_bb IN FDOM
    (df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb
       (LENGTH bb.bb_instructions)).sl_targets` by
    (fs[sccp_lattice_agrees_def] >> metis_tac[sccp_term_successor]) >>
  fs[enters_block_def] >>
  rename1 `lookup_block t.vs_current_bb fn.fn_blocks = SOME dst` >>
  `dst.bb_label = t.vs_current_bb /\ MEM dst fn.fn_blocks` by
    metis_tac[lookup_block_label, lookup_block_MEM] >>
  `df_at sccp_bottom (sccp_df_analyze fn) t.vs_current_bb
     (phi_prefix_length dst.bb_instructions) =
   df_at sccp_bottom (sccp_df_analyze fn) t.vs_current_bb 0` by
    metis_tac[sccp_phi_prefix_df_eq, arithmeticTheory.LESS_EQ_REFL] >>
  drule eval_phis_preserves_current_bb >> strip_tac >>
  gvs[entry_prov_def] >>
  mp_tac (Q.INST [`lbl` |-> `t.vs_current_bb`, `bb` |-> `dst`] sccp_rooted_bottom) >>
  impl_tac >- simp[] >>
  disch_then (mp_tac o Q.SPECL [`s.vs_current_bb`,`bb`,`G`] o CONJUNCT2) >>
  simp[fmp_dyn_phi_roots_as_prov, flookup_thm, sccp_transfer_terminator_vals]
QED

Theorem sccp_block_point[local]:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  active_inst fn inst s /\ is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst s = OK t /\ ~t.vs_halted /\ enters_block fn t u /\
  (^(sccp_point ``fn:ir_function`` ``s:venom_state`` ``G:(string, num # num) fmap``)) ==>
  ^(sccp_point ``fn:ir_function`` ``u:venom_state`` ``entry_prov fn t G``)
Proof
  strip_tac >>
  drule_all active_terminator_cfg_transition >> strip_tac >>
  drule enters_block_control_labels >> strip_tac >>
  conj_asm1_tac >- metis_tac[fn_cfg_edge_in_dfs_pre] >>
  reverse conj_tac >- metis_tac[sccp_block_bottom] >>
  `MEM s.vs_current_bb (cfg_preds_of (cfg_analyze fn) u.vs_current_bb)` by
    metis_tac[fn_cfg_edge_succs, cfg_edge_symmetry_uncond] >>
  fs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[wf_lookup_block] >>
  `inst_wf inst` by metis_tac[fn_inst_wf_every_bb, EVERY_EL] >>
  `SUC s.vs_inst_idx = LENGTH bb.bb_instructions` by
    ( `bb_well_formed bb` by metis_tac[wf_function_def] >>
      `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by
        metis_tac[bb_well_formed_def] >> decide_tac) >>
  `df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb (LENGTH bb.bb_instructions) =
    sccp_transfer_inst fn inst
      (df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx)` by
    metis_tac[sccp_intra_fwd, arithmeticTheory.LESS_EQ_REFL] >>
  mp_tac (Q.SPECL [`fn`,`bb`,`t`] sccp_boundary_exit_agrees) >>
  (impl_tac >- (fs[sccp_lattice_agrees_def, sccp_transfer_executable] >>
    metis_tac[sccp_term_successor,sccp_transfer_values_agree])) >>
  strip_tac >> fs[enters_block_def] >>
  rename1 `lookup_block t.vs_current_bb fn.fn_blocks = SOME dst` >>
  drule eval_phis_preserves_current_bb >> strip_tac >> gvs[] >>
  `dst.bb_label = t.vs_current_bb /\ MEM dst fn.fn_blocks` by
    metis_tac[lookup_block_label,lookup_block_MEM] >>
  `bb_well_formed dst` by metis_tac[wf_function_bb_well_formed] >>
  `df_at sccp_bottom (sccp_df_analyze fn) t.vs_current_bb
      (phi_prefix_length dst.bb_instructions) =
   sccp_joined fn (sccp_df_analyze fn) t.vs_current_bb` by
    metis_tac[sccp_phi_prefix_df_eq, arithmeticTheory.LESS_EQ_REFL,sccp_inter_fwd] >>
  simp[] >>
  mp_tac (Q.SPECL [`fn`,`dst`,`s.vs_current_bb`,
    `df_boundary sccp_bottom (sccp_df_analyze fn) s.vs_current_bb`,`t`,`s_phi`]
    sccp_selected_edge_agrees) >>
  simp[] >> strip_tac >> drule_all sccp_joined_agrees >>
  simp[sccp_lattice_agrees_def,sccp_values_agree_def]
QED

Theorem sccp_prov_transfer[local]:
  sccp_lattice_agrees lat s /\ inst_wf inst /\
  step_inst fuel ctx inst s = OK t /\
  (!x. x IN FDOM G ==> const_lookup lat.sl_vals x = CL_Bottom) /\
  v IN FDOM (step_prov PG G inst t) ==>
  const_lookup (sccp_transfer_inst fn inst lat).sl_vals v = CL_Bottom
Proof
  simp[step_prov_def,sccp_set_prov_domain,sccp_lattice_agrees_def] >>
  strip_tac >- simp[sccp_transfer_keeps_unwritten] >>
  `~is_terminator inst.inst_opcode` by metis_tac[terminator_no_outputs,MEM] >>
  reverse (Cases_on `is_sccp_foldable inst.inst_opcode \/ inst.inst_opcode = ASSIGN`)
  >- (imp_res_tac step_inst_ok_imp_not_phi >>
      `MEM v inst.inst_outputs` by simp[] >>
      mp_tac (Q.SPECL [`fn`,`inst`,`lat`,`v`] sccp_transfer_nonfoldable_bottom) >>
      fs[const_lookup_def]) >>
  `IS_SOME (first_prov G inst.inst_operands)` by
    (Cases_on `inst.inst_opcode` >> fs[is_sccp_foldable_def,out_prov_def]) >>
  fs[optionTheory.IS_SOME_EXISTS] >>
  drule first_prov_origin >> strip_tac >>
  `inst.inst_opcode = ADD \/ inst.inst_opcode = SUB \/ inst.inst_opcode = ASSIGN` by
    (Cases_on `inst.inst_opcode` >> fs[is_sccp_foldable_def,out_prov_def]) >>
  gvs[sccp_transfer_inst_def, is_terminator_def, is_sccp_foldable_def,
      sccp_update_lookup, inst_wf_def, LENGTH_EQ_NUM_compute, const_eval_operand_def,
      flookup_thm] >>
  irule sccp_fold_pair_bottom >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure2_def, AllCaseEqs()] >>
  metis_tac[sccp_operand_defined, const_eval_operand_def]
QED

Theorem sccp_start_point[local]:
  wf_function fn /\ fn_inst_wf fn /\ fn_entry_label fn = SOME t.vs_current_bb /\
  t.vs_vars = FEMPTY /\ enters_block fn t u ==>
  ^(sccp_point ``fn:ir_function`` ``u:venom_state`` ``FEMPTY:(string,num # num) fmap``)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`fn`,`t`] sccp_state_agrees_entry) >>
  simp[sccp_state_agrees_def] >> strip_tac >>
  fs[enters_block_def] >> drule eval_phis_preserves_current_bb >> strip_tac >>
  `bb.bb_label = t.vs_current_bb /\ MEM bb fn.fn_blocks` by
    metis_tac[lookup_block_label,lookup_block_MEM] >>
  `df_at sccp_bottom (sccp_df_analyze fn) t.vs_current_bb
     (phi_prefix_length bb.bb_instructions) =
   df_at sccp_bottom (sccp_df_analyze fn) t.vs_current_bb 0` by
    metis_tac[sccp_phi_prefix_df_eq, arithmeticTheory.LESS_EQ_REFL] >>
  fs[sccp_lattice_agrees_def,sccp_values_agree_def] >> metis_tac[]
QED

Theorem sccp_next_point[local]:
  wf_function fn /\ fn_inst_wf fn /\ active_inst fn inst s /\
  (^(sccp_point ``fn:ir_function`` ``s:venom_state`` ``G:(string,num # num) fmap``)) /\
  t.vs_current_bb = s.vs_current_bb /\
  sccp_values_agree (sccp_transfer_inst fn inst
    (df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx)).sl_vals t /\
  (!v. v IN FDOM H ==> const_lookup (sccp_transfer_inst fn inst
    (df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx)).sl_vals v =
    CL_Bottom) ==>
  ^(sccp_point ``fn:ir_function`` ``t with vs_inst_idx := SUC s.vs_inst_idx``
      ``H:(string,num # num) fmap``)
Proof
  strip_tac >> fs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[wf_lookup_block] >>
  `df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb (SUC s.vs_inst_idx) =
    sccp_transfer_inst fn inst
      (df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx)` by
    (mp_tac (Q.SPECL [`fn`,`s.vs_current_bb`,`bb`,`s.vs_inst_idx`] sccp_intra_fwd) >> simp[]) >>
  fs[sccp_lattice_agrees_def,sccp_transfer_executable,sccp_values_agree_def]
QED

Theorem sccp_next_step[local]:
  wf_function fn /\ fn_inst_wf fn /\ active_inst fn inst s /\
  ~is_terminator inst.inst_opcode /\ step_inst fuel ctx inst s = OK t /\
  (^(sccp_point ``fn:ir_function`` ``s:venom_state`` ``G:(string,num # num) fmap``)) ==>
  ^(sccp_point ``fn:ir_function`` ``t with vs_inst_idx := SUC s.vs_inst_idx``
      ``step_prov PG G inst t``)
Proof
  strip_tac >>
  `inst_wf inst` by metis_tac[active_inst_def,fn_inst_wf_every_bb,EVERY_EL] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  match_mp_tac (Q.INST [`inst` |-> `inst`, `G` |-> `G`] sccp_next_point) >>
  fs[sccp_lattice_agrees_def] >>
  metis_tac[sccp_transfer_values_agree,sccp_prov_transfer,sccp_lattice_agrees_def]
QED

Theorem sccp_resume_point[local]:
  wf_function fn /\ fn_inst_wf fn /\ active_inst fn callinst s /\
  callinst.inst_opcode = INVOKE /\
  bind_outputs callinst.inst_outputs vals (adopt_return_fmp ret (merge_callee_state s last)) =
    SOME t /\
  (^(sccp_point ``fn:ir_function`` ``s:venom_state`` ``G:(string,num # num) fmap``)) ==>
  ^(sccp_point ``fn:ir_function`` ``t with vs_inst_idx := SUC s.vs_inst_idx``
      ``DRESTRICT (G:(string,num # num) fmap) (COMPL (set callinst.inst_outputs))``)
Proof
  strip_tac >>
  `inst_wf callinst` by metis_tac[active_inst_def,fn_inst_wf_every_bb,EVERY_EL] >>
  match_mp_tac (Q.INST [`inst` |-> `callinst`, `G` |-> `G`] sccp_next_point) >>
  simp[FDOM_DRESTRICT,sccp_transfer_keeps_unwritten] >>
  conj_tac >- (
    drule (Q.ISPEC `\z:venom_state. z.vs_current_bb` bind_outputs_preserves
      |> SIMP_RULE (srw_ss()) [update_var_def]) >>
    simp[adopt_return_fmp_def,merge_callee_state_def,AllCaseEqs()] >>
    Cases_on `ret.iret_adopt_fmp` >> simp[]) >>
  rw[sccp_values_agree_def] >>
  Cases_on `MEM x callinst.inst_outputs`
  >- (fs[sccp_lattice_agrees_def] >>
      `const_lookup (sccp_transfer_inst fn callinst
        (df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx)).sl_vals x =
        CL_Bottom` by
        (mp_tac (Q.SPECL [`fn`,`callinst`,
           `df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx`,
           `x`] sccp_transfer_nonfoldable_bottom) >>
         simp[is_terminator_def,is_sccp_foldable_def,const_lookup_def]) >>
      simp[sccp_value_agrees_def]) >>
  drule_all bind_outputs_lookup_outside >> strip_tac >>
  drule bind_outputs_labels >> strip_tac >> Cases_on `ret.iret_adopt_fmp` >>
  fs[sccp_transfer_keeps_unwritten,sccp_lattice_agrees_def,sccp_values_agree_def,
     lookup_var_def,adopt_return_fmp_def,merge_callee_state_def,AllCaseEqs()] >>
  metis_tac[]
QED

Theorem sccp_frame_points[local]:
  !vs C stk PG G tn fn inst s.
    frame_reachable retaint vs C stk PG G tn fn inst s ==>
    vs.vs_vars = FEMPTY /\
    EVERY (\f. wf_function f /\ wf_ssa f /\ fn_inst_wf f) C.ctx_functions ==>
    MEM fn C.ctx_functions /\
    (^(sccp_point ``fn:ir_function`` ``s:venom_state`` ``G:(string,num # num) fmap``)) /\
    EVERY (\f. MEM f.cf_fn C.ctx_functions /\ active_inst f.cf_fn f.cf_inst f.cf_state /\
      f.cf_inst.inst_opcode = INVOKE /\
      (^(sccp_point ``f.cf_fn`` ``f.cf_state`` ``f.cf_prov``))) stk
Proof
  ho_match_mp_tac frame_reachable_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  simp[EVERY_MEM] >> strip_tac >> fs[EVERY_MEM]
  >- (drule lookup_function_MEM >> strip_tac >>
      mp_tac (Q.INST [`t` |-> `vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                         vs_inst_idx := 0 |>`, `u` |-> `s`] sccp_start_point) >>
      simp[] >> metis_tac[])
  >- (res_tac >> mp_tac (Q.INST [`PG` |-> `PG`, `inst` |-> `inst`, `ctx` |-> `C`,
       `s` |-> `s`, `t` |-> `s'`] sccp_next_step) >> simp[] >> metis_tac[])
  >- (res_tac >> drule_all sccp_block_point >> simp[])
  >- (drule lookup_function_MEM >> strip_tac >>
      drule setup_callee_fn_entry_state >> simp[fn_entry_state_def] >> strip_tac >>
      mp_tac (Q.INST [`fn` |-> `fn'`, `t` |-> `cs`, `u` |-> `s''`] sccp_start_point) >>
      simp[] >> metis_tac[])
  >- (res_tac >>
      mp_tac (Q.INST [`callinst` |-> `f.cf_inst`,`fn` |-> `f.cf_fn`,`s` |-> `f.cf_state`,
        `last` |-> `s_end`,`ret` |-> `ret`,`vals` |-> `ret.iret_values`,`t` |-> `s'`,
        `G` |-> `f.cf_prov`] sccp_resume_point) >> simp[])
QED

(* At every executed visit and at every saved caller frame's INVOKE, a
   variable the run tracker holds is at bottom.  By rule induction on
   frame_reachable; the frame clause is what the return rule needs.
   Suppliers: vs_vars = FEMPTY from o1_run_state_ok; wf_function and
   fn_inst_wf from the O2 shape; wf_ssa from the row (R8). *)
Theorem sccp_tracked_bottom:
  !retaint vs C stk PG G tn fn inst s.
    frame_reachable retaint vs C stk PG G tn fn inst s /\
    vs.vs_vars = FEMPTY /\
    EVERY (\f. wf_function f /\ wf_ssa f /\ fn_inst_wf f) C.ctx_functions ==>
    ^(sccp_point ``fn:ir_function`` ``s:venom_state``
        ``G:(string, num # num) fmap``) /\
    EVERY (\f. ^(sccp_point ``f.cf_fn`` ``f.cf_state`` ``f.cf_prov``)) stk
Proof
  rpt gen_tac >> strip_tac >> drule_all sccp_frame_points >>
  simp[EVERY_MEM] >> metis_tac[]
QED

(* Tracked provenance forces bottom. The taint-only branch remains open. *)
Theorem sccp_tainted_not_constant:
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  MEM (Var v) inst.inst_operands /\
  (op_taint tn (Var v) <> {} \/ op_prov G (Var v) <> NONE) ==>
  !c. const_lookup
        (df_at sccp_bottom (sccp_df_analyze fn)
           s.vs_current_bb s.vs_inst_idx).sl_vals v <> CL_Const c
Proof
  strip_tac
  >- cheat >>
  `EVERY (\f. wf_function f /\ wf_ssa f /\ fn_inst_wf f) C.ctx_functions` by
    fs[EVERY_MEM, o1_ctx_shape_at_def, o1_fn_shape_at_def] >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `frame_reachable F vs C stk PG G tn fn inst s` by
    metis_tac[frame_reachable_while_unrestricted] >>
  `v IN FDOM G` by fs[op_prov_def, FLOOKUP_DEF] >>
  drule_all sccp_tracked_bottom >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Triviality o2_in_place_input_function_wf:
  MEM j [3; 5; 11; 14; 19] /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (o2_fn_row_djmp_inv j) C.ctx_functions ==>
  EVERY (\fn. wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn) C.ctx_functions
Proof
  simp[o1_ctx_shape_at_def, EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `!f. MEM f _ ==> o1_fn_shape_at _ _ f` drule >>
  qpat_x_assum `!f. MEM f _ ==> o2_fn_row_djmp_inv _ f` drule >>
  fs[o1_fn_shape_at_def, o2_fn_row_djmp_inv_def, o2_fn_row_def]
QED

val drule_o2_in_place_input_function_wf =
  `MEM j [3; 5; 11; 14; 19]` by
    (qpat_x_assum `MEM (j:num) _` mp_tac >> REWRITE_TAC [MEM] >> metis_tac[]) >>
  drule_all o2_in_place_input_function_wf >>
  qpat_x_assum `MEM (j:num) [3; 5; 11; 14; 19]` (K ALL_TAC);

(* The SCCP stage's antecedents give sccp_tracked_bottom's: vs_vars from
   o1_run_state_ok (o1_initial_state_ok); wf_function and fn_inst_wf from
   o1_fn_shape_at ShapeO2 of each function; wf_ssa from R8 of the row at
   5, 11 and 19. *)
Theorem sccp_stage_tracked_bottom:
  MEM j [5; 11; 19] /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  o1_run_state_ok vs /\
  frame_reachable retaint vs C stk PG G tn fn inst s ==>
  ^(sccp_point ``fn:ir_function`` ``s:venom_state``
      ``G:(string, num # num) fmap``) /\
  EVERY (\f. ^(sccp_point ``f.cf_fn`` ``f.cf_state`` ``f.cf_prov``)) stk
Proof
  strip_tac >> drule_o2_in_place_input_function_wf >> strip_tac >>
  irule sccp_tracked_bottom >>
  fs[o1_run_state_ok_def, o1_initial_state_ok_def] >> metis_tac[]
QED

(* The four texts below are SCCP's in-place facts (o2PtrInPlaceScratch) over
   the stage's own antecedent, whose row gives wf_ssa (R8).  They are here
   because the first needs sccp_stage_tracked_bottom. *)

(* OWED PROOF, a placeholder until a lane proves it.  The frame_reachable form
   of sue_frame_reach_operand_defined: an operand of a reached instruction
   has a value.  The two entry facts are o1_initial_state_ok's, the three
   function facts the shape's and the row's. *)
Theorem frame_reachable_operand_defined:
  EVERY (\f. wf_function f /\ wf_ssa f /\ fn_inst_wf f) C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable F vs C stk PG G tn fn inst s /\
  inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands ==>
  v IN FDOM s.vs_vars
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `EVERY wf_function C.ctx_functions` by (fs[EVERY_MEM] >> metis_tac[]) >>
  drule_all (GEN_ALL o2AssignElimCopyRunTheory.ae_frame_reach_value) >> strip_tac >>
  irule o1ContractSueTheory.sue_frame_reach_operand_defined >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Triviality sccp_substitution_preserves_values:
  sccp_values_agree vals s /\
  (!v. MEM (Var v) ops ==> v IN FDOM s.vs_vars) ==>
  LIST_REL (\op op'. eval_operand op' s = eval_operand op s /\
                     (!w. op = Lit w ==> op' = Lit w))
    ops (MAP (const_subst_op vals) ops)
Proof
  strip_tac >> simp[LIST_REL_MAP2] >> irule LIST_REL_refl >>
  Cases >> simp[const_subst_op_def] >> rpt strip_tac >>
  rename1 `MEM (Var v) ops` >> Cases_on `const_lookup vals v` >> simp[] >>
  `?w. FLOOKUP s.vs_vars v = SOME w` by
    metis_tac[finite_mapTheory.flookup_thm, optionTheory.NOT_NONE_SOME] >>
  fs[sccp_values_agree_def, venomStateTheory.eval_operand_def,
     venomStateTheory.lookup_var_def] >>
  qpat_x_assum `!x w. FLOOKUP _ x = SOME w ==> _` (qspecl_then [`v`, `w`] mp_tac) >>
  simp[sccp_value_agrees_def]
QED

Triviality sccp_wf_at_visit:
  o1_ctx_shape_at ShapeO2 C /\ frame_reachable F vs C stk PG G tn fn i s ==>
  inst_wf i /\ i.inst_opcode <> DRET
Proof
  strip_tac >>
  `MEM fn C.ctx_functions /\ MEM i (fn_insts fn)` by
    metis_tac[frame_reachable_functions_member, active_inst_mem_fn_insts,
              o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, fn_inst_wf_def,
     dretDesugarDefsTheory.no_dret_def] >> metis_tac[fn_insts_mem_block]
QED

Triviality sccp_subst_map_values:
  sccp_values_agree vals s /\ (!v. MEM (Var v) ops ==> v IN FDOM s.vs_vars) ==>
  !op. MEM op ops ==> eval_operand (const_subst_op vals op) s = eval_operand op s
Proof
  strip_tac >> drule_all sccp_substitution_preserves_values >>
  simp[LIST_REL_EL_EQN, EL_MAP, MEM_EL] >> metis_tac[]
QED

Triviality sccp_subst_ghosts:
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\
  vals = (df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx).sl_vals ==>
  !op. MEM op i.inst_operands ==>
    op_prov G (const_subst_op vals op) = op_prov G op /\
    op_taint tn (const_subst_op vals op) = op_taint tn op
Proof
  strip_tac >> Cases >> simp[const_subst_op_def] >> rpt strip_tac >>
  rename1 `MEM (Var v) i.inst_operands` >>
  Cases_on `const_lookup vals v` >> gvs[op_prov_def, op_taint_def] >>
  CCONTR_TAC >>
  mp_tac (Q.INST [`C` |-> `C`, `vs` |-> `vs`, `stk` |-> `stk`,
      `PG` |-> `PG`, `G` |-> `G`, `tn` |-> `tn`, `fn` |-> `fn`,
      `inst` |-> `i`, `s` |-> `s`, `v` |-> `v`] sccp_tainted_not_constant) >>
  simp[op_taint_def, op_prov_def] >> metis_tac[]
QED

Triviality sccp_return_taint:
  ^sccp_in /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' inst' s /\ inst'.inst_opcode = RETURN ==>
  ret_taint tn inst' s SUBSET ret_taint tn inst s
Proof
  strip_tac >> drule_o2_in_place_input_function_wf >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[EVERY_MEM] >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `active_inst fn inst s` by metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  drule_all (GEN_ALL frameRawProjectionTheory.frame_reachable_raw) >> strip_tac >>
  drule_then assume_tac contextRawReachableTheory.raw_reachable_lookup >>
  drule_all sccp_active_inst_rewrite >> strip_tac >>
  qabbrev_tac `lat = df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx` >>
  `inst' = inst \/ (inst.inst_opcode = RETURN /\
    inst' = inst with inst_operands := MAP (const_subst_op lat.sl_vals) inst.inst_operands)` by
    (qpat_x_assum `inst' = _` mp_tac >> simp[sccp_inst_def, LET_THM, AllCaseEqs()] >>
     rpt strip_tac >> gvs[passSharedDefsTheory.mk_nop_inst_def])
  >- simp[] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `inst.inst_opcode <> PHI` by simp[] >>
  `!v. MEM (Var v) inst.inst_operands ==> v IN FDOM s.vs_vars` by
    metis_tac[frame_reachable_operand_defined] >>
  `sccp_lattice_agrees lat s` by
    (unabbrev_all_tac >> metis_tac[sccp_stage_tracked_bottom]) >>
  qpat_x_assum `inst' = if _ then _ else _` kall_tac >>
  fs[sccp_lattice_agrees_def] >>
  `!op. MEM op inst.inst_operands ==>
    eval_operand (const_subst_op lat.sl_vals op) s = eval_operand op s` by
    metis_tac[sccp_subst_map_values] >>
  Cases_on `inst.inst_operands` >> simp[ret_taint_def] >>
  rename1 `inst.inst_operands = a::ops` >> Cases_on `ops` >> simp[ret_taint_def] >>
  rename1 `inst.inst_operands = a::n::rest` >> Cases_on `rest` >>
  fs[ret_taint_def, FORALL_AND_THM]
QED

Triviality sccp_subst_label:
  const_subst_op vals op = Label l <=> op = Label l
Proof
  Cases_on `op` >> simp[const_subst_op_def] >>
  CASE_TAC >> simp[]
QED

Triviality sccp_map_step_ghosts:
  inst_wf i /\ i.inst_opcode <> DRET /\
  k = i with inst_operands := MAP (const_subst_op vals) i.inst_operands /\
  (!op. MEM op i.inst_operands ==>
     eval_operand (const_subst_op vals op) s = eval_operand op s /\
     op_prov G (const_subst_op vals op) = op_prov G op /\
     op_taint tn (const_subst_op vals op) = op_taint tn op) ==>
  step_prov PG G k s' = step_prov PG G i s' /\
  step_taint k s s' tn = step_taint i s s' tn
Proof
  strip_tac >>
  `out_prov PG G k s' = out_prov PG G i s'` by
    (mp_tac (Q.INST [`j` |-> `k`, `i` |-> `i`, `f` |-> `const_subst_op vals`,
                    `G'` |-> `G`, `G` |-> `G`, `PG` |-> `PG`,
                    `t1` |-> `s'`, `s1` |-> `s'`] o2Keep2StepTheory.keep2_out_prov) >>
     simp[] >> disch_then irule >> strip_tac >> fs[inst_wf_def, const_subst_op_def]) >>
  mp_tac (Q.INST [`j` |-> `k`, `i` |-> `i`, `f` |-> `const_subst_op vals`,
                  `t` |-> `s`, `s` |-> `s`, `tn'` |-> `tn`, `tn` |-> `tn`]
    o2Keep2StepTheory.keep2_taint_outputs) >> simp[] >> strip_tac >>
  `source_memory_write_ranges k s = source_memory_write_ranges i s` by
    (mp_tac (Q.INST [`i` |-> `i`, `f` |-> `const_subst_op vals`,
                     `t` |-> `s`, `s` |-> `s`] o2Keep2AccessTheory.keep2_ranges_map) >>
     simp[const_subst_op_def]) >>
  gvs[step_prov_def, step_taint_def, mem_taint_def, step_writes_def, adopt_reset_def]
QED

Triviality sccp_control_ghosts:
  MEM k.inst_opcode [JMP; JNZ; ASSERT; ASSERT_UNREACHABLE; NOP] /\
  k.inst_outputs = [] ==>
  step_prov PG G k s' = G /\
  step_taint k s s' tn = tn with t_mem := tn.t_mem UNION new_site_bytes s s'
Proof
  rw[] >> gvs[MEM, step_prov_def, set_prov_def, step_taint_def,
              mem_taint_def, step_writes_def, codegenRelTheory.source_memory_write_ranges_def,
              written_taint_def, store_taint_def, adopt_reset_def, imm_taint_def,
              set_var_taint_def, range_bytes_def, taint_component_equality,
              finite_mapTheory.DRESTRICT_UNIV] >>
  BasicProvers.every_case_tac >> simp[]
QED

Triviality sccp_map_decode_invoke:
  decode_invoke (i with inst_operands := MAP (const_subst_op vals) i.inst_operands) =
  case decode_invoke i of
    NONE => NONE
  | SOME (nm, ops) => SOME (nm, MAP (const_subst_op vals) ops)
Proof
  irule passSharedSubstTheory.decode_invoke_map >>
  simp[const_subst_op_def, sccp_subst_label]
QED

Triviality sccp_halt_taint_pair:
  ^sccp_in /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' k s /\ step_inst fuel C' k s = Halt h ==>
  step_taint k s h tn = step_taint i s h tn /\
  ret_taint tn k s SUBSET ret_taint tn i s
Proof
  strip_tac >> reverse conj_tac
  >- (Cases_on `k.inst_opcode = RETURN`
      >- (mp_tac (Q.INST [`inst` |-> `i`, `inst'` |-> `k`] sccp_return_taint) >>
          simp[]) >>
      simp[ret_taint_def]) >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_o2_in_place_input_function_wf >> strip_tac >>
  `EVERY wf_function C.ctx_functions /\ EVERY (\f. wf_ssa f) C.ctx_functions`
    by fs[EVERY_MEM] >>
  `active_inst fn i s` by metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  drule_all (GEN_ALL frameRawProjectionTheory.frame_reachable_raw) >> strip_tac >>
  drule_then assume_tac contextRawReachableTheory.raw_reachable_lookup >>
  `~MEM k.inst_opcode [JMP; NOP]` by
    (drule opcodeClassTheory.step_inst_halt_opcodes >> strip_tac >> gvs[]) >>
  drule_all sccp_active_inst_origin >> simp[] >>
  disch_then (DISJ_CASES_THEN2 SUBST1_TAC strip_assume_tac) >- simp[] >>
  drule_all sccp_wf_at_visit >> strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars` by
    metis_tac[frame_reachable_operand_defined] >>
  qabbrev_tac `lat = df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx` >>
  `sccp_lattice_agrees lat s` by
    (unabbrev_all_tac >> metis_tac[sccp_stage_tracked_bottom]) >>
  fs[sccp_lattice_agrees_def] >>
  `!op. MEM op i.inst_operands ==>
      eval_operand (const_subst_op lat.sl_vals op) s = eval_operand op s` by
    metis_tac[sccp_subst_map_values] >>
  `!op. MEM op i.inst_operands ==>
      op_prov G (const_subst_op lat.sl_vals op) = op_prov G op /\
      op_taint tn (const_subst_op lat.sl_vals op) = op_taint tn op` by
    metis_tac[sccp_subst_ghosts, markerTheory.Abbrev_def] >>
  metis_tac[sccp_map_step_ghosts]
QED

(* At the active slot the tracked run gives the defined operands and a
   sound SCCP lattice. The substitution keeps their values and ghosts.
   Folded control instructions have no outputs or memory effects. *)
Theorem sccp_steps_ok:
  ^sccp_in ==>
  ip_steps_ok F (\G tn fn i s. ~decode_stop G tn fn s) vs C C'
Proof
  strip_tac >> drule_o2_in_place_input_function_wf >> strip_tac >>
  `EVERY wf_function C.ctx_functions /\ EVERY (\fn. wf_ssa fn) C.ctx_functions` by
    fs[EVERY_MEM] >>
  `?lo. fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs` by
    metis_tac[src_inv_of_def] >>
  pop_assum strip_assume_tac >>
  simp[ip_steps_ok_def] >> rpt gen_tac >> strip_tac >>
  rename1 `frame_reachable_while _ _ _ C stk PG G tn fn inst s` >>
  rename1 `active_inst fn' inst' s` >> conj_tac
  >- (drule_all (GEN_ALL sccp_guard_pulls_back) >> strip_tac >>
      drule_all sccp_stage_same_layout >> metis_tac[ip_guard_of_stop_transfer]) >>
  strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `active_inst fn inst s` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  drule_all (GEN_ALL frameRawProjectionTheory.frame_reachable_raw) >> strip_tac >>
  drule_then assume_tac contextRawReachableTheory.raw_reachable_lookup >>
  drule_all sccp_active_inst_rewrite >> strip_tac >>
  drule_all sccp_wf_at_visit >> strip_tac >>
  Cases_on `inst' = inst` >- simp[step_inst_non_invoke, SUBSET_REFL] >>
  `!fuel h. step_inst fuel C' inst' s = Halt h ==>
    (step_taint inst' s h tn).t_stor SUBSET (step_taint inst s h tn).t_stor /\
    (step_taint inst' s h tn).t_trans SUBSET (step_taint inst s h tn).t_trans /\
    (step_taint inst' s h tn).t_imm SUBSET (step_taint inst s h tn).t_imm /\
    ret_taint tn inst' s SUBSET ret_taint tn inst s` by
    (rpt strip_tac >> drule_all sccp_halt_taint_pair >> simp[SUBSET_REFL]) >>
  `inst.inst_opcode <> PHI` by (strip_tac >> fs[sccp_inst_def, LET_THM]) >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!v. MEM (Var v) inst.inst_operands ==> v IN FDOM s.vs_vars` by
    metis_tac[frame_reachable_operand_defined] >>
  qabbrev_tac `lat = df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx` >>
  `sccp_lattice_agrees lat s` by (unabbrev_all_tac >> metis_tac[sccp_stage_tracked_bottom]) >>
  qpat_x_assum `MEM j [5; 11; 19]` kall_tac >> fs[sccp_lattice_agrees_def] >>
  `!op. MEM op inst.inst_operands ==>
     eval_operand (const_subst_op lat.sl_vals op) s = eval_operand op s` by
    metis_tac[sccp_subst_map_values] >>
  `!op. MEM op inst.inst_operands ==>
     op_prov G (const_subst_op lat.sl_vals op) = op_prov G op /\
     op_taint tn (const_subst_op lat.sl_vals op) = op_taint tn op` by
    metis_tac[sccp_subst_ghosts, markerTheory.Abbrev_def] >>
  `!fuel ctx. step_inst fuel ctx inst' s = step_inst fuel ctx inst s` by
    metis_tac[sccpProofsBaseTheory.sccp_inst_step_correct_cond, sccp_agree_cond_const] >>
  `fn_inst_wf fn /\ MEM inst (fn_insts fn)` by
    (simp[EVERY_MEM] >> fs[EVERY_MEM] >>
     metis_tac[lookup_function_MEM, active_inst_mem_fn_insts]) >>
  drule_all sccpWeakSsaTheory.sccp_rewrite_form >>
  disch_then (qspecl_then [`s.vs_inst_idx`, `bb`] mp_tac) >>
  simp[GSYM markerTheory.Abbrev_def, LET_THM] >>
  qpat_x_assum `inst' = sccp_inst _ inst` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  qpat_x_assum `inst' = inst \/ _` (DISJ_CASES_THEN2 (fn th => fs[th]) ASSUME_TAC) >>
  qpat_x_assum `inst' = (inst with inst_operands := _) \/ _` (DISJ_CASES_THEN ASSUME_TAC)
  >- (
    conj_tac
    >- (strip_tac >> `inst'.inst_opcode <> INVOKE` by simp[] >>
        simp[step_inst_non_invoke] >> rpt strip_tac >>
        mp_tac (Q.INST [`k` |-> `inst'`, `i` |-> `inst`, `s` |-> `s`,
                        `s'` |-> `s'`, `tn` |-> `tn`, `vals` |-> `lat.sl_vals`,
                        `G` |-> `G`, `PG` |-> `PG`] sccp_map_step_ghosts) >>
        simp[]) >>
    strip_tac >>
    `decode_invoke inst' = case decode_invoke inst of
        NONE => NONE | SOME (nm, ops) => SOME (nm, MAP (const_subst_op lat.sl_vals) ops)` by
      metis_tac[sccp_map_decode_invoke] >>
    Cases_on `decode_invoke inst` >> fs[] >> Cases_on `x` >> fs[] >> rpt strip_tac >>
    rename1 `decode_invoke inst = SOME (callee, args)` >>
    `!op. MEM op args ==> MEM op inst.inst_operands` by
      fs[decode_invoke_def, AllCaseEqs(), MEM] >>
    simp[MAP_MAP_o, MAP_EQ_f] >> metis_tac[ae_eval_operands_map]) >>
  qpat_x_assum `(inst.inst_opcode = JNZ /\ _) \/ _` strip_assume_tac >>
  `inst'.inst_opcode <> INVOKE /\ inst.inst_opcode <> INVOKE /\
    MEM inst'.inst_opcode [JMP; JNZ; ASSERT; ASSERT_UNREACHABLE; NOP] /\
    MEM inst.inst_opcode [JMP; JNZ; ASSERT; ASSERT_UNREACHABLE; NOP] /\
    inst.inst_outputs = [] /\ inst'.inst_outputs = []` by
    gvs[MEM, passSharedDefsTheory.mk_nop_inst_def, inst_wf_def] >>
  asm_simp_tac bool_ss [] >>
  metis_tac[step_inst_non_invoke, sccp_control_ghosts]
QED

Theorem sccp_pullback:
  ^sccp_in /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C' stk' PG' G' tn' fn' inst' t ==>
  pullback_at F (\G tn fn i s. ~decode_stop G tn fn s) vs C (ip_pair C')
    stk' PG' G' tn' fn' inst' t
Proof
  strip_tac >> irule ip_pullback >>
  `ctx_same_layout C C'` by (irule sccp_stage_same_layout >> metis_tac[]) >>
  `ip_steps_ok F (\G tn fn i s. ~decode_stop G tn fn s) vs C C'`
    by (irule sccp_steps_ok >> metis_tac[]) >>
  simp[]
QED

(* A folded control instruction has empty memory ranges and no tainted
   operands. In the substitution case the mapped operands retain the
   values and ghosts used by the access and taint checks. *)
Theorem sccp_ptr_state_ok_pair:
  ^sccp_in /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' inst' s /\
  ptr_state_ok lo G tn fn inst s ==>
  ptr_state_ok lo G tn fn' inst' s
Proof
  strip_tac >> drule_o2_in_place_input_function_wf >> strip_tac >>
  `EVERY wf_function C.ctx_functions /\ EVERY (\fn. wf_ssa fn) C.ctx_functions` by
    fs[EVERY_MEM] >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_all sccp_stage_same_layout >> strip_tac >>
  drule_all ip_pair_at_source >> strip_tac >>
  `in_revert_forward fn s ==> in_revert_forward fn' s` by
    metis_tac[sccp_mem_exempt_kept] >>
  `active_inst fn inst s` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  drule_all (GEN_ALL frameRawProjectionTheory.frame_reachable_raw) >> strip_tac >>
  drule_then assume_tac contextRawReachableTheory.raw_reachable_lookup >>
  drule_all sccp_active_inst_operands >>
  disch_then (DISJ_CASES_THEN2 SUBST1_TAC (DISJ_CASES_THEN2 ASSUME_TAC strip_assume_tac))
  >- (qpat_x_assum `ptr_state_ok lo G tn fn inst s` mp_tac >>
      qpat_x_assum `in_revert_forward fn s ==> in_revert_forward fn' s` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      simp[ptr_state_ok_def, access_ok_def, taint_ok_def] >> metis_tac[])
  >- (pop_assum strip_assume_tac >> asm_simp_tac bool_ss
          [ptr_state_ok_def, access_ok_def, taint_ok_def, MEM, op_taint_def,
          codegenRelTheory.source_memory_write_ranges_def,
          contextCodegenRelTheory.source_memory_read_ranges_def] >> simp[]) >>
  drule_all sccp_wf_at_visit >> strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!v. MEM (Var v) inst.inst_operands ==> v IN FDOM s.vs_vars` by
    metis_tac[frame_reachable_operand_defined] >>
  qabbrev_tac `lat = df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx` >>
  `sccp_lattice_agrees lat s` by (unabbrev_all_tac >> metis_tac[sccp_stage_tracked_bottom]) >>
  fs[sccp_lattice_agrees_def] >>
  `!op. MEM op inst.inst_operands ==>
      eval_operand (const_subst_op lat.sl_vals op) s = eval_operand op s` by
    metis_tac[sccp_subst_map_values] >>
  `!op. MEM op inst.inst_operands ==>
      op_prov G (const_subst_op lat.sl_vals op) = op_prov G op /\
      op_taint tn (const_subst_op lat.sl_vals op) = op_taint tn op` by
    metis_tac[sccp_subst_ghosts, markerTheory.Abbrev_def] >>
  `source_memory_read_ranges inst' s = source_memory_read_ranges inst s /\
   source_memory_write_ranges inst' s = source_memory_write_ranges inst s` by
    (mp_tac (Q.INST [`i` |-> `inst`, `f` |-> `const_subst_op lat.sl_vals`,
                     `t` |-> `s`, `s` |-> `s`] o2Keep2AccessTheory.keep2_ranges_map) >>
     simp[const_subst_op_def]) >>
  fs[ptr_state_ok_def] >>
  mp_tac (Q.INST [`f` |-> `const_subst_op lat.sl_vals`,
                  `i` |-> `inst`, `j` |-> `inst'`, `fn` |-> `fn`, `fn'` |-> `fn'`,
                  `s` |-> `s`, `t` |-> `s`, `tn` |-> `tn`, `tn'` |-> `tn`]
    o2Keep2AccessTheory.keep2_taint_map) >>
  mp_tac (Q.INST [`f` |-> `const_subst_op lat.sl_vals`, `lo` |-> `lo`,
                  `i` |-> `inst`, `j` |-> `inst'`, `fn` |-> `fn`, `fn'` |-> `fn'`,
                  `s` |-> `s`, `t` |-> `s`, `G` |-> `G`, `G'` |-> `G`]
    o2Keep2AccessTheory.keep2_access_map) >>
  simp[const_subst_op_def]
QED


Theorem sccp_taint_observations:
  ^sccp_in ==> ^taint_observations
Proof
  strip_tac >>
  `ctx_same_layout C C'` by metis_tac[sccp_stage_same_layout] >>
  `ip_steps_ok F (\G tn fn i s. ~decode_stop G tn fn s) vs C C'` by
    (irule sccp_steps_ok >> metis_tac[]) >>
  metis_tac[ip_request_observations, ip_final_observations]
QED

(* The run carry at 6, 12 and 20, as at 4 and 15. *)
Theorem sccp_ptr_run_carry:
  ^sccp_in /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs ==>
  ptr_run_ok F lo C' vs
Proof
  strip_tac >> irule ip_ptr_run_carry >> qexists_tac `C` >>
  `ptr_run_ok F lo C vs` by metis_tac[ptr_discipline_of_run_ok] >>
  drule o2PtrInPlaceScratchTheory.sccp_no_new_dalloca >>
  `ip_steps_ok F (\G tn fn i s. ~decode_stop G tn fn s) vs C C'`
    by (irule sccp_steps_ok >> metis_tac[]) >>
  rpt strip_tac >> simp[] >> rpt conj_tac >> rpt strip_tac
  >~ [`ptr_state_ok _ _ _ fn' _ _`]
  >- (irule sccp_ptr_state_ok_pair >> metis_tac[])
  >~ [`pullback_at`]
  >- (irule sccp_pullback >> metis_tac[])
QED

Triviality sccp_stage_pointer:
  ^sccp_in /\
  (!P. EVERY (o2_ptr_ok P) C.ctx_functions ==>
       EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions) ==>
  ?lo. fixed_region_reserved lo C' /\ ptr_discipline_of F o2_ptr_ok lo C' vs
Proof
  strip_tac >>
  `?lo. fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs`
    by metis_tac[src_inv_of_def] >>
  qexists_tac `lo` >> `ptr_run_ok F lo C' vs` by metis_tac[sccp_ptr_run_carry] >>
  fs[ptr_discipline_of_run_ok, ctx_pass_stage_def, fixed_region_reserved_def] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

(* SCCP's positional origin gives the operand list to relate. *)
Theorem sccp_ip_mem_kept:
  ^sccp_in ==> ip_mem_kept vs C C'
Proof
  strip_tac >>
  drule_o2_in_place_input_function_wf >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  rw[ip_mem_kept_def] >>
  `active_inst fn inst s` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  drule_all (GEN_ALL frameRawProjectionTheory.frame_reachable_raw) >>
  strip_tac >> drule_then assume_tac contextRawReachableTheory.raw_reachable_lookup >>
  drule_all sccp_active_inst_origin >>
  disch_then (DISJ_CASES_THEN2 SUBST1_TAC (DISJ_CASES_THEN2 ASSUME_TAC strip_assume_tac))
  >- simp[LIST_REL_refl]
  >- fs[] >>
  simp[] >> disj2_tac >> irule sccp_substitution_preserves_values >>
  drule_all sccp_stage_tracked_bottom >> simp[sccp_lattice_agrees_def] >>
  rpt strip_tac >> irule frame_reachable_operand_defined >> metis_tac[]
QED

(* The per-pair step, in the form of ae_keep2_mem_carry.  t = s in ip_pair. *)
Theorem sccp_ip_mem_carry:
  ^sccp_in /\
  frame_reachable F vs C stk PG G tn fn i s /\
  ip_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' i' t ==>
  (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' i' t) /\
  (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' i' t) /\
  (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' i' t)
Proof
  strip_tac >>
  `ip_mem_kept vs C C'` by metis_tac[sccp_ip_mem_kept] >>
  `EVERY (\fn. wf_ssa fn) C.ctx_functions` by
    (drule_o2_in_place_input_function_wf >> simp[EVERY_MEM] >> metis_tac[]) >>
  `?lo. fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs` by
    metis_tac[src_inv_of_def] >>
  pop_assum strip_assume_tac >>
  `mem_check_exempt fn i s ==> mem_check_exempt fn' i' t` by
    metis_tac[sccp_mem_exempt_kept, mem_check_exempt_def] >>
  drule_then strip_assume_tac sccp_no_new_dalloca >>
  metis_tac[ip_mem_carry]
QED

open venomPassDispatcherTheory venomWeakSsaDefsTheory

Theorem sccp_stage_functions[local]:
  ctx_pass_stage rp (CFP_Simple VP_SCCP) view C C' ==>
  LIST_REL (\f g. sccp_function f = SOME g /\
    ?observed s out. fn_pass_step rp (CFP_Simple VP_SCCP) observed s f out /\
                     out.fpo_function = g) C.ctx_functions C'.ctx_functions
Proof
  simp[ctx_pass_stage_def] >> strip_tac >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[] >> rpt gen_tac >> strip_tac >> conj_tac
  >- (rename1 `sccp_function f = SOME g` >>
      qpat_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
      simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
      Cases_on `sccp_function f` >> simp[fn_pass_output_def] >>
      strip_tac >> gvs[]) >>
  metis_tac[]
QED

Theorem sccp_stage_static_o2_ptr_ok:
  MEM j [5; 11; 19] /\
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  EVERY (\fn. o2_ptr_ok P fn) C.ctx_functions ==>
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions
Proof
  simp[o1_ctx_shape_at_def, EVERY_MEM] >> strip_tac >>
  drule sccp_stage_functions >> strip_tac >>
  gen_tac >> disch_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> gvs[] >>
  rename1 `sccp_function f = SOME out.fpo_function` >>
  qpat_assum `!f. MEM f C.ctx_functions ==> o1_fn_shape_at _ _ _`
    (drule_then assume_tac) >>
  qpat_assum `!f. MEM f C.ctx_functions ==> o2_fn_row_djmp_inv _ _`
    (drule_then assume_tac) >>
  qpat_assum `!f. MEM f C.ctx_functions ==> o2_ptr_ok _ _`
    (drule_then assume_tac) >>
  `?early. wf_ssa f /\ scfg_djmp_inv early f` by
    (fs[o2_fn_row_djmp_inv_def, o2_fn_row_def, Excl "isPREFIX"] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  fs[o1_fn_shape_at_def] >>
  drule_all_then strip_assume_tac sccp_ptr_carry >>
  drule_all_then strip_assume_tac o2_sccp_row >>
  fs[ssa_weak_def] >>
  metis_tac[ssa_form_implies_ptr_defs_ok, inline_o2_ptr_reachable_from_defs]
QED

Theorem af_block_events[local]:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f ==>
  !s. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
    boundary_state f
      (\v u. !vi. ALOOKUP (af_compute_fn_var_info f) v = SOME vi ==> vi_sound vi v u)
      s ==>
    ?bb'. lookup_block s.vs_current_bb (af_transform_function f).fn_blocks = SOME bb' /\
      gas_events_block fuel ctx owner bb' s = gas_events_block fuel ctx owner bb s
Proof
  rpt strip_tac >>
  `?b. b < LENGTH f.fn_blocks /\ EL b f.fn_blocks = bb` by
    metis_tac[lookup_block_MEM, MEM_EL] >>
  qspec_then `f` (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) af_transform_blocks >>
  qpat_x_assum `!n. n < LENGTH f.fn_blocks ==> _`
    (drule_then (strip_assume_tac o BETA_RULE)) >>
  qabbrev_tac `bb' = EL b (af_transform_function f).fn_blocks` >>
  `lookup_block s.vs_current_bb (af_transform_function f).fn_blocks = SOME bb'` by
    (irule venomExecProofsTheory.MEM_lookup_block >>
     `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
     `wf_function (af_transform_function f)` by metis_tac[af_preserves_wf_function] >>
     fs[wf_function_def, fn_labels_def, Abbr `bb'`, EL_MEM]) >>
  qexists_tac `bb'` >> simp[] >>
  `LENGTH bb'.bb_instructions = LENGTH bb.bb_instructions /\
   !k. k < LENGTH bb.bb_instructions ==>
      af_inst_image f (EL k bb.bb_instructions) (EL k bb'.bb_instructions)` by
    (simp_tac (srw_ss()) [Abbr `bb'`] >>
     qpat_assum `EL b f.fn_blocks = bb` (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
     metis_tac[]) >>
  `!k v. k < LENGTH bb.bb_instructions /\ (EL k bb.bb_instructions).inst_opcode <> PHI /\
     MEM (Var v) (EL k bb'.bb_instructions).inst_operands ==>
     def_available_at f bb (SOME (EL k bb.bb_instructions)) v` by
    (rpt strip_tac >> qspecl_then [`f`, `b`, `k`, `v`] mp_tac af_transform_operands_available >>
     qpat_assum `EL b f.fn_blocks = bb` (fn th => PURE_REWRITE_TAC [th]) >>
     fs[Abbr `bb'`]) >>
  qpat_x_assum `Abbrev (bb' = _)` (K ALL_TAC) >>
  qabbrev_tac `Q = \v u. !vi. ALOOKUP (af_compute_fn_var_info f) v = SOME vi ==> vi_sound vi v u` >>
  `!u. lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\ boundary_state f Q u ==>
     gas_events_block fuel ctx owner bb' u = gas_events_block fuel ctx owner bb u`
     suffices_by metis_tac[] >>
  gen_tac >> measureInduct_on `LENGTH bb.bb_instructions - u.vs_inst_idx` >>
  rpt strip_tac >>
  PURE_ONCE_REWRITE_TAC [gas_events_block_def] >>
  Cases_on `u.vs_inst_idx < LENGTH bb.bb_instructions`
  >- (simp[get_instruction_def] >>
      qabbrev_tac `i = EL u.vs_inst_idx bb.bb_instructions` >>
      qabbrev_tac `j = EL u.vs_inst_idx bb'.bb_instructions` >>
      `af_inst_image f i j` by fs[Abbr `i`, Abbr `j`] >>
      pop_assum strip_assume_tac >>
      `get_instruction bb u.vs_inst_idx = SOME i` by simp[get_instruction_def, Abbr `i`] >>
      `!v. i.inst_opcode <> PHI /\ MEM (Var v) j.inst_operands ==>
           def_available_at f bb (SOME i) v` by fs[Abbr `i`, Abbr `j`] >>
      `step_inst fuel ctx j u = step_inst fuel ctx i u /\
       gas_events_step fuel ctx owner j u = gas_events_step fuel ctx owner i u /\
       is_terminator j.inst_opcode = is_terminator i.inst_opcode` by
        (Cases_on `j = i` >- simp[] >>
         `af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info f) i = SOME j` by
           (qpat_x_assum `j = af_transform_inst _ _ i` mp_tac >>
            simp[af_transform_inst_def] >> rpt IF_CASES_TAC >> fs[] >>
            Cases_on `af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info f) i` >> fs[]) >>
         qpat_x_assum `j = af_transform_inst _ _ i` (K ALL_TAC) >>
         drule_then strip_assume_tac af_rewrite_inst_cases >>
         simp[gas_events_step_def, is_terminator_def] >>
         match_mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `inst` |-> `i`,
           `result` |-> `j`, `dfg` |-> `dfg_build_function cur`] af_rewrite_step_at_boundary) >>
         fs[Abbr `Q`] >> metis_tac[]) >>
      qpat_assum `Abbrev (i = _)` (fn th =>
        qpat_assum `Abbrev (j = _)` (fn th' =>
          PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th),
                            GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th')])) >>
      simp[] >> Cases_on `step_inst fuel ctx i u` >> simp[] >>
      Cases_on `is_terminator i.inst_opcode` >> simp[] >>
      rename1 `step_inst fuel ctx i u = OK next` >>
      `next.vs_current_bb = u.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
      `i.inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
      `boundary_state f Q (next with vs_inst_idx := SUC u.vs_inst_idx)` by
        (fs[Abbr `i`, Abbr `Q`] >> metis_tac[boundary_state_step, af_local_fact]) >>
      qpat_x_assum `!k:num. _ ==> !u. _` (qspec_then `SUC u.vs_inst_idx` mp_tac) >>
      impl_tac >- decide_tac >>
      disch_then (qspec_then `next with vs_inst_idx := SUC u.vs_inst_idx` mp_tac) >>
      simp[]) >>
  simp[get_instruction_def]
QED

Theorem af_function_events:
  ^(sccp_function_events |> SPEC_ALL |> concl
    |> subst [``sccp_function f = SOME g`` |-> ``af_transform_function f = g``])
Proof
  strip_tac >> gvs[] >>
  qabbrev_tac `Q = \v u. !vi. ALOOKUP (af_compute_fn_var_info f) v = SOME vi ==>
                              vi_sound vi v u` >>
  `boundary_state f Q s` by
    (simp[boundary_state_def, fn_boundary_def, fn_reachable_def, boundary_pred_def] >>
     metis_tac[lookup_block_label, dom_pred_entry]) >>
  `!u. boundary_state f Q u ==>
    gas_events_blocks fuel ctx (af_transform_function f) u =
    gas_events_blocks fuel ctx f u` suffices_by metis_tac[] >>
  `(af_transform_function f).fn_name = f.fn_name` by
    (qspec_then `f` strip_assume_tac af_transform_position >>
     qpat_assum `_ with fn_blocks := _ = f` (mp_tac o Q.AP_TERM `\f. f.fn_name`) >> simp[]) >>
  Induct_on `fuel` >- simp[Once gas_events_blocks_def, SimpLHS, Once gas_events_blocks_def] >>
  gen_tac >> strip_tac >> PURE_ONCE_REWRITE_TAC [gas_events_blocks_def] >>
  mp_tac (Q.SPECL [`f.fn_blocks`, `(af_transform_function f).fn_blocks`,
    `\b t. t.bb_label = b.bb_label /\
           LIST_REL (af_inst_image f) b.bb_instructions t.bb_instructions`, `u.vs_current_bb`]
    branchOptCheckProofsTheory.lookup_block_LIST_REL) >>
  simp[af_transform_blocks] >> Cases_on `lookup_block u.vs_current_bb f.fn_blocks` >> simp[] >>
  rename1 `lookup_block u.vs_current_bb f.fn_blocks = SOME bb` >> strip_tac >>
  rename1 `lookup_block _ (af_transform_function f).fn_blocks = SOME tb` >>
  `LIST_REL (\i j. ?dfg vi. j = af_transform_inst dfg vi i) bb.bb_instructions tb.bb_instructions` by
    (fs[LIST_REL_EL_EQN] >> metis_tac[]) >>
  drule_then (qspec_then `u` assume_tac) eval_phis_af_transform_slots >>
  drule_then assume_tac phi_prefix_length_af_transform_slots >>
  Cases_on `eval_phis u bb.bb_instructions` >> simp[] >>
  rename1 `eval_phis u bb.bb_instructions = OK p` >>
  qabbrev_tac `bstart = p with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `bstart.vs_current_bb = u.vs_current_bb` by
    (simp[Abbr `bstart`] >> drule eval_phis_preserves_current_bb >> simp[]) >>
  `fn_local_fact f Q /\ boundary_state f Q bstart` by
    (simp[Abbr `bstart`, Abbr `Q`, af_local_fact] >>
     metis_tac[boundary_state_phis, af_local_fact]) >>
  `gas_events_block fuel ctx f.fn_name tb bstart =
    gas_events_block fuel ctx f.fn_name bb bstart` by
    (mp_tac (Q.INST [`owner` |-> `f.fn_name`] af_block_events) >>
     impl_tac >- simp[] >> disch_then (qspec_then `bstart` mp_tac) >> simp[Abbr `Q`]) >>
  `run_block fuel ctx tb u = run_block fuel ctx bb u` by
    (mp_tac (Q.INST [`fn` |-> `f`, `s` |-> `u`] af_block_eq_from_boundary) >>
     impl_tac >- fs[Abbr `Q`] >> simp[]) >>
  `exec_block fuel ctx tb bstart = exec_block fuel ctx bb bstart` by
    (qpat_assum `run_block _ _ tb _ = _`
       (mp_tac o PURE_REWRITE_RULE [venomExecSemanticsTheory.run_block_def]) >>
     simp[Abbr `bstart`]) >>
  simp[] >> Cases_on `exec_block fuel ctx bb bstart` >> simp[] >>
  rename1 `exec_block fuel ctx bb bstart = OK next` >>
  `run_block fuel ctx bb u = OK next` by
    simp[venomExecSemanticsTheory.run_block_def, Abbr `bstart`] >>
  metis_tac[boundary_state_block]
QED

Triviality sccp_stage_pairs:
  ^sccp_in ==>
  LIST_REL (\f g. wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    g.fn_name = f.fn_name /\ fn_entry_label g = fn_entry_label f /\
    sccp_function f = SOME g) C.ctx_functions C'.ctx_functions
Proof
  strip_tac >>
  drule_o2_in_place_input_function_wf >> strip_tac >>
  drule sccp_stage_functions >> strip_tac >>
  fs[LIST_REL_EL_EQN, EVERY_EL] >> gen_tac >> strip_tac >>
  qpat_x_assum `!m. m < LENGTH C.ctx_functions ==> _`
    (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
  `sccp_fn (EL n C.ctx_functions) = EL n C'.ctx_functions` by
    simp[sccp_fn_def] >>
  metis_tac[sccp_fn_fn_name, sccp_fn_entry_label]
QED

Triviality sccp_entry_frame_result:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ sccp_function f = SOME g /\
  fn_entry_state f s /\ terminates (run_blocks fuel ctx f s) ==>
  frame_result_rel (run_blocks fuel ctx f s) (run_blocks fuel ctx g s)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `f`] sccp_run_blocks_entry) >>
  simp[sccp_fn_def] >>
  Cases_on `run_blocks fuel ctx f s` >> Cases_on `run_blocks fuel ctx g s` >>
  gvs[frame_result_rel_def, execution_equiv_def]
QED

Triviality sccp_stage_context_result:
  ^sccp_in /\ terminates (run_context fuel C vs) ==>
  frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)
Proof
  strip_tac >> drule_all sccp_stage_pairs >> strip_tac >>
  irule (BETA_RULE (Q.INST [`shape` |-> `ShapeO2`, `R` |-> `\f g. sccp_function f = SOME g`]
    in_place_context_result)) >>
  fs[ctx_pass_stage_def, o1_run_state_ok_def, o1_initial_state_ok_def] >>
  metis_tac[sccp_entry_frame_result]
QED

Triviality sccp_stage_prefix:
  ^sccp_in ==> ^(prefix_in ``C:venom_context`` ``C':venom_context``)
Proof
  strip_tac >>
  drule_all sccp_stage_pairs >> strip_tac >>
  `C'.ctx_entry = C.ctx_entry` by fs[ctx_pass_stage_def] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  mp_tac prefix_in_of_fn_events >> impl_tac >-
    (asm_rewrite_tac[] >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     simp[] >> rpt gen_tac >> strip_tac >> asm_rewrite_tac[] >>
     rpt strip_tac >> qexists_tac `[]` >> simp[] >>
     `gas_events_blocks n ctx y s = gas_events_blocks n ctx x s` by
       (fs[fn_entry_state_def] >> metis_tac[sccp_function_events, FDOM_FEMPTY]) >>
     asm_rewrite_tac[] >>
     Cases_on `run_blocks n ctx x s` >> simp[] >>
     mp_tac (Q.INST [`f` |-> `x`, `g` |-> `y`, `fuel` |-> `n`]
       sccp_entry_frame_result) >>
     Cases_on `run_blocks n ctx y s` >>
     gvs[frame_result_rel_def, terminates_def, execution_frame_def]) >>
  disch_then ACCEPT_TAC
QED

Triviality sccp_stage_fmp_free:
  ^sccp_in ==> EVERY (\f. f.fn_eom = NONE) C'.ctx_functions /\ fmp_free_ctx C'
Proof
  strip_tac >>
  drule_all sccp_stage_pairs >> strip_tac >>
  `?P. EVERY (o2_ptr_ok P) C.ctx_functions` by
    (fs[src_inv_of_def, ptr_discipline_of_run_ok, EVERY_MEM] >> metis_tac[]) >>
  fs[src_inv_of_def, fmp_free_ctx_def, EVERY_MEM] >>
  `!g. MEM g C'.ctx_functions ==>
    g.fn_eom = NONE /\ g.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok g` by
    (gen_tac >> disch_tac >>
     drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> gvs[] >>
     rename1 `sccp_function f = SOME g` >>
     `g.fn_eom = f.fn_eom /\ g.fn_fmp_signature = f.fn_fmp_signature` by
       gvs[sccp_function_def, AllCaseEqs(), passTransformTheory.analysis_function_transform_def,
           passTransformTheory.function_map_transform_def] >>
     `ptr_defs_ok P f` by metis_tac[wf_ssa_def, ssa_form_implies_ptr_defs_ok] >>
     metis_tac[sccp_pre_fmp_syntax]) >>
  metis_tac[]
QED

Triviality sccp_stage_pulls_back:
  ^sccp_in ==> pulls_back F vs vs C C' (ip_pair C')
Proof
  PURE_REWRITE_TAC [pulls_back_def] >> strip_tac >>
  map_every qx_gen_tac [`stk'`, `PG'`, `G'`, `tn'`, `g`, `j'`, `t`] >>
  strip_tac >> drule_all sccp_pullback >> PURE_REWRITE_TAC [pullback_at_def] >>
  disch_then (qx_choosel_then [`stk`, `PG`, `G`, `tn`, `f`, `i`, `s`]
    strip_assume_tac) >>
  simp[pullback_or_stopped_def, pullback_at_def] >>
  Cases_on `decode_stop G tn f s`
  >- (drule_all sccp_steps_ok >> simp[ip_steps_ok_def] >> strip_tac >>
      gvs[ip_pair_def] >>
      qpat_x_assum `!stk PG G tn f i s g j. _`
        (qspecl_then [`stk`, `PG`, `G`, `tn`, `f`, `i`, `s`, `g`, `j'`] mp_tac) >>
      simp[] >> strip_tac >> disj2_tac >>
      qexistsl_tac [`stk`, `PG`, `G`, `tn`, `f`, `i`, `s`] >>
      simp[alloc_bound_ok_def]) >>
  disj1_tac >> qexistsl_tac [`stk`, `PG`, `G`, `tn`, `f`, `i`, `s`] >> simp[]
QED

Triviality sccp_stage_memory:
  ^sccp_in ==>
  mem_inv raw_mem_ok C' vs /\ mem_inv dload_offset_ok C' vs /\
  mem_inv dload_headroom_ok C' vs
Proof
  strip_tac >> drule_all sccp_stage_pairs >> strip_tac >>
  drule_all sccp_stage_pulls_back >> strip_tac >>
  drule_then strip_assume_tac sccp_no_new_dalloca >>
  mp_tac (Q.INST [`C` |-> `C`, `C'` |-> `C'`, `vs` |-> `vs`] in_place_memory) >>
  impl_tac >-
    (asm_rewrite_tac[] >> rpt conj_tac
     >- fs[ctx_pass_stage_def]
     >- (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[])
     >- metis_tac[sccp_ip_mem_carry] >>
     fs[src_inv_of_def]) >>
  simp[]
QED

Theorem sccp_run_stage:
  ^(stage ``CFP_Simple VP_SCCP`` ``[5; 11; 19]`` ``T``)
Proof
  strip_tac >>
  `ctx_sim_fuel I D C C' vs vs` by
    (simp[ctx_sim_fuel_def] >> rpt strip_tac >>
     drule_all sccp_stage_context_result >> strip_tac >>
     irule unit_result_rel_dead_result_rel >> irule frame_result_rel_unit >>
     metis_tac[o1_ctx_shape_no_intret_at]) >>
  `^(revert_in ``C:venom_context`` ``C':venom_context``)` by
    (rpt strip_tac >>
     `terminates (run_context fuel C vs)` by simp[terminates_def] >>
     drule_all sccp_stage_context_result >>
     metis_tac[frame_result_rel_revert_payload]) >>
  mp_tac sccp_stage_prefix >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule_all sccp_stage_memory >> strip_tac >>
  drule_all sccp_stage_fmp_free >> strip_tac >>
  `?lo. fixed_region_reserved lo C' /\ ptr_discipline_of F o2_ptr_ok lo C' vs` by
    (irule sccp_stage_pointer >> asm_rewrite_tac[] >>
     metis_tac[sccp_stage_static_o2_ptr_ok]) >>
  `taint_within F D C' vs` by
    (drule_all sccp_taint_observations >> strip_tac >>
     mp_tac (Q.INST [`vs'` |-> `vs`] o1ContractLowerDloadTaintTheory.taint_within_observation_transport) >>
     full_simp_tac bool_ss [src_inv_of_def] >> impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  fs[src_inv_of_def, ctx_pass_stage_def] >> qexists_tac `lo` >> simp[]
QED

(* ===== The assembly of af_run_stage: AffineFolding's own inputs ===== *)

(* Placeholders, each the counterpart at 3 and 14 of the SCCP text it is named
   after.  The two passes share o2_in_place_input_function_wf.
   The simulation and the revert payload have none either: sccp_run_stage reads
   both off the context result inside its own proof. *)

(* af_in without the entry safety: the runs of the pass do not need it. *)
val af_runs_in = list_mk_conj (filter
  (fn h => not (same_const ``src_inv_of`` (fst (strip_comb h))))
  (strip_conj af_in));

Theorem af_stage_pairs:
  ^af_runs_in ==>
  LIST_REL (\f g. wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    g.fn_name = f.fn_name /\ fn_entry_label g = fn_entry_label f /\
    af_transform_function f = g) C.ctx_functions C'.ctx_functions
Proof
  strip_tac >>
  drule_o2_in_place_input_function_wf >> strip_tac >>
  drule_then strip_assume_tac af_context_functions >>
  simp[LIST_REL_MAP2] >> irule EVERY2_refl >>
  rpt strip_tac >>
  `wf_function x /\ wf_ssa x /\ fn_inst_wf x` by fs[EVERY_MEM] >>
  `(af_transform_function x).fn_name = x.fn_name` by
    (qspec_then `x` strip_assume_tac af_transform_position >>
     qpat_assum `_ with fn_blocks := _ = x` (mp_tac o Q.AP_TERM `\f. f.fn_name`) >> simp[]) >>
  simp[] >> mp_tac (Q.SPEC `x` af_transform_function_labels) >>
  Cases_on `(af_transform_function x).fn_blocks` >> Cases_on `x.fn_blocks` >>
  simp[fn_entry_label_def, entry_block_def]
QED

Theorem af_entry_frame_result:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_transform_function f = g /\
  fn_entry_state f s /\ terminates (run_blocks fuel ctx f s) ==>
  frame_result_rel (run_blocks fuel ctx f s) (run_blocks fuel ctx g s)
Proof
  strip_tac >> gvs[] >>
  drule_all af_transform_function_correct >>
  simp[simplifyCfgSimToolsTheory.run_blocks_frame_result_refl]
QED

Theorem af_stage_context_result:
  ^af_runs_in /\ terminates (run_context fuel C vs) ==>
  frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)
Proof
  strip_tac >> drule_all af_stage_pairs >> strip_tac >>
  irule (BETA_RULE (Q.INST [`shape` |-> `ShapeO2`, `R` |-> `\f g. af_transform_function f = g`]
    in_place_context_result)) >>
  fs[ctx_pass_stage_def, o1_run_state_ok_def, o1_initial_state_ok_def] >>
  metis_tac[af_entry_frame_result]
QED

Theorem af_stage_prefix:
  ^af_runs_in ==> ^(prefix_in ``C:venom_context`` ``C':venom_context``)
Proof
  strip_tac >> drule_all af_stage_pairs >> strip_tac >>
  `C'.ctx_entry = C.ctx_entry` by fs[ctx_pass_stage_def] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  mp_tac prefix_in_of_fn_events >> impl_tac >-
    (asm_rewrite_tac[] >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     simp[] >> rpt gen_tac >> strip_tac >> asm_rewrite_tac[] >>
     rpt strip_tac >> qexists_tac `[]` >> simp[] >>
     `gas_events_blocks n ctx (af_transform_function x) s = gas_events_blocks n ctx x s` by
       (irule af_function_events >> fs[fn_entry_state_def]) >>
     `run_blocks n ctx (af_transform_function x) s = run_blocks n ctx x s` by
       metis_tac[af_transform_function_correct] >>
     asm_rewrite_tac[] >> Cases_on `run_blocks n ctx x s` >> simp[]) >>
  disch_then ACCEPT_TAC
QED

Theorem af_stage_fmp_free:
  ^af_in ==> EVERY (\f. f.fn_eom = NONE) C'.ctx_functions /\ fmp_free_ctx C'
Proof
  strip_tac >>
  fs[src_inv_of_def, ctx_pass_stage_def, fmp_free_ctx_def, EVERY_MEM] >>
  `!g. MEM g C'.ctx_functions ==>
       g.fn_eom = NONE /\ g.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok g` by
    (gen_tac >> disch_tac >>
     drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
     pop_assum mp_tac >> BETA_TAC >> strip_tac >>
     rename1 `fn_pass_step _ _ _ _ f out` >>
     `pre_fmp_syntax_ok out.fpo_function` by
       metis_tac[o2RowPreFmpTheory.o2_affine_folding_pre_fmp_syntax_ok] >>
     drule o2ContractAffineFoldingTheory.af_pass_step_function >>
     strip_tac >> qspec_then `f` strip_assume_tac af_transform_position >>
     qpat_assum `_ with fn_blocks := _ = f` (mp_tac o Q.AP_TERM `\g. (g.fn_eom,g.fn_fmp_signature)`) >>
     qpat_x_assum `out.fpo_function = g` (SUBST_ALL_TAC o GSYM) >>
     fs[]) >>
  metis_tac[]
QED

Theorem le_stage_fmp_free:
  ^(mk_imp (fst (dest_imp
      (stage ``CFP_Simple VP_LoadElimination`` ``[16; 25]`` ``o2_stale_run_ok C vs``)),
      ``EVERY (\f. f.fn_eom = NONE) C'.ctx_functions /\ fmp_free_ctx C'``))
Proof
  rewrite_tac[src_inv_of_def, ctx_pass_stage_def, fmp_free_ctx_def, EVERY_MEM,
              fnScheduleContextShapeTheory.o1_ctx_shape_at_components] >>
  BETA_TAC >> strip_tac >>
  `!g. MEM g C'.ctx_functions ==>
       g.fn_eom = NONE /\ g.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok g`
    suffices_by (strip_tac >> conj_tac >> gen_tac >> disch_tac >> first_x_assum drule >> simp[]) >>
  gen_tac >> disch_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  pop_assum mp_tac >> BETA_TAC >> strip_tac >>
  rename1 `fn_pass_step _ _ observed s f out` >>
  `o1_fn_shape_at ShapeO2 C f` by fs[] >>
  qpat_assum `!f. MEM f C.ctx_functions ==> o2_fn_row_djmp_inv j f`
    (qspec_then `f` (drule_then
       (assume_tac o CONJUNCT1 o REWRITE_RULE [o2_fn_row_djmp_inv_def]))) >>
  mp_tac (Q.INST [`k` |-> `j`, `X` |-> `C`, `fn` |-> `f`, `rp` |-> `rpolicy`]
    o2WalkLoadElimContractsTheory.o2_load_elim_pre_fmp) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  qpat_assum `!f. MEM f C.ctx_functions ==> f.fn_eom = NONE` (drule_then assume_tac) >>
  qpat_assum `!f. MEM f C.ctx_functions ==> f.fn_fmp_signature = NONE /\ _`
    (drule_then strip_assume_tac) >>
  `?s'. loadElimDefs$load_elim_function_supplied s f = (g,s')` by
    (Cases_on `loadElimDefs$load_elim_function_supplied s f` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  drule_then (mp_tac o Q.AP_TERM `\f. (f.fn_eom,f.fn_fmp_signature)`)
    venomPassDispatcherPropsTheory.load_elim_supplied_blocks_only >>
  fs[]
QED

Theorem le_fmp_floor:
  ^(fst (dest_imp
      (stage ``CFP_Simple VP_LoadElimination`` ``[16; 25]`` ``o2_stale_run_ok C vs``))) /\
  ^(``fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs``) /\
  ctx_has_dalloca C /\ frame_reachable F vs C stk PG G tn fn inst s ==>
  lo <= w2n s.vs_fmp
Proof
  strip_tac >>
  `lo <= vs.vs_alloca_next` by fs[ptr_discipline_of_def] >>
  `lo <= s.vs_alloca_next` by
    (drule lowerDloadReachableFloorTheory.ld_frame_reachable_frontier_floor >>
     disch_then (qspec_then `lo` mp_tac) >> simp[]) >>
  `EVERY wf_function C.ctx_functions` by
    metis_tac[dftContractGasTheory.o1_ctx_shape_wf_functions_at] >>
  `EVERY (\g. ALL_DISTINCT (fn_labels g)) C.ctx_functions` by
    (fs[EVERY_MEM] >> metis_tac[wf_function_compute]) >>
  `mem_inv dload_headroom_ok C vs /\ mem_inv raw_mem_ok C vs` by
    fs[src_inv_of_def] >>
  `dload_headroom_ok C fn inst s` by
    (drule_all (Q.INST [`M` |-> `dload_headroom_ok`]
       frameRawEndpointsTheory.frame_reachable_mem_inv) >> simp[]) >>
  `s.vs_alloca_next <= w2n s.vs_initial_fmp` by
    (qpat_x_assum `dload_headroom_ok C fn inst s` mp_tac >>
     simp[lowerDloadDefsTheory.dload_headroom_ok_def, GSYM ctx_has_dalloca_def] >>
     decide_tac) >>
  `s.vs_initial_fmp = vs.vs_initial_fmp` by
    (drule ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp >> simp[]) >>
  drule_all lowerDloadPtrRestoreTheory.frame_raw_fmp_floor >> fs[] >> decide_tac
QED

Theorem le_supplied_fn_pv:
  MEM j [16; 25] /\ o2_fn_row j fn /\ o1_fn_shape_at ShapeO2 X fn /\
  o2_ptr_ok P fn /\ ir_supply_covers_fn s fn ==>
  fn_pv P (FST (load_elim_function_supplied s fn)) = fn_pv P fn
Proof
  strip_tac >>
  qabbrev_tac `dst = FST (load_elim_function_supplied s fn)` >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\ first_block_no_phi fn /\
   opaque_use_ok fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `ssa_form fn /\ all_reachable fn` by fs[o2_fn_row_def, wf_ssa_def, MEM] >>
  mp_tac (Q.INST [`s` |-> `s`, `fn` |-> `fn`]
    o2WalkLoadElimInstructionsTheory.walk_load_elim_instructions) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (qspec_then `dst` mp_tac) >>
  impl_tac >- simp[Abbr `dst`] >> strip_tac >>
  `!i. MEM i (fn_insts fn) /\
       (is_pointer_preserving_op i.inst_opcode \/ MEM i.inst_opcode [ALLOCA; DALLOCA; PARAM]) ==>
       MEM i (fn_insts dst)` by
    (rpt strip_tac >> first_x_assum irule >> simp[] >>
     Cases_on `i.inst_opcode` >> fs[is_pointer_preserving_op_def]) >>
  `!i. MEM i (fn_insts dst) /\ MEM i.inst_opcode [ALLOCA; DALLOCA; PARAM] ==>
       MEM i (fn_insts fn)` by
    (gen_tac >> strip_tac >> drule_then strip_assume_tac fn_insts_mem_block >>
     qpat_assum `!b j. MEM b dst.fn_blocks /\ MEM j b.bb_instructions ==> _`
       (drule_all_then strip_assume_tac)
     >- (irule MEM_fn_insts >> goal_assum (drule_at Any) >> simp[]) >>
     gvs[MEM]) >>
  `dst.fn_name = fn.fn_name` by
    (Cases_on `load_elim_function_supplied s fn` >>
     drule_then (mp_tac o Q.AP_TERM `\f. f.fn_name`)
       venomPassDispatcherPropsTheory.load_elim_supplied_blocks_only >>
     fs[Abbr `dst`]) >>
  `ptr_roots P dst = ptr_roots P fn` by
    (simp[ptr_roots_def, alloca_roots_def, EXTENSION, PULL_EXISTS, EQ_IMP_THM] >>
     metis_tac[MEM]) >>
  `FINITE (ptr_roots P fn)` by simp[concretizeAnalysisRootsTheory.ptr_roots_finite] >>
  `set (fn_ir_vars fn) SUBSET set s.irs_used_vars` by
    fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
       venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM, SUBSET_DEF] >>
  `pointer_derived_vars dst (ptr_roots P fn) SUBSET pointer_derived_vars fn (ptr_roots P fn)` by
    (simp[SUBSET_DEF] >> rpt strip_tac >> drule_all ptr_derived_root_witness >> strip_tac >>
     rename1 `r IN ptr_roots P fn` >>
     `pointer_derived_vars dst {r} SUBSET pointer_derived_vars fn {r}` by
       (mp_tac (Q.INST [`initial` |-> `s`, `fn` |-> `fn`, `P` |-> `P`, `r` |-> `r`]
          loadElimPointerInclusionScratchTheory.load_elim_supplied_pointer_derived_subset) >>
        fs[Abbr `dst`]) >>
     `pointer_derived_vars fn {r} SUBSET pointer_derived_vars fn (ptr_roots P fn)` by
       (irule ptr_derived_mono >> simp[SUBSET_DEF]) >>
     metis_tac[SUBSET_DEF]) >>
  qpat_x_assum `Abbrev (dst = _)` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[fn_pv_def, SET_EQ_SUBSET] >>
  irule ptr_derived_least >> simp[pointer_derived_vars_roots] >>
  rpt strip_tac >>
  match_mp_tac (Q.INST [`inst` |-> `inst`, `u` |-> `v`, `v` |-> `out`]
    pointer_derived_vars_closed) >>
  qpat_assum `!i. MEM i (fn_insts fn) /\ _ ==> MEM i (fn_insts dst)`
    (qspec_then `inst` mp_tac) >> simp[]
QED

Theorem af_stage_pulls_back_cut:
  ^af_cut_in ==>
  pulls_back_where (gas_cut n vs) ^same_readings F vs vs C C' (ip_pair C')
Proof
  cheat
QED

Theorem af_stage_pulls_back:
  ^af_in ==> pulls_back F vs vs C C' (ip_pair C')
Proof
  strip_tac >>
  qpat_x_assum `src_inv_of _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2_safe_cut_whole]) >>
  drule_all af_stage_pulls_back_cut >>
  simp[pulls_back_where_def, pulls_back_def, gas_cut_def,
       pullback_or_stopped_where_def, pullback_or_stopped_def,
       pullback_at_def] >>
  metis_tac[]
QED

Theorem af_ptr_output_inst[local]:
  MEM t (fn_insts (af_transform_function f)) ==>
  MEM t (fn_insts f) \/
  (?base. t.inst_opcode = ASSIGN /\ t.inst_operands = [base]) \/
  (?off base. t.inst_opcode = ADD /\ t.inst_operands = [Lit off; base])
Proof
  strip_tac >> qspec_then `f` assume_tac af_transform_fn_insts >>
  drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP_R >>
  rename1 `t = af_transform_inst (dfg_build_function cur) _ inst` >>
  gvs[af_transform_inst_def, AllCaseEqs()] >>
  drule af_rewrite_inst_cases >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem af_fn_static_o2_ptr_ok[local]:
  fn_pass_step rp (CFP_Simple VP_AffineFolding) unit s f out /\
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ all_reachable f /\
  pre_fmp_syntax_ok f /\ o2_ptr_ok P f ==>
  o2_ptr_ok P out.fpo_function /\ o2_ptr_ok P (reachable_fn out.fpo_function)
Proof
  strip_tac >>
  drule_all o2_affine_folding_pre_fmp_syntax_ok >> strip_tac >>
  `out.fpo_function = af_transform_function f` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  `reachable_fn (af_transform_function f) = af_transform_function f` by
    metis_tac[mssa_reachable_fn_identity, af_preserves_wf_ssa, af_preserves_all_reachable] >>
  drule_all af_transform_function_ptr_vars >> disch_then (qspec_then `P` strip_assume_tac) >>
  simp[] >> rewrite_tac[o2_ptr_ok_def] >> rpt conj_tac
  >- (qspec_then `f` strip_assume_tac af_transform_position >>
      qpat_assum `_ with fn_blocks := _ = f` (mp_tac o Q.AP_TERM `\g. g.fn_forced_alloc_positions`) >>
      fs[o2_ptr_ok_def])
  >- (rpt strip_tac >> drule af_ptr_output_inst >> strip_tac >>
      gvs[ptr_use_o2_ok_def, is_pointer_preserving_op_def, o2_ptr_ok_def] >>
      metis_tac[])
  >- (fs[affine_pointer_ops_def, GSYM fn_pv_def, o2_ptr_ok_def] >>
      rpt gen_tac >> strip_tac >> drule_all MEM_fn_insts >>
      disch_then (mp_tac o MATCH_MP af_ptr_output_inst) >>
      strip_tac >> gvs[] >> metis_tac[fn_insts_mem_block])
  >- (fs[phi_ptr_ok_def, o2_ptr_ok_def, SUBSET_DEF] >>
      rpt gen_tac >> strip_tac >> drule_all MEM_fn_insts >>
      disch_then (mp_tac o MATCH_MP af_ptr_output_inst) >>
      strip_tac >> gvs[] >> metis_tac[fn_insts_mem_block]) >>
  fs[o2_ptr_ok_def] >> rpt strip_tac >> drule af_ptr_output_inst >>
  strip_tac >> gvs[mem_write_ops_def] >> metis_tac[]
QED

(* typed on the static-call head, join owed at the cut *)
Theorem af_stage_static_o2_ptr_ok:
  MEM j [3; 14] /\
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  EVERY (\fn. o2_ptr_ok P fn) C.ctx_functions ==>
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions
Proof
  simp[ctx_pass_stage_def, o1_ctx_shape_at_def, EVERY_MEM] >>
  strip_tac >> gen_tac >> disch_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> gvs[] >>
  qpat_assum `!f. MEM f C.ctx_functions ==> o1_fn_shape_at _ _ _`
    (drule_then assume_tac) >>
  qpat_assum `!f. MEM f C.ctx_functions ==> o2_fn_row_djmp_inv _ _`
    (drule_then assume_tac) >>
  qpat_assum `!f. MEM f C.ctx_functions ==> o2_ptr_ok _ _`
    (drule_then assume_tac) >>
  fs[o2_fn_row_djmp_inv_def, o2_fn_row_def, o1_fn_shape_at_def] >>
  drule_all af_fn_static_o2_ptr_ok >> simp[]
QED

Theorem af_stage_pointer:
  ^af_in /\
  (!P. EVERY (o2_ptr_ok P) C.ctx_functions ==>
       EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions) ==>
  ?lo. fixed_region_reserved lo C' /\ ptr_discipline_of F o2_ptr_ok lo C' vs
Proof
  strip_tac >>
  drule_o2_in_place_input_function_wf >> strip_tac >>
  `EVERY wf_ssa C.ctx_functions` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `?lo. fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs` by
    metis_tac[src_inv_of_def] >>
  qexists_tac `lo` >> `ptr_run_ok F lo C' vs` by metis_tac[af_ptr_run_carry] >>
  fs[ptr_discipline_of_run_ok, ctx_pass_stage_def, fixed_region_reserved_def] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

(* The second conjunct of sccp_no_new_dalloca; af_no_new_dalloca is the
   first. *)
Theorem af_dload_count:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' ==>
  ctx_dload_count C' <= ctx_dload_count C
Proof
  strip_tac >> drule_then strip_assume_tac af_context_functions >>
  `!dfg vi i. (af_transform_inst dfg vi i).inst_opcode = DLOAD <=>
               i.inst_opcode = DLOAD` by
    (rpt gen_tac >> Cases_on `af_rewrite_inst dfg vi i` >>
     simp[af_transform_inst_def] >>
     drule af_rewrite_inst_cases >> strip_tac >> gvs[]) >>
  `!f xs ys. LIST_REL (af_inst_image f) xs ys ==>
     LENGTH (FILTER (\i. i.inst_opcode = DLOAD) ys) = LENGTH (FILTER (\i. i.inst_opcode = DLOAD) xs)` by
    (gen_tac >> ho_match_mp_tac LIST_REL_ind >> rpt strip_tac >> fs[] >>
     Cases_on `i.inst_opcode = DLOAD` >> simp[]) >>
  `!f. LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts (af_transform_function f))) =
       LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts f))` by
    metis_tac[af_transform_fn_insts] >>
  simp[lowerDloadDefsTheory.ctx_dload_count_def, MAP_MAP_o, combinTheory.o_DEF,
       MAP_EQ_f]
QED

Theorem af_ip_mem_kept:
  ^af_in ==> ip_mem_kept vs C C'
Proof
  cheat
QED

Theorem af_ip_mem_carry_cut:
  ^af_cut_in /\
  frame_reachable F vs C stk PG G tn fn i s /\ gas_cut n vs s /\
  ip_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' i' t ==>
  (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' i' t) /\
  (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' i' t) /\
  (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' i' t)
Proof
  cheat
QED

Theorem af_ip_mem_carry:
  ^af_in /\
  frame_reachable F vs C stk PG G tn fn i s /\
  ip_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' i' t ==>
  (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' i' t) /\
  (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' i' t) /\
  (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' i' t)
Proof
  strip_tac >>
  qpat_x_assum `src_inv_of _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2_safe_cut_whole]) >>
  mp_tac (Q.INST [`n` |-> `SUC (LENGTH vs.vs_gas_readings)`]
    af_ip_mem_carry_cut) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[gas_cut_def]) >>
  disch_then ACCEPT_TAC
QED

Theorem af_stage_memory:
  ^af_in ==>
  mem_inv raw_mem_ok C' vs /\ mem_inv dload_offset_ok C' vs /\
  mem_inv dload_headroom_ok C' vs
Proof
  strip_tac >> drule_all af_stage_pairs >> strip_tac >>
  drule_all af_stage_pulls_back >> strip_tac >>
  drule_then assume_tac af_no_new_dalloca >> drule_then assume_tac af_dload_count >>
  mp_tac (Q.INST [`C` |-> `C`, `C'` |-> `C'`, `vs` |-> `vs`] in_place_memory) >>
  impl_tac >-
    (asm_rewrite_tac[] >> rpt conj_tac
     >- fs[ctx_pass_stage_def]
     >- (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[])
     >- metis_tac[af_ip_mem_carry] >>
     fs[src_inv_of_def]) >>
  simp[]
QED

Theorem af_run_stage:
  ^(stage ``CFP_Simple VP_AffineFolding`` ``[3; 14]`` ``T``)
Proof
  strip_tac >>
  `ctx_sim_fuel I D C C' vs vs` by
    (simp[ctx_sim_fuel_def] >> rpt strip_tac >>
     drule_all af_stage_context_result >> strip_tac >>
     irule unit_result_rel_dead_result_rel >> irule frame_result_rel_unit >>
     metis_tac[o1_ctx_shape_no_intret_at]) >>
  `^(revert_in ``C:venom_context`` ``C':venom_context``)` by
    (rpt strip_tac >>
     `terminates (run_context fuel C vs)` by simp[terminates_def] >>
     drule_all af_stage_context_result >>
     metis_tac[frame_result_rel_revert_payload]) >>
  mp_tac af_stage_prefix >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule_all af_stage_memory >> strip_tac >>
  drule_all af_stage_fmp_free >> strip_tac >>
  `?lo. fixed_region_reserved lo C' /\ ptr_discipline_of F o2_ptr_ok lo C' vs` by
    (irule af_stage_pointer >> asm_rewrite_tac[] >>
     metis_tac[af_stage_static_o2_ptr_ok]) >>
  `taint_within F D C' vs` by
    (drule_all af_taint_observations >> strip_tac >>
     mp_tac (Q.INST [`vs'` |-> `vs`]
       o1ContractLowerDloadTaintTheory.taint_within_observation_transport) >>
     full_simp_tac bool_ss [src_inv_of_def] >>
     impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  fs[src_inv_of_def, ctx_pass_stage_def] >> qexists_tac `lo` >> simp[]
QED

Resume o2_run_stage_family[sccp5]:
  run_stage_at `5` sccp_run_stage
QED

Resume o2_run_stage_family[sccp11]:
  run_stage_at `11` sccp_run_stage
QED

Resume o2_run_stage_family[sccp19]:
  run_stage_at `19` sccp_run_stage
QED

Resume o2_run_stage_family[af3]:
  run_stage_at `3` af_run_stage
QED

Resume o2_run_stage_family[af14]:
  run_stage_at `14` af_run_stage
QED

Finalise o2_run_stage_family

val family_hyps = fst (dest_imp (concl o2_run_stage_family));

Theorem o2_run_stage_family_reflects:
  ^family_hyps ==>
  !n. terminates (run_context n ^(at k) vs) ==>
      ?m. terminates (run_context m ^(at k1) vs)
Proof
  cheat
QED
